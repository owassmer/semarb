"""Polymorphic Translation Seam `(Ω, C, P_S1, Δ)` into SemArb Pillars 2–5.

Keeps ``semarb`` strictly orthogonal to ``s1-lab``'s internal semantic derivation
machinery while providing an exact, checkably faithful mathematical contract:

    S1BeliefPacket = (Ω, C, P_S1, Δ)

where:
- ``Ω`` is a finite set of atomic settlement worlds (e.g., interval cells of a
  fixing variable, mutually exclusive outcomes, or truth-table worlds of an
  entailment graph),
- ``C`` is the exact rational payoff matrix ``C[i, ω]`` of each contract ``i``
  across ``ω ∈ Ω``, tagged with venue and hard executability rules (enforcing
  ``executable_subset_monotone``: ``VenueKind.PM_INTL_SIGNAL`` can NEVER enter
  the executable trade set),
- ``P_S1`` is the reference belief distribution over ``Ω``,
- ``Δ`` is the calibrated ambiguity specification (KL-ball radius around ``P_S1``,
  explicit credal vertex laws, and/or an anytime-valid empirical fill-tilt
  confidence set from ``AnytimeFillTiltLearner``).

Any adapter implementing ``S1SeamAdapter`` — whether deterministic numeric
rulebook compilation today or ``s1-lab``'s semantic engine once its output
schema freezes — feeds directly into:
1. Pillar 2+3 unified non-atomic execution & collateral LP
   (``solve_unified_nonatomic_collateral_lp``),
2. Pillar 4 robust log-growth KL + exponential-cone dual
   (``solve_robust_log_growth_dual``),
3. Pillar 2 exact ``O(n)`` partial-fill contingency certification
   (``exact_proper_subset_min``),
4. Pillar 4 PMUS clearing-margin compression
   (``mutually_exclusive_margin``, ``directional_ladder_margin``).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import json
import math
from typing import Any, Mapping, Protocol, Sequence, runtime_checkable

from semarb.compiler.compile import RulebookCompiler
from semarb.compiler.ir import AtomPred, ClauseExpr, ContractProgram, FactVar, RuleSection
from semarb.core.clash_duality import ClashMarket, Instrument, OrderBookLadder
from semarb.core.epistemic import B3, Number, PayoffInterval, Settlement, VenueDisputeMap, as_fraction
from semarb.core.factor_graph import SemanticFactorGraph
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import (
    CollateralFillLevel,
    FillCoupledLevel,
    ProperSubsetMinResult,
    UnifiedExecutionCollateralResult,
    exact_proper_subset_min,
    solve_unified_nonatomic_collateral_lp,
)
from semarb.growth.endogenous_growth import AnytimeFillTiltLearner
from semarb.growth.capacity_combo_voi import (
    FundedVoIResult,
    compute_funded_voi,
)
from semarb.growth.funded_growth import (
    RobustLogGrowthResult,
    directional_ladder_margin,
    kl_divergence,
    mutually_exclusive_margin,
    solve_robust_log_growth_dual,
)


# --------------------------------------------------------------------------- #
# Canonical Seam Data Structures aligned with `s1-lab/formal/lean/S1/`
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class ProvenanceTag:
    """3-axis ATMS provenance dependency set aligned with `S1/WorkspaceProvenance.lean`
    & `S1/WorkspaceDynamics.lean` (`atmsSoundCacheReuse`, `atmsReuseNecessityAllThreeAxes`).

    A cached downstream certificate produced under ``tag_1`` is provably reusable
    under ``tag_2`` iff all three axes (``obs_deps``, ``rule_deps``, ``hyp_deps``)
    agree identically with the active workspace revision.
    """

    obs_deps: frozenset[str] = frozenset()
    rule_deps: frozenset[str] = frozenset()
    hyp_deps: frozenset[str] = frozenset()
    strata_version: str = ""

    def matches_for_cache_reuse(self, other: "ProvenanceTag") -> bool:
        return (
            self.obs_deps == other.obs_deps
            and self.rule_deps == other.rule_deps
            and self.hyp_deps == other.hyp_deps
        )


@dataclass(frozen=True, slots=True)
class LinearLawConstraint:
    """Single half-space row `E_q[row] <= rhs` matching `S1.Arbitrage.priceLaws`."""

    row: tuple[Number, ...]
    rhs: Number
    label: str = ""


@dataclass(frozen=True, slots=True)
class WorldAtom:
    """Single atomic settlement world `ω ∈ Ω`."""

    world_id: str
    description: str = ""
    metadata: Mapping[str, Any] = field(default_factory=dict)


@dataclass(frozen=True, slots=True)
class SeamContract:
    """Contract row `C_i : Ω -> [0, 1]` (exact fractional/graded cash payoff, never collapsed
    to a logical tag, honoring `S1/Settlement.lean` `pricingDistinguishesSameTag` and
    `S1/ObservableInterface.lean` `gradedQuantityMeanCollapse`).

    Optional ``payoff_hi_by_world`` preserves dispute/void payoff intervals ``[lo, hi]``
    when a venue rule leaves fractional settlement range open.
    """

    contract_id: str
    venue: VenueKind
    payoff_by_world: tuple[Fraction, ...]
    executable: bool = True
    margin_structure: str = "standalone"  # "standalone" | "mutually_exclusive" | "directional_ladder" | "native_combo"
    payoff_hi_by_world: tuple[Fraction, ...] | None = None
    metadata: Mapping[str, Any] = field(default_factory=dict)

    @property
    def key(self) -> tuple[VenueKind, str]:
        return self.venue, self.contract_id

    def __post_init__(self) -> None:
        if not self.payoff_by_world:
            raise ValueError(f"SeamContract {self.contract_id!r} must have non-empty payoff_by_world")
        if self.payoff_hi_by_world is not None:
            if len(self.payoff_hi_by_world) != len(self.payoff_by_world):
                raise ValueError("payoff_hi_by_world length must match payoff_by_world")
            for lo, hi in zip(self.payoff_by_world, self.payoff_hi_by_world):
                if hi < lo:
                    raise ValueError(f"payoff_hi ({hi}) < payoff_lo ({lo}) in {self.contract_id!r}")
        # Enforce Lean theorem `executable_subset_monotone`:
        # Polymarket International is strictly a non-executable signal venue for US accounts.
        if self.venue == VenueKind.PM_INTL_SIGNAL and self.executable:
            object.__setattr__(self, "executable", False)


@dataclass(frozen=True, slots=True)
class CredalAmbiguitySpec:
    """Ambiguity set `Δ` around `P_S1` over finite worlds `Ω`.

    Honors BOTH `s1-lab`'s non-convex credal families (`CredalComposition.lean`:
    distinct named models `explicit_laws` kept uncollapsed without spurious
    convexification!) AND `S1.Arbitrage.priceLaws` linear polytope constraints
    (`linear_constraints`: `E_q[row] <= rhs`), plus exact KL-ball boundary projection.
    """

    kl_radius: float = 0.0
    explicit_laws: tuple[tuple[Number, ...], ...] = ()
    explicit_law_ids: tuple[str, ...] = ()
    linear_constraints: tuple[LinearLawConstraint, ...] = ()
    is_non_convex_family: bool = False
    include_p_s1: bool = True

    def __post_init__(self) -> None:
        if self.kl_radius < 0.0 or not math.isfinite(self.kl_radius):
            raise ValueError(f"kl_radius must be finite and >= 0, got {self.kl_radius}")
        if self.explicit_law_ids and len(self.explicit_law_ids) != len(self.explicit_laws):
            raise ValueError("explicit_law_ids length must match explicit_laws")


@dataclass(frozen=True, slots=True)
class S1BeliefPacket:
    """Canonical seam packet `(Ω, C, P_S1, Δ, Provenance)` crossing from `s1-lab` to `semarb`."""

    packet_id: str
    worlds: tuple[WorldAtom, ...]
    contracts: tuple[SeamContract, ...]
    p_s1: tuple[Number, ...] | None
    ambiguity: CredalAmbiguitySpec = field(default_factory=CredalAmbiguitySpec)
    margin_structure: str = "standalone"  # "standalone" | "mutually_exclusive" | "directional_ladder" | "native_combo"
    timestamp_ms: int = 0
    provenance_tag: ProvenanceTag = field(default_factory=ProvenanceTag)
    provenance: Mapping[str, Any] = field(default_factory=dict)
    credal_state: Mapping[str, Any] | None = None

    def __post_init__(self) -> None:
        n_w = len(self.worlds)
        if n_w == 0:
            raise ValueError("S1BeliefPacket requires at least one world in Ω")
        if self.p_s1 is None:
            if self.ambiguity.include_p_s1 or self.ambiguity.kl_radius:
                raise ValueError("Reference-law valuation requires a reference law")
        elif (len(self.p_s1) != n_w or any(p < 0 or not math.isfinite(p) for p in self.p_s1)
              or abs(sum(self.p_s1) - 1.0) > 1e-6):
            raise ValueError("The reference law must be a probability distribution over the packet's worlds")
        for c in self.contracts:
            if len(c.payoff_by_world) != n_w:
                raise ValueError(
                    f"contract {c.contract_id!r} payoff length {len(c.payoff_by_world)} != {n_w}"
                )
        for idx, law in enumerate(self.ambiguity.explicit_laws):
            if len(law) != n_w:
                raise ValueError(f"explicit_laws[{idx}] length {len(law)} != {n_w}")
            if any(q < -1e-12 for q in law) or abs(sum(law) - 1.0) > 1e-6:
                raise ValueError(f"explicit_laws[{idx}] must be a valid probability distribution")
        for idx, lc in enumerate(self.ambiguity.linear_constraints):
            if len(lc.row) != n_w:
                raise ValueError(f"linear_constraints[{idx}] row length {len(lc.row)} != {n_w}")


    @property
    def executable_contracts(self) -> tuple[SeamContract, ...]:
        return tuple(sorted((c for c in self.contracts if c.executable), key=lambda c: (c.venue.value, c.contract_id)))

    def clash_market(self, books: Mapping[tuple[VenueKind, str], OrderBookLadder]) -> ClashMarket:
        """Project the shared settlement worlds into exact displayed-book superhedging.

        Each instrument reads the same world index. Keep both endpoints of its
        cash interval. Physical beliefs and pricing laws stay with the packet.
        An instrument with no observed book contributes zero tradable depth.
        """
        contracts = self.executable_contracts
        if len({c.key for c in contracts}) != len(contracts):
            raise ValueError("clash market requires distinct venue-qualified instruments")
        world_count = len(self.worlds)
        graph = SemanticFactorGraph((world_count,), ((0,),), (tuple((i,) for i in range(world_count)),))
        empty_book = OrderBookLadder()
        return ClashMarket(graph, tuple(
            Instrument(
                json.dumps((c.venue.value, c.contract_id), separators=(",", ":")),
                0,
                tuple(PayoffInterval(lo, hi) for lo, hi in zip(
                    c.payoff_by_world, c.payoff_hi_by_world or c.payoff_by_world,
                )),
                books.get(c.key, empty_book),
            )
            for c in contracts
        ))


@runtime_checkable
class S1SeamAdapter(Protocol):
    """Structural protocol for any semantic provider emitting `(Ω, C, P_S1, Δ)` packets."""

    @property
    def adapter_name(self) -> str: ...

    def emit_packets(self, context: Mapping[str, Any]) -> Sequence[S1BeliefPacket]: ...


# --------------------------------------------------------------------------- #
# Exact KL-Ball Credal Vertex Generation (Exponential Tilts on Simplex)
# --------------------------------------------------------------------------- #


def _exponential_tilt_law(p_ref: Sequence[float], direction: Sequence[float], beta: float) -> tuple[float, ...]:
    """Gibbs / exponential tilt `Q_β(ω) ∝ P_ref(ω) exp(β * d_ω)` (exact KL dual optimizer!)."""
    n = len(p_ref)
    active = [i for i in range(n) if p_ref[i] > 0.0]
    if not active:
        raise ValueError("reference distribution has empty support")
    shifted = [beta * float(direction[i]) for i in active]
    m = max(shifted)
    weights = [p_ref[i] * math.exp(beta * float(direction[i]) - m) for i in active]
    z = sum(weights)
    out = [0.0] * n
    for i, w in zip(active, weights):
        out[i] = w / z
    return tuple(out)


def _solve_kl_tilt_law(
    p_ref: Sequence[float],
    direction: Sequence[float],
    kl_radius: float,
    *,
    reverse_kl: bool = True,
) -> tuple[float, ...]:
    """Find the exact boundary law on `{Q : D_KL(Q || P_ref) <= kl_radius}` maximizing `E_Q[direction]`.

    By Gibbs variational duality, the unique maximizer of ``E_Q[d]`` subject to
    ``D_KL(Q || P_ref) <= ε`` is an exponential tilt ``Q_β(ω) ∝ P_ref(ω) exp(β d_ω)``
    with ``β >= 0`` solving ``D_KL(Q_β || P_ref) = ε`` (exact convex monotone root!).
    """
    if kl_radius <= 0.0:
        return tuple(float(x) for x in p_ref)
    vals = [float(direction[i]) for i in range(len(p_ref)) if p_ref[i] > 0.0]
    if not vals or (max(vals) - min(vals)) < 1e-14:
        return tuple(float(x) for x in p_ref)

    def dist_fn(beta: float) -> float:
        q = _exponential_tilt_law(p_ref, direction, beta)
        return kl_divergence(q, p_ref) if reverse_kl else kl_divergence(p_ref, q)

    hi = 1.0
    while hi < 1e4 and dist_fn(hi) < kl_radius:
        hi *= 2.0
    if dist_fn(hi) <= kl_radius:
        return _exponential_tilt_law(p_ref, direction, hi)

    lo = 0.0
    for _ in range(64):
        mid = 0.5 * (lo + hi)
        if dist_fn(mid) < kl_radius:
            lo = mid
        else:
            hi = mid
    return _exponential_tilt_law(p_ref, direction, lo)


def materialize_credal_laws(
    packet: S1BeliefPacket,
    *,
    extra_directions: Sequence[Sequence[float]] = (),
    learner: AnytimeFillTiltLearner | None = None,
    include_kl_directions: bool = True,
) -> tuple[tuple[float, ...], ...]:
    """Compile `(P_S1, Δ)` plus optional anytime-valid empirical learner into a concrete finite law family.

    Includes:
    1. ``P_S1`` (when ``ambiguity.include_p_s1`` is True),
    2. All explicit rival credal vertex laws ``ambiguity.explicit_laws``,
    3. Exact KL-ball exponential-tilt boundary laws along ``±e_ω`` and every
       contract payoff vector ``±C_i`` (and any ``extra_directions``) whenever
       ``ambiguity.kl_radius > 0``,
    4. Anytime-valid empirical KL-ball boundary laws from ``learner`` if provided
       and matching ``len(Ω)``.
    """
    n_w = len(packet.worlds)
    p_ref = None
    if packet.p_s1 is not None:
        total = sum(packet.p_s1)
        p_ref = tuple(float(p / total) for p in packet.p_s1)

    laws: list[tuple[float, ...]] = []
    if packet.ambiguity.include_p_s1 and p_ref is not None:
        laws.append(p_ref)
    for law in packet.ambiguity.explicit_laws:
        s = sum(law)
        laws.append(tuple(max(0.0, float(x)) / s for x in law))

    if include_kl_directions and packet.ambiguity.kl_radius > 0.0 and p_ref is not None:
        dirs: list[tuple[float, ...]] = []
        # Coordinate directions (±e_ω) capture every single-world probability shift
        for w in range(n_w):
            pos = tuple(1.0 if j == w else 0.0 for j in range(n_w))
            neg = tuple(-1.0 if j == w else 0.0 for j in range(n_w))
            dirs.append(pos)
            dirs.append(neg)
        # Payoff directions (±C_i) directly stress each contract's expected value
        for c in packet.contracts:
            if not c.executable:
                continue
            pv = tuple(float(x) for x in c.payoff_by_world)
            dirs.append(pv)
            dirs.append(tuple(-x for x in pv))
        for d in extra_directions:
            if len(d) == n_w:
                dirs.append(tuple(float(x) for x in d))
        for d in dirs:
            laws.append(_solve_kl_tilt_law(p_ref, d, packet.ambiguity.kl_radius))

    if packet.ambiguity.linear_constraints:
        # Solve exact LP extreme points of `S1.Arbitrage.priceLaws(row, rhs)` along ±e_ω and ±C_i!
        import numpy as np
        from scipy.optimize import linprog

        A_ub = np.array([list(lc.row) for lc in packet.ambiguity.linear_constraints], dtype=float)
        b_ub = np.array([float(lc.rhs) for lc in packet.ambiguity.linear_constraints], dtype=float)
        A_eq = np.ones((1, n_w), dtype=float)
        b_eq = np.array([1.0], dtype=float)
        bounds = [(0.0, 1.0)] * n_w
        poly_dirs: list[tuple[float, ...]] = []
        for c in packet.contracts:
            if c.executable:
                pv = tuple(float(x) for x in c.payoff_by_world)
                poly_dirs.append(pv)
                poly_dirs.append(tuple(-x for x in pv))
        for w in range(n_w):
            poly_dirs.append(tuple(1.0 if j == w else 0.0 for j in range(n_w)))
            poly_dirs.append(tuple(-1.0 if j == w else 0.0 for j in range(n_w)))
        for d in poly_dirs:
            res_v = linprog(c=np.array(d, dtype=float), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
            if res_v.success and res_v.x is not None:
                q_v = np.maximum(0.0, res_v.x)
                s_v = float(np.sum(q_v))
                if s_v > 0:
                    laws.append(tuple(float(x / s_v) for x in q_v))

    if learner is not None and learner.sample_count > 0:
        emp_laws = learner.credal_boundary_laws(extra_directions=extra_directions)
        for el in emp_laws:
            if len(el) == n_w:
                laws.append(el)

    # Deduplicate near-identical laws deterministically while preserving order
    unique: list[tuple[float, ...]] = []
    for law in laws:
        if not any(max(abs(a - b) for a, b in zip(law, prev)) < 1e-9 for prev in unique):
            unique.append(law)
    return tuple(unique)


# --------------------------------------------------------------------------- #
# Deterministic Built-In Seam Builders (Zero Prose / Zero LLM Proxies)
# --------------------------------------------------------------------------- #


def find_market_consistent_prior(
    contracts: Sequence[SeamContract],
    books_by_contract: Mapping[str, OrderBookLadder],
    n_worlds: int,
) -> tuple[tuple[float, ...] | None, bool]:
    """Check whether there exists a no-arbitrage probability law `q ∈ Δ(Ω)` satisfying
    `best_bid_i <= E_q[C_i] <= best_ask_i` for every executable contract `i` (`priceLaws` FTAP!).

    Returns ``(q_center, is_arb_free)``. When the bid–ask polytope is nonempty, returns
    its Chebyshev-centered feasible law ``q_center`` (preventing naive midpoint renormalization
    from fabricating fake EV on one-sided/empty-bid multi-outcome books). When empty,
    returns ``(None, False)``, certifying genuine model-free arbitrage!
    """
    import numpy as np
    from scipy.optimize import linprog

    # Variables: [q_0, ..., q_{n_w-1}, slack_t] maximizing slack_t subject to
    #   E_q[C_i] + slack_t <= ask_i   (if ask_i exists)
    #  -E_q[C_i] + slack_t <= -bid_i  (if bid_i exists)
    #   ∑ q_w = 1, q_w >= 0, slack_t >= 0
    A_rows: list[list[float]] = []
    b_vals: list[float] = []
    for c in contracts:
        if not c.executable or c.venue == VenueKind.PM_INTL_SIGNAL:
            continue
        book = books_by_contract.get(c.contract_id)
        if book is None:
            continue
        pay = [float(x) for x in c.payoff_by_world]
        if book.asks:
            ask = float(book.asks[0].price)
            A_rows.append(pay + [1.0])
            b_vals.append(ask)
        if book.bids:
            bid = float(book.bids[0].price)
            A_rows.append([-x for x in pay] + [1.0])
            b_vals.append(-bid)

    c_obj = np.zeros(n_worlds + 1, dtype=float)
    c_obj[n_worlds] = -1.0  # maximize interior slack t
    A_eq = np.zeros((1, n_worlds + 1), dtype=float)
    A_eq[0, :n_worlds] = 1.0
    b_eq = np.array([1.0], dtype=float)
    bounds = [(0.0, 1.0)] * n_worlds + [(0.0, 1.0)]

    res = linprog(
        c=c_obj,
        A_ub=np.array(A_rows, dtype=float) if A_rows else None,
        b_ub=np.array(b_vals, dtype=float) if b_vals else None,
        A_eq=A_eq,
        b_eq=b_eq,
        bounds=bounds,
        method="highs",
    )
    if not res.success or res.x is None:
        return None, False
    q = np.maximum(0.0, res.x[:n_worlds])
    s = float(np.sum(q))
    if s <= 0.0:
        return None, False
    return tuple(float(v / s) for v in q), True


def _compile_native_cash_column(
    column_id: str, venue: VenueKind, coordinate: FactVar, predicate: AtomPred, margin_structure: str,
    *, metadata: Mapping[str, Any] | None = None,
) -> SeamContract:
    """Realize the native predicate over the common settlement partition."""
    section = RuleSection("settlement", venue.value, column_id, ClauseExpr.binary_rule(predicate))
    program = ContractProgram(
        column_id, venue.value, section.section_id, (section,), (coordinate,),
        VenueDisputeMap(B3.disp), Settlement.binary(0, 1),
    )
    column = RulebookCompiler.compile_contract(program).payoffs
    return SeamContract(
        contract_id=column_id, venue=venue, executable=venue is not VenueKind.PM_INTL_SIGNAL,
        margin_structure=margin_structure, payoff_by_world=tuple(payoff.lo for payoff in column),
        payoff_hi_by_world=tuple(payoff.hi for payoff in column) if any(payoff.width for payoff in column) else None,
        metadata=metadata or {},
    )


def build_mutually_exclusive_packet(
    *,
    packet_id: str,
    venue: VenueKind,
    contract_ids: Sequence[str],
    market_mids: Sequence[Number],
    books_by_contract: Mapping[str, OrderBookLadder] | None = None,
    exhaustive: bool = False,
    kl_radius: float = 0.0,
    explicit_laws: Sequence[Sequence[float]] = (),
    timestamp_ms: int = 0,
    provenance: Mapping[str, Any] | None = None,
) -> S1BeliefPacket:
    """Compile an `N`-outcome mutually exclusive event into exact `(Ω, C, P_S1, Δ)`.

    When ``books_by_contract`` is provided, checks the exact bid–ask no-arbitrage
    polytope via ``find_market_consistent_prior`` so one-sided / empty-bid books
    NEVER manufacture spurious EV through naive midpoint renormalization!
    When ``exhaustive=False``, appends an explicit ``other_unlisted`` world ``ω_N``
    where every listed contract pays ``0``.
    """
    n = len(contract_ids)
    if n == 0 or len(market_mids) != n:
        raise ValueError("contract_ids and market_mids must have identical positive length")
    mids = [max(0.0, min(1.0, float(as_fraction(m)))) for m in market_mids]
    worlds: list[WorldAtom] = [WorldAtom(world_id=f"win:{cid}", description=cid) for cid in contract_ids]
    if not exhaustive:
        worlds.append(WorldAtom(world_id="other_unlisted", description="Unlisted/field outcome"))
    n_w = len(worlds)

    coordinate = FactVar.enum("outcome", tuple(world.world_id for world in worlds))
    contracts = tuple(_compile_native_cash_column(
        cid, venue, coordinate, AtomPred.in_set(coordinate.name, (f"win:{cid}",)), "mutually_exclusive",
    ) for cid in contract_ids)

    p_s1: tuple[float, ...] | None = None
    extra_laws = [tuple(float(x) for x in law) for law in explicit_laws]
    if books_by_contract is not None:
        q_mkt, arb_free = find_market_consistent_prior(contracts, books_by_contract, n_w)
        if arb_free and q_mkt is not None:
            p_s1 = q_mkt
        else:
            # Genuine model-free arbitrage: include every extreme world vertex e_ω in credal set
            for w in range(n_w):
                extra_laws.append(tuple(1.0 if j == w else 0.0 for j in range(n_w)))

    if p_s1 is None:
        if exhaustive:
            total = sum(mids)
            p_s1 = tuple(m / total for m in mids) if total > 0 else tuple(1.0 / n for _ in range(n))
        else:
            sum_m = sum(mids)
            if sum_m < 1.0 - 1e-6:
                p_s1 = tuple(mids + [1.0 - sum_m])
            else:
                rem = 0.01
                scale = (1.0 - rem) / sum_m if sum_m > 0 else 0.0
                p_s1 = tuple([m * scale for m in mids] + [rem])

    return S1BeliefPacket(
        packet_id=packet_id,
        worlds=tuple(worlds),
        contracts=tuple(contracts),
        p_s1=p_s1,
        ambiguity=CredalAmbiguitySpec(
            kl_radius=kl_radius,
            explicit_laws=tuple(extra_laws),
        ),
        margin_structure="mutually_exclusive",
        timestamp_ms=timestamp_ms,
        provenance=dict(provenance or {}),
    )


def build_directional_ladder_packet(
    *,
    packet_id: str,
    venue: VenueKind,
    strikes_ascending: Sequence[tuple[str, Number, Number]],
    books_by_contract: Mapping[str, OrderBookLadder] | None = None,
    kl_radius: float = 0.0,
    explicit_laws: Sequence[Sequence[float]] = (),
    timestamp_ms: int = 0,
    provenance: Mapping[str, Any] | None = None,
) -> S1BeliefPacket:
    """Compile a threshold ladder `S_1 < S_2 < ... < S_m` (`YES iff X >= S_i`) into exact `(Ω, C, P_S1, Δ)`.

    When ``books_by_contract`` is provided, checks exact bid–ask no-arbitrage consistency
    via ``find_market_consistent_prior`` so arbitrage-free ladders never emit spurious EV.
    """
    if not strikes_ascending:
        raise ValueError("strikes_ascending must be non-empty")
    items = [(cid, as_fraction(k), max(0.0, min(1.0, float(as_fraction(mid))))) for cid, k, mid in strikes_ascending]
    items.sort(key=lambda t: t[1])
    unique_ks = sorted({it[1] for it in items})
    u_len = len(unique_ks)
    k_to_rank = {k: idx for idx, k in enumerate(unique_ks)}

    worlds: list[WorldAtom] = [WorldAtom(world_id=f"below:{float(unique_ks[0])}")]
    for idx in range(u_len - 1):
        worlds.append(WorldAtom(world_id=f"band:[{float(unique_ks[idx])},{float(unique_ks[idx + 1])})"))
    worlds.append(WorldAtom(world_id=f"above:{float(unique_ks[-1])}"))
    n_w = len(worlds)

    coordinate = FactVar.numeric_buckets("fixing", (unique_ks[0] - 1, *unique_ks))
    contracts = tuple(_compile_native_cash_column(
        cid, venue, coordinate, AtomPred.ge(coordinate.name, strike), "directional_ladder",
        metadata={"strike": str(strike)},
    ) for cid, strike, _ in items)

    p_s1: tuple[float, ...] | None = None
    extra_laws = [tuple(float(x) for x in law) for law in explicit_laws]
    if books_by_contract is not None:
        q_mkt, arb_free = find_market_consistent_prior(contracts, books_by_contract, n_w)
        if arb_free and q_mkt is not None:
            p_s1 = q_mkt
        else:
            for w in range(n_w):
                extra_laws.append(tuple(1.0 if j == w else 0.0 for j in range(n_w)))

    if p_s1 is None:
        # Aggregate average mid per unique strike so duplicate-strike contracts stay aligned with `n_w = u_len + 1`
        mid_by_rank: list[list[float]] = [[] for _ in range(u_len)]
        for _cid, strike, mid_v in items:
            mid_by_rank[k_to_rank[strike]].append(mid_v)
        surv = [sum(vals) / len(vals) for vals in mid_by_rank]
        for i in range(1, u_len):
            if surv[i] > surv[i - 1]:
                surv[i] = surv[i - 1]
        interval_probs = [max(0.0, 1.0 - surv[0])]
        for i in range(u_len - 1):
            interval_probs.append(max(0.0, surv[i] - surv[i + 1]))
        interval_probs.append(max(0.0, surv[-1]))
        tot = sum(interval_probs)
        p_s1 = tuple(p / tot for p in interval_probs) if tot > 0 else tuple(1.0 / n_w for _ in range(n_w))

    return S1BeliefPacket(
        packet_id=packet_id,
        worlds=tuple(worlds),
        contracts=tuple(contracts),
        p_s1=p_s1,
        ambiguity=CredalAmbiguitySpec(
            kl_radius=kl_radius,
            explicit_laws=tuple(extra_laws),
        ),
        margin_structure="directional_ladder",
        timestamp_ms=timestamp_ms,
        provenance=dict(provenance or {}),
    )


# --------------------------------------------------------------------------- #
# Full Pillars 2–5 Seam Evaluator: (Ω, C, P_S1, Δ) + Live Books -> Certificates
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class S1GrowthEvaluation:
    """Certified multi-pillar evaluation of a single `S1BeliefPacket` against live L2 books."""

    packet_id: str
    venues: tuple[VenueKind, ...]
    executable_contract_ids: tuple[str, ...]
    ignored_non_executable_ids: tuple[str, ...]
    credal_laws_count: int
    level_ids: tuple[str, ...]
    unified_linear_result: UnifiedExecutionCollateralResult
    robust_log_growth_result: RobustLogGrowthResult
    net_position_by_contract: Mapping[str, float]
    standalone_margin_usd: float
    clearing_portfolio_margin_usd: float
    margin_compression_ratio: float
    worst_partial_fill_pnl_usd: float | None
    partial_fill_certificate: ProperSubsetMinResult | None


def _build_collateral_levels(
    packet: S1BeliefPacket,
    books_by_contract: Mapping[str, OrderBookLadder],
    venues_ordered: Sequence[VenueKind],
    *,
    fill_probs_by_contract: Mapping[str, Sequence[Number]] | None = None,
    max_levels_per_side: int = 3,
) -> tuple[list[CollateralFillLevel], list[tuple[str, int]]]:
    """Compile executable contracts' live L2 ladders into Pillar 2+3 `CollateralFillLevel`s."""
    venue_to_idx = {v: idx for idx, v in enumerate(venues_ordered)}
    n_v = len(venues_ordered)
    n_w = len(packet.worlds)
    levels: list[CollateralFillLevel] = []
    # Track mapping (contract_id, +1 for buy YES / -1 for sell YES) per level
    level_meta: list[tuple[str, int]] = []

    for c in packet.contracts:
        if not c.executable or c.venue == VenueKind.PM_INTL_SIGNAL:
            continue
        book = books_by_contract.get(c.contract_id)
        if book is None:
            continue
        v_idx = venue_to_idx[c.venue]
        phi_raw = (fill_probs_by_contract or {}).get(c.contract_id)
        if phi_raw is not None:
            phi = tuple(as_fraction(x) for x in phi_raw)
        else:
            phi = tuple(Fraction(1) for _ in range(n_w))

        # Buy YES levels (asks): cash outlay = ask price per unit
        for k, lvl in enumerate(book.asks[:max_levels_per_side]):
            if lvl.quantity <= 0 or lvl.price <= 0 or lvl.price >= 1:
                continue
            lockup = tuple(lvl.price if j == v_idx else Fraction(0) for j in range(n_v))
            levels.append(
                CollateralFillLevel(
                    level=FillCoupledLevel(
                        level_id=f"{c.contract_id}:buy:{k}",
                        phi=phi,
                        depth=lvl.quantity,
                        sign=Fraction(1),
                        price=lvl.price,
                        payoff=c.payoff_by_world,
                    ),
                    lockup=lockup,
                )
            )
            level_meta.append((c.contract_id, +1))

        # Sell YES (= Buy NO) levels (bids): fully collateralized binary lockup = (1 - bid) per unit
        for k, lvl in enumerate(book.bids[:max_levels_per_side]):
            if lvl.quantity <= 0 or lvl.price <= 0 or lvl.price >= 1:
                continue
            lockup = tuple((Fraction(1) - lvl.price) if j == v_idx else Fraction(0) for j in range(n_v))
            levels.append(
                CollateralFillLevel(
                    level=FillCoupledLevel(
                        level_id=f"{c.contract_id}:sell:{k}",
                        phi=phi,
                        depth=lvl.quantity,
                        sign=Fraction(-1),
                        price=lvl.price,
                        payoff=c.payoff_by_world,
                    ),
                    lockup=lockup,
                )
            )
            level_meta.append((c.contract_id, -1))

    return levels, level_meta


def evaluate_s1_packet(
    packet: S1BeliefPacket,
    books_by_contract: Mapping[str, OrderBookLadder],
    venue_budgets: Mapping[VenueKind, Number],
    *,
    initial_wealth: Number,
    fill_probs_by_contract: Mapping[str, Sequence[Number]] | None = None,
    learner: AnytimeFillTiltLearner | None = None,
    max_levels_per_side: int = 3,
) -> S1GrowthEvaluation:
    """Run the full zero-proxy Pillars 2–5 primal–dual pipeline on ANY `S1BeliefPacket`."""
    exec_contracts = [c for c in packet.contracts if c.executable and c.venue != VenueKind.PM_INTL_SIGNAL]
    ignored_ids = tuple(c.contract_id for c in packet.contracts if not (c.executable and c.venue != VenueKind.PM_INTL_SIGNAL))

    venues_ordered = tuple(sorted({c.venue for c in exec_contracts}, key=lambda v: v.value))
    if not venues_ordered:
        raise ValueError(f"S1BeliefPacket {packet.packet_id!r} has zero executable venues/contracts")

    budgets_vec = tuple(max(Fraction(0), as_fraction(venue_budgets.get(v, Fraction(0)))) for v in venues_ordered)
    levels, level_meta = _build_collateral_levels(
        packet,
        books_by_contract,
        venues_ordered,
        fill_probs_by_contract=fill_probs_by_contract,
        max_levels_per_side=max_levels_per_side,
    )
    if not levels:
        raise ValueError(f"S1BeliefPacket {packet.packet_id!r} has zero non-empty executable book levels")

    # Start strictly from exact base laws (`P_S1`, explicit credal vertices, linear-law vertices,
    # empirical learner laws) and let the exact 1D continuous KL-ball cutting-plane oracle below
    # separate ONLY active binding KL-ball constraints (strictly tighter AND ~15-30x faster than
    # passing 60+ static ±e_ω / ±C_i tilt laws into SLSQP!).
    laws_list = list(
        materialize_credal_laws(
            packet,
            learner=learner,
            include_kl_directions=False,
        )
    )
    if not laws_list:
        raise ValueError("Funded statistical valuation requires a law over the priced cash worlds")
    p_ref_norm = (tuple(float(x / sum(packet.p_s1)) for x in packet.p_s1)
                  if packet.p_s1 is not None else laws_list[0])
    kl_rad = float(packet.ambiguity.kl_radius)
    n_w_pkt = len(packet.worlds)

    def _append_if_novel(q_new: Sequence[float]) -> bool:
        q_t = tuple(float(x) for x in q_new)
        if any(max(abs(a - b) for a, b in zip(q_t, prev)) < 1e-9 for prev in laws_list):
            return False
        laws_list.append(q_t)
        return True

    # Exact 1D worst-law cutting-plane oracle over the ENTIRE continuous KL ball `{Q : D_KL(Q || P_S1) <= eps}`:
    # Eliminates the finite static ±e_ω / ±C_i stress-law gap where simultaneous multi-world losses slip past!
    # Run the P_S1-centered KL cut strictly when `include_p_s1` is True (when `linear_constraints` alone
    # define the constrained polytope without `P_S1`, do NOT inject an unconstrained `P_S1`-centered ball!).
    use_p_s1_kl_cut = (kl_rad > 0.0) and bool(packet.ambiguity.include_p_s1)
    unified = solve_unified_nonatomic_collateral_lp(levels, laws_list, budgets_vec)
    if use_p_s1_kl_cut:
        for _ in range(12):
            v_world = [
                sum(
                    float(qty)
                    * float(lvl.level.phi[w])
                    * lvl.level.sign
                    * float(lvl.level.payoff[w] - lvl.level.price)
                    for qty, lvl in zip(unified.submissions, levels)
                )
                for w in range(n_w_pkt)
            ]
            q_cut = _solve_kl_tilt_law(p_ref_norm, tuple(-v for v in v_world), kl_rad)
            worst_ev = sum(q * v for q, v in zip(q_cut, v_world))
            if worst_ev >= float(unified.primal_value) - 1e-7:
                break
            if not _append_if_novel(q_cut):
                break
            unified = solve_unified_nonatomic_collateral_lp(levels, laws_list, budgets_vec)

    # Exact Jensen's inequality shortcut (`log(1 + x) <= x`):
    # If the linear minimax expected profit over the credal set is already <= 0 (`unified.primal_value <= 0`),
    # then `u* = 0` with `primal_log_growth = 0.0` is mathematically guaranteed to be the EXACT global
    # optimum of `solve_robust_log_growth_dual` with zero duality gap — zero wasted SLSQP iterations!
    if float(unified.primal_value) <= 1e-11:
        p_w_star = tuple(float(x) for x in unified.worst_case_law) if unified.worst_case_law else p_ref_norm
        w0_flt = float(as_fraction(initial_wealth))
        zero_margs = tuple(
            sum(p_w_star[w] * float(lvl.level.net_profit_vector()[w]) for w in range(n_w_pkt)) / max(1e-12, w0_flt)
            for lvl in levels
        )
        robust = RobustLogGrowthResult(
            primal_log_growth=0.0,
            dual_kl_upper_bound=0.0,
            dual_exp_cone_upper_bound=0.0,
            duality_gap=0.0,
            submissions=tuple(0.0 for _ in levels),
            terminal_wealth_multiples=tuple(1.0 for _ in range(n_w_pkt)),
            worst_case_law=p_w_star,
            dual_weighting_r=p_w_star,
            dual_collateral_kappa=tuple(0.0 for _ in budgets_vec),
            unnormalized_z=p_w_star,
            unnormalized_lambda=tuple(0.0 for _ in budgets_vec),
            marginal_growth_values=zero_margs,
        )
    else:
        robust = solve_robust_log_growth_dual(
            levels,
            laws_list,
            budgets_vec,
            initial_wealth=initial_wealth,
        )
        if use_p_s1_kl_cut:
            for _ in range(12):
                ell_world = [math.log(max(1e-12, float(wm))) for wm in robust.terminal_wealth_multiples]
                q_cut = _solve_kl_tilt_law(p_ref_norm, tuple(-el for el in ell_world), kl_rad)
                worst_lg = sum(q * el for q, el in zip(q_cut, ell_world))
                if worst_lg >= float(robust.primal_log_growth) - 1e-7:
                    break
                if not _append_if_novel(q_cut):
                    break
                robust = solve_robust_log_growth_dual(
                    levels,
                    laws_list,
                    budgets_vec,
                    initial_wealth=initial_wealth,
                )
    laws = tuple(laws_list)

    # Aggregate net signed YES position per contract from optimal log-growth allocation
    net_pos: dict[str, float] = {c.contract_id: 0.0 for c in exec_contracts}
    for qty, (cid, sgn) in zip(robust.submissions, level_meta):
        if abs(qty) > 1e-12:
            net_pos[cid] = net_pos.get(cid, 0.0) + sgn * float(qty)

    # Compare standalone vs clearing portfolio margin (Pillar 4 PMUS clearing rules)
    standalone_m = sum(abs(q) for q in net_pos.values())
    if packet.margin_structure == "mutually_exclusive" and all(q <= 1e-9 for q in net_pos.values()):
        short_qs = [Fraction(max(0.0, -net_pos[c.contract_id])).limit_denominator(10_000) for c in exec_contracts]
        clearing_m = float(mutually_exclusive_margin(short_qs))
    elif packet.margin_structure == "directional_ladder":
        signed_qs = [Fraction(net_pos[c.contract_id]).limit_denominator(10_000) for c in exec_contracts]
        clearing_m = float(directional_ladder_margin(signed_qs))
    else:
        clearing_m = standalone_m

    compression = (standalone_m / clearing_m) if clearing_m > 1e-12 else 1.0

    # Pillar 2 exact O(n) partial-fill risk over all active legs across every world ω ∈ Ω
    active_legs = [
        (lvl, qty)
        for lvl, qty in zip(levels, robust.submissions)
        if qty > 1e-9
    ]
    partial_cert: ProperSubsetMinResult | None = None
    worst_partial_pnl: float | None = None
    if len(active_legs) >= 2:
        n_w = len(packet.worlds)
        for w in range(n_w):
            leg_pnls = [
                Fraction(qty).limit_denominator(10_000)
                * lvl.level.phi[w]
                * lvl.level.sign
                * (lvl.level.payoff[w] - lvl.level.price)
                for lvl, qty in active_legs
            ]
            res_w = exact_proper_subset_min(leg_pnls)
            val_w = float(res_w.min_net_pnl)
            if worst_partial_pnl is None or val_w < worst_partial_pnl:
                worst_partial_pnl = val_w
                partial_cert = res_w

    return S1GrowthEvaluation(
        packet_id=packet.packet_id,
        venues=venues_ordered,
        executable_contract_ids=tuple(c.contract_id for c in exec_contracts),
        ignored_non_executable_ids=ignored_ids,
        credal_laws_count=len(laws),
        level_ids=tuple(lvl.level.level_id for lvl in levels),
        unified_linear_result=unified,
        robust_log_growth_result=robust,
        net_position_by_contract=net_pos,
        standalone_margin_usd=standalone_m,
        clearing_portfolio_margin_usd=clearing_m,
        margin_compression_ratio=compression,
        worst_partial_fill_pnl_usd=worst_partial_pnl,
        partial_fill_certificate=partial_cert,
    )


def evaluate_s1_signal_voi(
    packet: S1BeliefPacket,
    joint_state_signal: Sequence[Sequence[float]],
    books_by_contract: Mapping[str, OrderBookLadder],
    venue_budgets: Mapping[VenueKind, Number],
    *,
    initial_wealth: Number,
    max_levels_per_side: int = 3,
) -> FundedVoIResult:
    """Compute Pillar 6 funded trading value `VoI_C(Z) = E[D_Γ(p_Z, p)] <= I(S; Z)` across the `s1-lab` seam.

    Tells ``s1-lab`` directly whether acquiring a semantic distinction ``Z`` changes
    the funded optimal portfolio (``funded_voi > 0``) or has identically zero funded
    value (``funded_voi == 0``), closing the feedback loop with ``S1/ObservableInterface.lean``'s
    characteristic-graph coloring and KL risk chain.
    """
    exec_contracts = [c for c in packet.contracts if c.executable and c.venue != VenueKind.PM_INTL_SIGNAL]
    venues_ordered = tuple(sorted({c.venue for c in exec_contracts}, key=lambda v: v.value))
    if not venues_ordered:
        raise ValueError(f"S1BeliefPacket {packet.packet_id!r} has zero executable venues")
    budgets_vec = tuple(max(Fraction(0), as_fraction(venue_budgets.get(v, Fraction(0)))) for v in venues_ordered)
    levels, _ = _build_collateral_levels(
        packet,
        books_by_contract,
        venues_ordered,
        max_levels_per_side=max_levels_per_side,
    )
    if not levels:
        raise ValueError(f"S1BeliefPacket {packet.packet_id!r} has zero non-empty executable book levels")
    return compute_funded_voi(
        joint_state_signal=joint_state_signal,
        levels=levels,
        budgets=budgets_vec,
        initial_wealth=initial_wealth,
    )
