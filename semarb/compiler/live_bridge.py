"""Live SettlementSpec Compiler Bridge, Non-Binary Joint World Spaces, VoI Brackets & Graded Valuation.

Eliminates slug regexes, prose keyword heuristics, hardcoded `.99` tolerances, binary 0-1 semantic
collapse, and ungrounded Gaussian z-score proxies by compiling live multi-venue exchange metadata and
non-binary multi-contract world tables directly into SemArb's typed Rulebook IR (`semarb.compiler.ir`),
exact `ClashMarket` duality solver (`semarb.core.clash_duality.solve_clash`), disagreement engine
(`semarb.compiler.disagreement`), and exact rational LP (`semarb.core.exact_lp`).

Core capabilities:
  1. `SettlementSpec` + `compile_pmus_contract_spec` / `compile_kalshi_contract_spec`: Parses structured
     exchange terms into canonical specifications keyed by `(fixing_source, observation_rule, fixing_end_ms)`
     with ZERO prose keyword/substring heuristics.
  2. `compile_and_certify_portfolio`: Discretizes official rounded settlement lattices (`10^-price_decimals`)
     with ZERO discretization error and certifies complete baskets + every proper partial-fill subset.
  3. `JointCellSpec` + `compile_joint_cell_market`: First-class non-binary multi-contract world tables
     with explicit per-cell `CellStatus` (`FEASIBLE` / `IMPOSSIBLE` / `UNEXAMINED`), natively compiling all
     7 two-contract logical relations (`equivalent`, `a_implies_b`, `b_implies_a`, `negation`,
     `mutually_exclusive`, `collectively_exhaustive`, `logically_independent`) and arbitrary `k`-contract
     world tables directly into `RulebookCompiler` + `ClashMarket`.
  4. `SemanticVoIBracket` (`evaluate_joint_cell_voi_bracket`, `evaluate_settlement_voi_bracket`): Replaces
     binary 0-1 collapse with explicit exact `[L, U]` Value-of-Information brackets — distinguishing
     unexamined prose/cells from confirmed ambiguity and emitting `SourceInquiryTicket`s ONLY when
     `voi_usd = U - L > materiality_threshold`.
  5. `GradedSemanticValuation` (`evaluate_graded_semantic_portfolio`): Exact rational credal (interval-
     probability) valuation over any compiled world space, unifying certified 0-1 arbitrage (vacuous
     `[0, 1]` beliefs) with graded non-binary semantic edges (exact `[ev_lo, ev_hi]`, named loss-bearing
     worlds, worst-case tail loss, and upper probability mass on losing worlds).
  6. `compute_venue_collateral_shadow_price` & `compute_twap_flip_bounds`: Exact counterfactual venue
     collateral shadow prices and exact deterministic TWAP remaining-average flip certificates.
"""

from __future__ import annotations

from dataclasses import dataclass
import enum
from fractions import Fraction
import hashlib
import itertools
import json
from types import MappingProxyType
from typing import Any, Mapping, Sequence

from semarb.compiler.compile import CompilationReceipt, RulebookCompiler
from semarb.compiler.disagreement import (
    DisagreementReport,
    SourceInquiryTicket,
    analyze_interpretation_disagreement,
)
from semarb.compiler.ir import AtomPred, ClauseExpr, ContractProgram, FactVar, OracleSpec, RuleSection
from semarb.core.clash_duality import (
    ClashCertificate,
    ClashMarket,
    OrderBookLadder,
    certify_portfolio,
    solve_clash,
)
from semarb.core.epistemic import B3, FactualContradiction, Number, Settlement, VenueDisputeMap, as_fraction
from semarb.core.exact_lp import LPStatus, StandardFormLP, solve as solve_exact_lp
from semarb.core.factor_graph import SemanticFactorGraph, World
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import exact_proper_subset_min
from semarb.live.feeds import LiveBookSnapshot, _frac, _parse_iso_ms


class ObservationRule(enum.Enum):
    """Typed fixing observation schedule (NEVER inferred from market slugs!)."""

    TWAP_60S_1S = "twap_60s_1s"  # 60 consecutive 1-second samples ending at fixing_end_ms
    TWAP_60M_1M = "twap_60m_1m"  # 60 consecutive 1-minute samples over the hour (e.g. PMUS 1h UpDown)
    SINGLE_PRINT = "single_print"  # Single timestamp official fixing print
    OFFICIAL_FIRST_RELEASE = "official_first_release"  # Macro initial/advance agency release
    OFFICIAL_REVISED_RELEASE = "official_revised_release"  # Macro revised/final agency release
    UNKNOWN = "unknown"


@dataclass(frozen=True, slots=True)
class FixingKey:
    """Canonical semantic equivalence key for a fixing random variable.

    Two contracts share a `FactVar` in the compiler IFF they have identical `FixingKey`.
    """

    fixing_source: str  # e.g. "CF_BENCHMARKS:BRTI", "BLS:CPI_YOY"
    observation_rule: ObservationRule
    fixing_end_ms: int
    price_decimals: int

    @property
    def var_name(self) -> str:
        safe_src = self.fixing_source.replace(":", "_").replace("-", "_").lower()
        return f"fix_{safe_src}_{self.observation_rule.value}_{self.fixing_end_ms}"


@dataclass(frozen=True, slots=True)
class SettlementSpec:
    """Canonical typed settlement specification compiled directly from exchange metadata/rules."""

    contract_id: str
    venue: VenueKind
    underlying: str
    fixing_key: FixingKey
    predicate_kind: str  # "above" | "below" | "range" | "up_or_down"
    lower: Fraction | None = None
    upper: Fraction | None = None
    lower_inclusive: bool = True
    upper_inclusive: bool = True
    window_start_ms: int | None = None
    exchange_index: int = 0
    source_rule_text: str = ""

    def content_hash(self) -> str:
        payload = json.dumps(
            {
                "contract_id": self.contract_id,
                "venue": self.venue.value,
                "underlying": self.underlying,
                "fixing_source": self.fixing_key.fixing_source,
                "observation_rule": self.fixing_key.observation_rule.value,
                "fixing_end_ms": self.fixing_key.fixing_end_ms,
                "price_decimals": self.fixing_key.price_decimals,
                "predicate_kind": self.predicate_kind,
                "lower": None if self.lower is None else str(self.lower),
                "upper": None if self.upper is None else str(self.upper),
                "lower_inclusive": self.lower_inclusive,
                "upper_inclusive": self.upper_inclusive,
            },
            sort_keys=True,
        )
        return hashlib.sha256(payload.encode("utf-8")).hexdigest()[:16]

    def breakpoints(self) -> tuple[Fraction, ...]:
        pts: list[Fraction] = []
        if self.lower is not None:
            pts.append(self.lower)
        if self.upper is not None:
            pts.append(self.upper)
        return tuple(sorted(set(pts)))

    def to_atom_pred(self, var_name: str) -> AtomPred:
        if self.predicate_kind in ("above", "up_or_down"):
            if self.lower is None:
                raise ValueError(f"{self.contract_id}: {self.predicate_kind} requires lower threshold")
            return AtomPred.ge(var_name, self.lower) if self.lower_inclusive else AtomPred.gt(var_name, self.lower)
        if self.predicate_kind == "below":
            if self.upper is None:
                raise ValueError(f"{self.contract_id}: below requires upper threshold")
            return AtomPred.le(var_name, self.upper) if self.upper_inclusive else AtomPred.lt(var_name, self.upper)
        if self.predicate_kind in ("range", "between"):
            preds: list[AtomPred] = []
            if self.lower is not None:
                preds.append(AtomPred.ge(var_name, self.lower) if self.lower_inclusive else AtomPred.gt(var_name, self.lower))
            if self.upper is not None:
                preds.append(AtomPred.le(var_name, self.upper) if self.upper_inclusive else AtomPred.lt(var_name, self.upper))
            if not preds:
                raise ValueError(f"{self.contract_id}: range requires at least one bound")
            return preds[0] if len(preds) == 1 else AtomPred.all_of(*preds)
        raise ValueError(f"unsupported predicate_kind {self.predicate_kind!r}")


def _resolve_structured_observation_rule(
    *,
    structured_terms: Mapping[str, Any] | None = None,
    resolved_observation_rule: ObservationRule | None = None,
) -> ObservationRule:
    """Resolve `ObservationRule` strictly from explicit typed fields (ZERO prose keyword/substring proxying!).

    Unstructured English rulebook prose (`description`, `rules_primary`) is NEVER parsed by keyword
    heuristics here: if no explicit typed rule or verified product-spec binding is present, returns
    `ObservationRule.UNKNOWN` so unresolved prose preserves `U` honestly until a semantic reader resolves it.
    """
    if resolved_observation_rule is not None:
        return resolved_observation_rule
    st = structured_terms or {}
    explicit = str(st.get("observationRule") or st.get("observation_rule") or "").strip().lower()
    if explicit:
        for rule in ObservationRule:
            if rule.value == explicit:
                return rule
    return ObservationRule.UNKNOWN


# Typed CFTC product-spec registry for Polymarket US crypto contracts (`CPC*.pdf`),
# keyed strictly on exchange-emitted structured `(marketType, horizon)` enum fields (ZERO slug or prose checks!).
_PMUS_TYPED_PRODUCT_OBS_RULES: dict[tuple[str, str], ObservationRule] = {
    ("ASSET_PRICE_MARKET_TYPE_UP_DOWN", "5m"): ObservationRule.TWAP_60S_1S,
    ("ASSET_PRICE_MARKET_TYPE_UP_DOWN", "15m"): ObservationRule.TWAP_60S_1S,
    ("ASSET_PRICE_MARKET_TYPE_UP_DOWN", "1h"): ObservationRule.TWAP_60M_1M,
    ("ASSET_PRICE_MARKET_TYPE_ABOVE_BELOW", "hourly"): ObservationRule.TWAP_60S_1S,
    ("ASSET_PRICE_MARKET_TYPE_ABOVE", "hourly"): ObservationRule.TWAP_60S_1S,
}


def compile_pmus_contract_spec(
    market: Mapping[str, Any],
    *,
    event_end_iso: str = "",
    resolved_observation_rule: ObservationRule | None = None,
) -> SettlementSpec | None:
    """Compile a raw Polymarket US market payload into a typed `SettlementSpec` using ONLY structured `assetPriceTerms`.

    ZERO prose keyword/substring matching and ZERO slug parsing:
      - `observation_rule` comes strictly from `resolved_observation_rule`, explicit `assetPriceTerms.observationRule`,
        or the typed `(marketType, horizon)` CFTC product-spec registry; otherwise `ObservationRule.UNKNOWN`.
      - Predicate kind and inclusivity come strictly from structured `assetPriceTerms` fields (`marketType`,
        `direction`, `rangeLower`, `rangeUpper`, `strike`, `priceToBeat`, `lowerInclusive`, `upperInclusive`).
    """
    apt = market.get("assetPriceTerms")
    if not isinstance(apt, Mapping) or not apt:
        return None
    slug = str(market.get("slug") or "").strip()
    if not slug:
        return None

    desc = str(market.get("description") or "")
    idx_sym = str(apt.get("indexSymbol") or "").strip().upper()
    asset_obj = apt.get("asset") if isinstance(apt.get("asset"), Mapping) else {}
    underlying = str(asset_obj.get("symbol") or "").strip().upper()
    if not underlying and idx_sym:
        underlying = idx_sym.split("USD", 1)[0].replace("BRTI", "BTC")

    fixing_source = f"CF_BENCHMARKS:{idx_sym}" if idx_sym else (f"EXCHANGE:{underlying}" if underlying else "UNKNOWN")
    decimals = int(apt.get("priceDecimals") if apt.get("priceDecimals") is not None else 2)
    win_start_ms = _parse_iso_ms(apt.get("windowStart") or market.get("gameStartTime"))
    # Prefer exact `assetPriceTerms.windowEnd` over `market.endDate` (PMUS sets market.endDate +30m after windowEnd!)
    win_end_ms = _parse_iso_ms(apt.get("windowEnd") or event_end_iso or market.get("endDate"))
    if win_end_ms is None:
        return None
    # Snap fixing_end_ms to exact second boundary
    win_end_ms = (win_end_ms // 1000) * 1000

    mtype = str(apt.get("marketType") or "").strip().upper()
    horizon = str(apt.get("horizon") or "").strip().lower()
    direction = str(apt.get("direction") or "").strip().upper()

    obs_rule = _resolve_structured_observation_rule(
        structured_terms=apt,
        resolved_observation_rule=resolved_observation_rule,
    )
    if obs_rule is ObservationRule.UNKNOWN and idx_sym in ("BRTI", "ETHUSD_RTI", "SOLUSD_RTI", "XRPUSD_RTI", "DOGEUSD_RTI"):
        obs_rule = _PMUS_TYPED_PRODUCT_OBS_RULES.get((mtype, horizon), ObservationRule.UNKNOWN)

    lo = _frac(apt.get("rangeLower"))
    hi = _frac(apt.get("rangeUpper"))
    strike = _frac(apt.get("strike"))
    ptb = _frac(apt.get("priceToBeat"))

    lo_inc_explicit = apt.get("lowerInclusive") if apt.get("lowerInclusive") is not None else apt.get("lower_inclusive")
    hi_inc_explicit = apt.get("upperInclusive") if apt.get("upperInclusive") is not None else apt.get("upper_inclusive")

    if lo is not None or hi is not None or mtype == "ASSET_PRICE_MARKET_TYPE_RANGE":
        pred_kind = "range"
        lower, upper = lo, hi
        lo_inc = bool(lo_inc_explicit) if lo_inc_explicit is not None else True
        hi_inc = bool(hi_inc_explicit) if hi_inc_explicit is not None else True
    elif ptb is not None or mtype == "ASSET_PRICE_MARKET_TYPE_UP_DOWN":
        pred_kind = "up_or_down"
        lower, upper = ptb, None
        lo_inc = bool(lo_inc_explicit) if lo_inc_explicit is not None else True
        hi_inc = True
    elif strike is not None:
        if direction == "ASSET_PRICE_DIRECTION_BELOW":
            pred_kind = "below"
            lower, upper = None, strike
            lo_inc = True
            hi_inc = bool(hi_inc_explicit) if hi_inc_explicit is not None else True
        else:
            pred_kind = "above"
            lower, upper = strike, None
            lo_inc = bool(lo_inc_explicit) if lo_inc_explicit is not None else True
            hi_inc = True
    else:
        return None

    fk = FixingKey(
        fixing_source=fixing_source,
        observation_rule=obs_rule,
        fixing_end_ms=win_end_ms,
        price_decimals=decimals,
    )
    return SettlementSpec(
        contract_id=slug,
        venue=VenueKind.PMUS,
        underlying=underlying,
        fixing_key=fk,
        predicate_kind=pred_kind,
        lower=lower,
        upper=upper,
        lower_inclusive=lo_inc,
        upper_inclusive=hi_inc,
        window_start_ms=win_start_ms,
        exchange_index=0,
        source_rule_text=desc,
    )


_KALSHI_SERIES_TO_FIXING: dict[str, tuple[str, str, int, ObservationRule]] = {
    "KXBTC15M": ("BTC", "CF_BENCHMARKS:BRTI", 2, ObservationRule.TWAP_60S_1S),
    "KXBTCD": ("BTC", "CF_BENCHMARKS:BRTI", 2, ObservationRule.TWAP_60S_1S),
    "KXBTC": ("BTC", "CF_BENCHMARKS:BRTI", 2, ObservationRule.TWAP_60S_1S),
    "KXETH15M": ("ETH", "CF_BENCHMARKS:ETHUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXETHD": ("ETH", "CF_BENCHMARKS:ETHUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXETH": ("ETH", "CF_BENCHMARKS:ETHUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXSOL15M": ("SOL", "CF_BENCHMARKS:SOLUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXSOLD": ("SOL", "CF_BENCHMARKS:SOLUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXSOL": ("SOL", "CF_BENCHMARKS:SOLUSD_RTI", 2, ObservationRule.TWAP_60S_1S),
    "KXXRP15M": ("XRP", "CF_BENCHMARKS:XRPUSD_RTI", 4, ObservationRule.TWAP_60S_1S),
    "KXXRPD": ("XRP", "CF_BENCHMARKS:XRPUSD_RTI", 4, ObservationRule.TWAP_60S_1S),
    "KXDOGE15M": ("DOGE", "CF_BENCHMARKS:DOGEUSD_RTI", 4, ObservationRule.TWAP_60S_1S),
    "KXINXU": ("SPX", "S&P_DJI:SPX", 2, ObservationRule.SINGLE_PRINT),
    "KXNASDAQ100U": ("NDX", "NASDAQ:NDX", 2, ObservationRule.SINGLE_PRINT),
    "KXCPI": ("CPI", "BLS:CPI_MOM", 1, ObservationRule.OFFICIAL_FIRST_RELEASE),
    "KXCPIYOY": ("CPI_YOY", "BLS:CPI_YOY", 1, ObservationRule.OFFICIAL_FIRST_RELEASE),
    "KXGDP": ("GDP", "BEA:GDP_QOQ", 1, ObservationRule.OFFICIAL_FIRST_RELEASE),
}


def compile_kalshi_contract_spec(
    market: Mapping[str, Any],
    *,
    exchange_index: int = 0,
    resolved_observation_rule: ObservationRule | None = None,
) -> SettlementSpec | None:
    """Compile a raw Kalshi market payload into a typed `SettlementSpec` using ONLY structured fields.

    ZERO prose keyword/substring matching: `rules_primary` is preserved verbatim in `source_rule_text`
    for semantic readers/audit provenance, NEVER inspected with string heuristics!
    """
    ticker = str(market.get("ticker") or "").strip()
    if not ticker:
        return None
    series = str(market.get("series_ticker") or ticker.split("-", 1)[0]).strip().upper()
    desc = str(market.get("rules_primary") or market.get("subtitle") or "")
    exp_ms = _parse_iso_ms(market.get("close_time") or market.get("expiration_time") or market.get("expected_expiration_time"))
    if exp_ms is None:
        return None
    exp_ms = (exp_ms // 1000) * 1000

    meta = _KALSHI_SERIES_TO_FIXING.get(series)
    if meta is not None:
        underlying, fixing_source, decimals, default_obs = meta
    else:
        underlying = series
        fixing_source = str(market.get("fixing_source") or f"KALSHI:{series}")
        decimals = int(market.get("price_decimals") if market.get("price_decimals") is not None else 2)
        default_obs = ObservationRule.UNKNOWN

    explicit_obs = _resolve_structured_observation_rule(
        structured_terms=market,
        resolved_observation_rule=resolved_observation_rule,
    )
    obs_rule = explicit_obs if explicit_obs is not ObservationRule.UNKNOWN else default_obs

    strike_type = str(market.get("strike_type") or "").strip().lower()
    fl = _frac(market.get("floor_strike"))
    cp = _frac(market.get("cap_strike"))
    lo_inc_explicit = market.get("lower_inclusive")
    hi_inc_explicit = market.get("upper_inclusive")

    if strike_type == "greater":
        if fl is None:
            return None
        pred_kind = "above"
        lower, upper = fl, None
        lo_inc = bool(lo_inc_explicit) if lo_inc_explicit is not None else False
        hi_inc = True
    elif strike_type == "greater_or_equal":
        if fl is None:
            return None
        pred_kind = "above"
        lower, upper = fl, None
        lo_inc = bool(lo_inc_explicit) if lo_inc_explicit is not None else True
        hi_inc = True
    elif strike_type in ("less", "less_or_equal"):
        bound = cp if cp is not None else fl
        if bound is None:
            return None
        pred_kind = "below"
        lower, upper = None, bound
        lo_inc = True
        hi_inc = bool(hi_inc_explicit) if hi_inc_explicit is not None else (strike_type == "less_or_equal")
    elif strike_type == "between":
        if fl is None and cp is None:
            return None
        pred_kind = "range"
        lower, upper = fl, cp
        lo_inc = bool(lo_inc_explicit) if lo_inc_explicit is not None else True
        hi_inc = bool(hi_inc_explicit) if hi_inc_explicit is not None else True
    elif fl is not None and cp is not None:
        pred_kind = "range"
        lower, upper = fl, cp
        lo_inc = bool(lo_inc_explicit) if lo_inc_explicit is not None else True
        hi_inc = bool(hi_inc_explicit) if hi_inc_explicit is not None else True
    elif fl is not None:
        pred_kind = "above"
        lower, upper = fl, None
        lo_inc = bool(lo_inc_explicit) if lo_inc_explicit is not None else False
        hi_inc = True
    else:
        return None

    fk = FixingKey(
        fixing_source=fixing_source,
        observation_rule=obs_rule,
        fixing_end_ms=exp_ms,
        price_decimals=decimals,
    )
    return SettlementSpec(
        contract_id=ticker,
        venue=VenueKind.KALSHI,
        underlying=underlying,
        fixing_key=fk,
        predicate_kind=pred_kind,
        lower=lower,
        upper=upper,
        lower_inclusive=lo_inc,
        upper_inclusive=hi_inc,
        exchange_index=int(market.get("exchange_index") or exchange_index),
        source_rule_text=desc,
    )


# --------------------------------------------------------------------------- #
# Exact Discretization, RulebookCompiler Bridge & Partial-Fill Certification
# --------------------------------------------------------------------------- #


def build_exact_settlement_fact_var(
    fk: FixingKey,
    specs: Sequence[SettlementSpec],
    *,
    var_name_override: str | None = None,
) -> FactVar:
    """Construct an exact ordered rational `FactVar` covering ALL rounded settlement worlds with zero error.

    For quantum `q = 10^-price_decimals` and sorted breakpoints `b_1 < ... < b_m`:
      - includes `b_1 - q` (all S < b_1),
      - every exact breakpoint `b_i` (exact tie-rule boundary),
      - an interior representative `b_i + q` whenever `b_{i+1} - b_i > q` (all S in (b_i, b_{i+1})),
      - `b_m + q` (all S > b_m).
    """
    vname = var_name_override or fk.var_name
    q = Fraction(1, 10 ** max(0, fk.price_decimals))
    bps = sorted({bp for sp in specs for bp in sp.breakpoints()})
    if not bps:
        return FactVar.numeric_buckets(vname, [Fraction(0)], ["0"])

    reps: list[Fraction] = [bps[0] - q]
    labels: list[str] = [f"<{bps[0]}"]
    for idx, bp in enumerate(bps):
        reps.append(bp)
        labels.append(f"={bp}")
        if idx + 1 < len(bps):
            nxt = bps[idx + 1]
            if nxt - bp > q:
                reps.append(bp + q)
                labels.append(f"({bp},{nxt})")
    reps.append(bps[-1] + q)
    labels.append(f">{bps[-1]}")
    return FactVar.numeric_buckets(vname, reps, labels)


@dataclass(frozen=True, slots=True)
class PartialFillContingency:
    """Exact certified payoff & worst-case world if ONLY `filled_indices` execute out of a multi-leg basket."""

    filled_contract_ids: tuple[str, ...]
    missing_contract_ids: tuple[str, ...]
    partial_cost_usd: Fraction
    worst_case_payoff_usd: Fraction
    worst_case_net_pnl_usd: Fraction
    adversarial_world: dict[str, str]


@dataclass(frozen=True, slots=True)
class CertifiedBasketReport:
    """Complete-basket + every-partial-fill mathematical certificate over live compiled contracts."""

    fixing_keys: tuple[FixingKey, ...]
    contract_ids: tuple[str, ...]
    venues: tuple[VenueKind, ...]
    portfolio: tuple[Fraction, ...]
    complete_cost_usd: Fraction
    complete_min_payoff_usd: Fraction
    complete_net_arb_usd: Fraction
    clash_certificate: ClashCertificate
    receipt: CompilationReceipt
    partial_fill_contingencies: tuple[PartialFillContingency, ...]
    max_partial_fill_loss_usd: Fraction

    @property
    def has_certified_arb(self) -> bool:
        return self.complete_net_arb_usd > 0


def _certify_compiled_market(
    market: ClashMarket,
    receipt: CompilationReceipt,
    *,
    fixing_keys: tuple[FixingKey, ...],
    contract_ids: tuple[str, ...],
    venues: tuple[VenueKind, ...],
    evaluate_partial_fills: bool = True,
) -> CertifiedBasketReport:
    """Solve `ClashMarket` and certify every non-empty proper partial-fill contingency."""
    cert = solve_clash(market)
    port = cert.primal.portfolio
    comp_cost = cert.primal.execution_cost
    comp_min_pay = cert.primal.payoff_lower_bound
    comp_net = comp_min_pay - comp_cost

    active_idx = [i for i, q in enumerate(port) if q != 0]
    contingencies: list[PartialFillContingency] = []
    max_part_loss = Fraction(0)

    if evaluate_partial_fills and 2 <= len(active_idx) <= 6:
        n = len(port)
        for r in range(1, len(active_idx)):
            for subset in itertools.combinations(active_idx, r):
                sub_set = set(subset)
                sub_port = tuple(port[i] if i in sub_set else Fraction(0) for i in range(n))
                pcert = certify_portfolio(market, sub_port)
                net_pnl = pcert.payoff_lower_bound - pcert.execution_cost
                loss = max(Fraction(0), -net_pnl)
                if loss > max_part_loss:
                    max_part_loss = loss
                adv_world = receipt.decode_world(pcert.worst_world) if pcert.worst_world is not None else {}
                contingencies.append(
                    PartialFillContingency(
                        filled_contract_ids=tuple(contract_ids[i] for i in subset),
                        missing_contract_ids=tuple(contract_ids[i] for i in active_idx if i not in sub_set),
                        partial_cost_usd=pcert.execution_cost,
                        worst_case_payoff_usd=pcert.payoff_lower_bound,
                        worst_case_net_pnl_usd=net_pnl,
                        adversarial_world=adv_world,
                    )
                )
    elif evaluate_partial_fills and len(active_idx) > 6:
        # Exact O(n) arbitrary-size nonempty proper-subset partial-fill certification via clique-additive
        # minimization + `proper_subset_partial_fill_exact` (ZERO `n > 6` cutoff!).
        n = len(port)
        oracle = market.graph.oracle()
        leg_costs = {i: market.instruments[i].book.cost(port[i]) for i in active_idx}

        def _min_neg_over(subset_indices: Sequence[int]) -> tuple[Fraction, Any]:
            psi = [Fraction(0)] * market.graph.num_states
            for idx in subset_indices:
                pos = port[idx]
                inst = market.instruments[idx]
                lc = leg_costs[idx]
                base = market.graph.state_range(inst.clique)[0]
                for local, interval in enumerate(inst.payoffs):
                    r_val = pos * (interval.lo if pos > 0 else interval.hi) - lc
                    if r_val < 0:
                        psi[base + local] += r_val
            res = oracle.minimize(tuple(psi))
            if res is None:
                raise RuntimeError("market factor graph is empty during partial-fill certification")
            return res.value, res.world

        def _world_leg_pnls(world: Any) -> list[Fraction]:
            pbox = market.payoff_box(world)
            out: list[Fraction] = []
            for idx in active_idx:
                pos = port[idx]
                iv = pbox[idx]
                out.append(pos * (iv.lo if pos > 0 else iv.hi) - leg_costs[idx])
            return out

        min_all, w_star = _min_neg_over(active_idx)
        r_star = _world_leg_pnls(w_star)
        neg_local = [k for k, val in enumerate(r_star) if val < 0]
        attaining_subset: tuple[int, ...]
        if 0 < len(neg_local) < len(active_idx):
            attaining_subset = tuple(active_idx[k] for k in neg_local)
        elif len(neg_local) == len(active_idx):
            best_val: Fraction | None = None
            best_sub: tuple[int, ...] = tuple(active_idx[:-1])
            for drop_k in range(len(active_idx)):
                cand_idx = [idx for k, idx in enumerate(active_idx) if k != drop_k]
                c_val, c_world = _min_neg_over(cand_idx)
                c_pnls = _world_leg_pnls(c_world)
                c_neg = [idx for k, idx in enumerate(active_idx) if k != drop_k and c_pnls[k] < 0]
                if not c_neg:
                    continue
                if best_val is None or c_val < best_val:
                    best_val = c_val
                    best_sub = tuple(c_neg)
            attaining_subset = best_sub
        else:
            prop_res = exact_proper_subset_min(r_star)
            attaining_subset = tuple(active_idx[k] for k in prop_res.attaining_indices)

        sub_set = set(attaining_subset)
        sub_port = tuple(port[i] if i in sub_set else Fraction(0) for i in range(n))
        pcert = certify_portfolio(market, sub_port)
        net_pnl = pcert.payoff_lower_bound - pcert.execution_cost
        max_part_loss = max(Fraction(0), -net_pnl)
        adv_world = receipt.decode_world(pcert.worst_world) if pcert.worst_world is not None else {}
        contingencies.append(
            PartialFillContingency(
                filled_contract_ids=tuple(contract_ids[i] for i in attaining_subset),
                missing_contract_ids=tuple(contract_ids[i] for i in active_idx if i not in sub_set),
                partial_cost_usd=pcert.execution_cost,
                worst_case_payoff_usd=pcert.payoff_lower_bound,
                worst_case_net_pnl_usd=net_pnl,
                adversarial_world=adv_world,
            )
        )

    return CertifiedBasketReport(
        fixing_keys=fixing_keys,
        contract_ids=contract_ids,
        venues=venues,
        portfolio=port,
        complete_cost_usd=comp_cost,
        complete_min_payoff_usd=comp_min_pay,
        complete_net_arb_usd=comp_net,
        clash_certificate=cert,
        receipt=receipt,
        partial_fill_contingencies=tuple(contingencies),
        max_partial_fill_loss_usd=max_part_loss,
    )


def _build_settlement_programs(
    specs: Sequence[SettlementSpec],
    *,
    share_candidate_lattice: bool = False,
) -> tuple[list[ContractProgram], tuple[FixingKey, ...], dict[str, str]]:
    """Build `ContractProgram`s for `SettlementSpec`s, returning `(programs, unique_fks, contract_to_var)`.

    When `share_candidate_lattice=True`, contracts sharing `(fixing_source, fixing_end_ms, price_decimals)`
    use the group's union breakpoints on their respective `FactVar`s so exact `AtomPred.var_eq` constraints
    can link unexamined `ObservationRule.UNKNOWN` variables to candidate fixing variables during VoI bracketing.
    """
    by_var_key: dict[tuple[FixingKey, str], list[SettlementSpec]] = {}
    unique_fks: list[FixingKey] = []
    seen_fks: set[FixingKey] = set()
    by_candidate_group: dict[tuple[str, int, int], list[SettlementSpec]] = {}

    for sp in specs:
        if sp.fixing_key not in seen_fks:
            seen_fks.add(sp.fixing_key)
            unique_fks.append(sp.fixing_key)
        iso = sp.contract_id if sp.fixing_key.observation_rule is ObservationRule.UNKNOWN else ""
        by_var_key.setdefault((sp.fixing_key, iso), []).append(sp)
        if share_candidate_lattice:
            cand_key = (sp.fixing_key.fixing_source, sp.fixing_key.fixing_end_ms, sp.fixing_key.price_decimals)
            by_candidate_group.setdefault(cand_key, []).append(sp)

    var_map_by_key: dict[tuple[FixingKey, str], FactVar] = {}
    for (fk, iso), sp_list in by_var_key.items():
        bp_specs = (
            by_candidate_group[(fk.fixing_source, fk.fixing_end_ms, fk.price_decimals)]
            if share_candidate_lattice
            else sp_list
        )
        if iso:
            safe_iso = "".join(ch if ch.isalnum() else "_" for ch in iso.lower())
            vname = f"{fk.var_name}__unresolved_{safe_iso}"
            var_map_by_key[(fk, iso)] = build_exact_settlement_fact_var(fk, bp_specs, var_name_override=vname)
        else:
            var_map_by_key[(fk, iso)] = build_exact_settlement_fact_var(fk, bp_specs)
    all_fvs = tuple(sorted(var_map_by_key.values(), key=lambda fv: fv.name))

    programs: list[ContractProgram] = []
    contract_to_var: dict[str, str] = {}
    for sp in specs:
        iso = sp.contract_id if sp.fixing_key.observation_rule is ObservationRule.UNKNOWN else ""
        fv = var_map_by_key[(sp.fixing_key, iso)]
        contract_to_var[sp.contract_id] = fv.name
        pred = sp.to_atom_pred(fv.name)
        sec = RuleSection(
            section_id="root",
            domain=sp.fixing_key.fixing_source,
            title=sp.contract_id,
            body=ClauseExpr.binary_rule(pred),
            source_text=sp.source_rule_text[:300],
            provenance=f"{sp.venue.value}:{sp.contract_id}",
        )
        programs.append(
            ContractProgram(
                contract_id=sp.contract_id,
                domain=sp.fixing_key.fixing_source,
                root_section_id="root",
                sections=(sec,),
                fact_vars=all_fvs,
                venue_map=VenueDisputeMap(B3.F),
                settlement=Settlement.binary(0, 1),
                oracle_spec=OracleSpec(
                    source_agency=sp.fixing_key.fixing_source,
                    series_id=sp.underlying,
                    revision_policy=sp.fixing_key.observation_rule.value,
                ),
            )
        )
    return programs, tuple(unique_fks), contract_to_var


def _apply_venue_executability(
    venues: Sequence[VenueKind],
    books: Sequence[OrderBookLadder],
) -> tuple[OrderBookLadder, ...]:
    """Enforce `executable_subset_monotone`: non-executable signal venues (`PM_INTL_SIGNAL`) carry
    strictly empty executable order books (`w_i ≡ 0`) so signal-only quotes never certify live arb."""
    empty = OrderBookLadder((), ())
    return tuple(empty if v is VenueKind.PM_INTL_SIGNAL else b for v, b in zip(venues, books))


def compile_and_certify_portfolio(
    specs: Sequence[SettlementSpec],
    books: Sequence[OrderBookLadder],
    *,
    fact_constraints: Sequence[AtomPred] = (),
    evaluate_partial_fills: bool = True,
) -> tuple[ClashMarket, CertifiedBasketReport]:
    """Compile arbitrary live `SettlementSpec`s into a `ClashMarket`, run `solve_clash`, and certify all partial fills!

    Contracts with identical verified `FixingKey` share one exact `FactVar`; contracts with different
    `FixingKey`s (or unexamined `ObservationRule.UNKNOWN`) receive distinct independent `FactVar`s in the
    conservative floor compilation unless explicitly linked by `fact_constraints`. To separate unexamined
    prose from confirmed independence with explicit `[L, U]` Value-of-Information brackets, call
    `evaluate_settlement_voi_bracket`.
    """
    if not specs or len(specs) != len(books):
        raise ValueError("specs and books must be non-empty and have equal length")

    venues = tuple(sp.venue for sp in specs)
    exec_books = _apply_venue_executability(venues, books)
    programs, unique_fks, _ = _build_settlement_programs(specs, share_candidate_lattice=False)
    market, receipt = RulebookCompiler.compile_market(
        programs,
        exec_books,
        fact_constraints=fact_constraints,
    )
    report = _certify_compiled_market(
        market,
        receipt,
        fixing_keys=unique_fks,
        contract_ids=tuple(sp.contract_id for sp in specs),
        venues=venues,
        evaluate_partial_fills=evaluate_partial_fills,
    )
    return market, report


# --------------------------------------------------------------------------- #
# First-Class Non-Binary Joint World Spaces (`JointCellSpec`) & VoI Brackets
# --------------------------------------------------------------------------- #


class CellStatus(enum.Enum):
    """Legacy Sprint-1 pairwise-audit cell status (kept strictly for backward-compatible unit tests).

    NOTE: The unified Stage 1–3 architecture (`semarb.universe` + `semarb.latent.world_model` /
    `controller` + `semarb.growth.s1_seam`) eliminates slow-reader triage (`UNEXAMINED`) completely
    in favor of continuous System One `S1BeliefPacket` credal laws and Pillar 6 Funded `VoI_C(Z)`.
    """

    FEASIBLE = "feasible"
    IMPOSSIBLE = "impossible"
    UNDETERMINED = "undetermined"
    UNEXAMINED = "unexamined"  # Legacy-only: forbidden in Stage 1-3 live trading pipeline!


@dataclass(frozen=True, slots=True)
class JointCellEvidence:
    """Typed provenance record for one joint outcome cell (e.g. `'TF'`)."""

    cell: str
    status: CellStatus
    reason: str = ""
    governing_clause: str = ""


def _validate_cell_label(cell: str, k: int) -> str:
    label = str(cell).strip().upper()
    if len(label) != k or any(ch not in ("T", "F") for ch in label):
        raise ValueError(f"invalid joint cell label {cell!r}: expected length-{k} string over {{'T', 'F'}}")
    return label


def classify_two_contract_relation(cells: Sequence[str]) -> str:
    """Classify an admissible cell subset over 2 binary contracts into its canonical logical relation."""
    s = frozenset(cells)
    if not s:
        return "contradiction"
    if s == frozenset({"TT", "FF"}):
        return "equivalent"
    if s == frozenset({"TT", "FT", "FF"}):
        return "a_implies_b"
    if s == frozenset({"TT", "TF", "FF"}):
        return "b_implies_a"
    if s == frozenset({"TF", "FT"}):
        return "negation"
    if s == frozenset({"TF", "FT", "FF"}):
        return "mutually_exclusive"
    if s == frozenset({"TT", "TF", "FT"}):
        return "collectively_exhaustive"
    if s == frozenset({"TT", "TF", "FT", "FF"}):
        return "logically_independent"
    return "degenerate"


@dataclass(frozen=True, slots=True)
class JointCellSpec:
    """First-class non-binary joint outcome space over `k >= 2` binary contracts.

    Represents all 7 two-contract logical relations (`equivalent`, `a_implies_b`, `b_implies_a`,
    `negation`, `mutually_exclusive`, `collectively_exhaustive`, `logically_independent`) as well as
    arbitrary `k`-contract world tables with explicit per-cell `FEASIBLE` / `IMPOSSIBLE` / `UNEXAMINED`
    epistemic provenance.
    """

    pair_id: str
    contract_ids: tuple[str, ...]
    venues: tuple[VenueKind, ...]
    cells: Mapping[str, JointCellEvidence]
    domain: str = "semantic_joint_cells"

    def __post_init__(self) -> None:
        cids = tuple(self.contract_ids)
        vens = tuple(self.venues)
        k = len(cids)
        if k < 2:
            raise ValueError("JointCellSpec requires at least 2 contracts")
        if k > 10:
            raise ValueError("JointCellSpec supports up to 10 contracts per joint table")
        if len(set(cids)) != k or any(not cid for cid in cids):
            raise ValueError("JointCellSpec contract_ids must be non-empty and unique")
        if len(vens) != k:
            raise ValueError("JointCellSpec venues length must match contract_ids length")

        normalized: dict[str, JointCellEvidence] = {}
        for raw_key, ev in self.cells.items():
            lbl = _validate_cell_label(raw_key, k)
            if not isinstance(ev, JointCellEvidence):
                raise TypeError(f"cell {lbl!r} value must be JointCellEvidence")
            if _validate_cell_label(ev.cell, k) != lbl:
                raise ValueError(f"cell key {lbl!r} disagrees with evidence.cell {ev.cell!r}")
            normalized[lbl] = JointCellEvidence(
                cell=lbl,
                status=ev.status,
                reason=ev.reason,
                governing_clause=ev.governing_clause,
            )
        # Fill any omitted cell out of 2^k explicitly as UNEXAMINED (never silently assumed impossible or feasible!).
        for tup in itertools.product(("T", "F"), repeat=k):
            lbl = "".join(tup)
            if lbl not in normalized:
                normalized[lbl] = JointCellEvidence(cell=lbl, status=CellStatus.UNEXAMINED)

        object.__setattr__(self, "contract_ids", cids)
        object.__setattr__(self, "venues", vens)
        object.__setattr__(self, "cells", MappingProxyType(normalized))

    @classmethod
    def from_cell_statuses(
        cls,
        *,
        pair_id: str,
        contract_ids: Sequence[str],
        venues: Sequence[VenueKind],
        cell_statuses: Mapping[str, CellStatus | str],
        reasons: Mapping[str, str] | None = None,
        governing_clauses: Mapping[str, str] | None = None,
        domain: str = "semantic_joint_cells",
    ) -> "JointCellSpec":
        """Construct a `JointCellSpec` directly from a `{cell: status}` table (e.g. 4-cell audit JSON)."""
        k = len(contract_ids)
        rsn = reasons or {}
        cl = governing_clauses or {}
        ev_map: dict[str, JointCellEvidence] = {}
        for raw_cell, raw_st in cell_statuses.items():
            lbl = _validate_cell_label(raw_cell, k)
            st = raw_st if isinstance(raw_st, CellStatus) else CellStatus(str(raw_st).strip().lower())
            ev_map[lbl] = JointCellEvidence(
                cell=lbl,
                status=st,
                reason=str(rsn.get(raw_cell, rsn.get(lbl, ""))),
                governing_clause=str(cl.get(raw_cell, cl.get(lbl, ""))),
            )
        return cls(
            pair_id=pair_id,
            contract_ids=tuple(contract_ids),
            venues=tuple(venues),
            cells=ev_map,
            domain=domain,
        )

    @property
    def feasible_cells(self) -> tuple[str, ...]:
        return tuple(sorted(c for c, ev in self.cells.items() if ev.status is CellStatus.FEASIBLE))

    @property
    def impossible_cells(self) -> tuple[str, ...]:
        return tuple(sorted(c for c, ev in self.cells.items() if ev.status is CellStatus.IMPOSSIBLE))

    @property
    def unexamined_cells(self) -> tuple[str, ...]:
        return tuple(sorted(c for c, ev in self.cells.items() if ev.status is CellStatus.UNEXAMINED))

    @property
    def undetermined_cells(self) -> tuple[str, ...]:
        return tuple(sorted(c for c, ev in self.cells.items() if ev.status is CellStatus.UNDETERMINED))

    @property
    def open_cells(self) -> tuple[str, ...]:
        """Cells neither confirmed feasible nor ruled impossible (`UNEXAMINED` union `UNDETERMINED`)."""
        return tuple(
            sorted(
                c
                for c, ev in self.cells.items()
                if ev.status in (CellStatus.UNEXAMINED, CellStatus.UNDETERMINED)
            )
        )

    @property
    def conservative_world_cells(self) -> tuple[str, ...]:
        """All cells not ruled out (`FEASIBLE` union `UNDETERMINED` union `UNEXAMINED`)."""
        return tuple(sorted(c for c, ev in self.cells.items() if ev.status is not CellStatus.IMPOSSIBLE))

    @property
    def has_unexamined(self) -> bool:
        return any(ev.status in (CellStatus.UNEXAMINED, CellStatus.UNDETERMINED) for ev in self.cells.values())

    @property
    def established_relation(self) -> str | None:
        """Return the established logical relation ONLY when zero cells remain open (`UNEXAMINED`/`UNDETERMINED`)."""
        if self.has_unexamined:
            return None
        return self.derived_relation(self.conservative_world_cells)

    def derived_relation(self, cells: Sequence[str] | None = None) -> str:
        target = tuple(cells) if cells is not None else self.conservative_world_cells
        if len(self.contract_ids) == 2:
            return classify_two_contract_relation(target)
        return "contradiction" if not target else f"k{len(self.contract_ids)}_world_table({len(target)})"


def _build_joint_cell_programs_and_constraint(
    cell_spec: JointCellSpec,
    allowed_cells: Sequence[str],
) -> tuple[list[ContractProgram], AtomPred]:
    """Compile a `JointCellSpec` and admissible cell list into native `ContractProgram`s + one `AtomPred`."""
    k = len(cell_spec.contract_ids)
    admissible = tuple(sorted({_validate_cell_label(c, k) for c in allowed_cells}))
    if not admissible:
        raise FactualContradiction(f"{cell_spec.pair_id}: no admissible joint cells remain")

    all_fvs = tuple(FactVar.boolean(cid) for cid in cell_spec.contract_ids)
    programs: list[ContractProgram] = []
    for cid, venue in zip(cell_spec.contract_ids, cell_spec.venues):
        sec = RuleSection(
            section_id="root",
            domain=cell_spec.domain,
            title=cid,
            body=ClauseExpr.binary_rule(AtomPred.is_true(cid)),
            provenance=f"{venue.value}:{cid}",
        )
        programs.append(
            ContractProgram(
                contract_id=cid,
                domain=cell_spec.domain,
                root_section_id="root",
                sections=(sec,),
                fact_vars=all_fvs,
                venue_map=VenueDisputeMap(B3.F),
                settlement=Settlement.binary(0, 1),
            )
        )

    cell_conjunctions = [
        AtomPred.all_of(
            *(
                AtomPred.is_true(cid) if ch == "T" else AtomPred.is_false(cid)
                for cid, ch in zip(cell_spec.contract_ids, cell)
            )
        )
        for cell in admissible
    ]
    joint_constraint = (
        cell_conjunctions[0] if len(cell_conjunctions) == 1 else AtomPred.any_of(*cell_conjunctions)
    )
    return programs, joint_constraint


def _decode_cell_from_world_map(
    contract_ids: Sequence[str],
    decoded_world: Mapping[str, str] | None,
) -> str | None:
    """Decode a canonical `'T'/'F'` cell string in explicit `contract_ids` order (invariant to alphabetical sorting!)."""
    if not decoded_world:
        return None
    if all(cid in decoded_world and decoded_world[cid] in ("true", "false") for cid in contract_ids):
        return "".join("T" if decoded_world[cid] == "true" else "F" for cid in contract_ids)
    return None


def compile_joint_cell_market(
    cell_spec: JointCellSpec,
    books: Sequence[OrderBookLadder],
    *,
    allowed_cells: Sequence[str] | None = None,
    evaluate_partial_fills: bool = True,
) -> tuple[ClashMarket, CertifiedBasketReport]:
    """Compile any `JointCellSpec` (all 7 logical relations or arbitrary `k`-contract world table)
    directly into a native `ClashMarket` via `RulebookCompiler`, run `solve_clash`, and certify partial fills!
    """
    if len(books) != len(cell_spec.contract_ids):
        raise ValueError("books length must match cell_spec.contract_ids length")
    exec_books = _apply_venue_executability(cell_spec.venues, books)
    admissible = tuple(allowed_cells) if allowed_cells is not None else cell_spec.conservative_world_cells
    programs, joint_constraint = _build_joint_cell_programs_and_constraint(cell_spec, admissible)
    market, receipt = RulebookCompiler.compile_market(
        programs,
        exec_books,
        fact_constraints=(joint_constraint,),
    )
    report = _certify_compiled_market(
        market,
        receipt,
        fixing_keys=(),
        contract_ids=cell_spec.contract_ids,
        venues=cell_spec.venues,
        evaluate_partial_fills=evaluate_partial_fills,
    )
    return market, report


@dataclass(frozen=True, slots=True)
class SemanticVoIBracket:
    """Explicit exact `[L, U]` Value-of-Information bracket replacing binary 0-1 semantic collapse.

    - `certified_lower_bound_usd` (`L`): Exact riskless surplus achievable WITHOUT reading any unexamined
      prose or unexamined joint cells (under `Omega_cons`).
    - `optimistic_upper_bound_usd` (`U`): Exact riskless surplus achievable IF the candidate semantic
      hypothesis holds (under `Omega_opt`).
    - `voi_usd` (`U - L`): Exact executable dollar value of resolving the unexamined semantic uncertainty.
      `should_inquire` is True ONLY when `has_unexamined and voi_usd > materiality_threshold` (zero wasted
      reads on efficient books where `U == 0` or safe orientations where `L == U`).
    """

    contract_ids: tuple[str, ...]
    has_unexamined: bool
    conservative_relation: str
    optimistic_relation: str
    certified_lower_bound_usd: Fraction
    optimistic_upper_bound_usd: Fraction
    voi_usd: Fraction
    phantom_loss_if_unverified_usd: Fraction
    distinguishing_world: dict[str, str] | None
    distinguishing_cell: str | None
    conservative_report: CertifiedBasketReport
    optimistic_report: CertifiedBasketReport
    disagreement: DisagreementReport
    inquiry_tickets: tuple[SourceInquiryTicket, ...]
    should_inquire: bool


def evaluate_joint_cell_voi_bracket(
    cell_spec: JointCellSpec,
    books: Sequence[OrderBookLadder],
    *,
    optimistic_cells: Sequence[str] | None = None,
    materiality_threshold: Number = Fraction(1, 1000),
    evaluate_partial_fills: bool = True,
) -> SemanticVoIBracket:
    """Compute the exact `[L, U]` Value-of-Information bracket for a `JointCellSpec` with unexamined cells.

    - `Omega_cons` = `FEASIBLE` union `UNEXAMINED` (every cell not yet ruled out).
    - `Omega_opt` = `optimistic_cells` if explicitly provided; else `FEASIBLE` when non-empty (every
      unexamined cell turns out impossible); else for 2-contract completely unexamined pairs, the exact
      tightest non-degenerate relation upper bound `max(V*({TT, FF}), V*({TF, FT}))`.
    - Cross-evaluates `Omega_opt` vs `Omega_cons` via `analyze_interpretation_disagreement`, emitting
      targeted `SourceInquiryTicket`s ONLY when `voi_usd = U - L > materiality_threshold`.
    """
    if len(books) != len(cell_spec.contract_ids):
        raise ValueError("books length must match cell_spec.contract_ids length")
    exec_books = _apply_venue_executability(cell_spec.venues, books)
    thresh = as_fraction(materiality_threshold)
    k = len(cell_spec.contract_ids)
    cons_cells = cell_spec.conservative_world_cells
    if not cons_cells:
        raise FactualContradiction(f"{cell_spec.pair_id}: conservative world space is empty")
    cons_set = set(cons_cells)
    witnessed_set = set(cell_spec.feasible_cells)

    if optimistic_cells is not None:
        opt_norm = tuple(sorted({_validate_cell_label(c, k) for c in optimistic_cells}))
        if not opt_norm:
            raise ValueError("optimistic_cells must be non-empty")
        if not set(opt_norm) <= cons_set:
            raise ValueError("optimistic_cells must be a subset of conservative_world_cells")
        if not witnessed_set <= set(opt_norm):
            raise ValueError(
                f"optimistic_cells {opt_norm} cannot discard already-witnessed FEASIBLE cells {sorted(witnessed_set - set(opt_norm))}"
            )
        candidate_opts: list[tuple[str, ...]] = [opt_norm]
    elif not cell_spec.has_unexamined:
        candidate_opts = [cons_cells]
    elif cell_spec.feasible_cells:
        candidate_opts = [cell_spec.feasible_cells]
    elif k == 2:
        # Exact dominance theorem for 2 non-degenerate binary contracts:
        # every non-degenerate subset of {TT, TF, FT, FF} contains either {TT, FF} or {TF, FT}.
        candidate_opts = []
        for base in (("TT", "FF"), ("TF", "FT")):
            sub = tuple(c for c in base if c in cons_set)
            if sub:
                candidate_opts.append(sub)
        if not candidate_opts:
            candidate_opts = [cons_cells]
    else:
        raise ValueError(
            f"{cell_spec.pair_id}: k={k} joint table has no FEASIBLE cells yet; pass explicit optimistic_cells"
        )

    programs, cons_constraint = _build_joint_cell_programs_and_constraint(cell_spec, cons_cells)

    best_opt_cells = candidate_opts[0]
    best_disagreement: DisagreementReport | None = None
    best_opt_constraint: AtomPred | None = None
    for cand in candidate_opts:
        _, opt_constraint = _build_joint_cell_programs_and_constraint(cell_spec, cand)
        rep = analyze_interpretation_disagreement(
            programs,
            programs,
            exec_books,
            constraints_1=(opt_constraint,),
            constraints_2=(cons_constraint,),
            materiality_threshold=thresh,
        )
        if best_disagreement is None or (rep.arb_value_1, rep.economic_impact) > (
            best_disagreement.arb_value_1,
            best_disagreement.economic_impact,
        ):
            best_opt_cells = cand
            best_disagreement = rep
            best_opt_constraint = opt_constraint

    assert best_disagreement is not None and best_opt_constraint is not None
    _, cons_report = compile_joint_cell_market(
        cell_spec,
        books,
        allowed_cells=cons_cells,
        evaluate_partial_fills=evaluate_partial_fills,
    )
    _, opt_report = compile_joint_cell_market(
        cell_spec,
        books,
        allowed_cells=best_opt_cells,
        evaluate_partial_fills=evaluate_partial_fills,
    )

    lower_l = best_disagreement.arb_value_2
    upper_u = best_disagreement.arb_value_1
    voi = max(Fraction(0), upper_u - lower_l)
    has_unex = cell_spec.has_unexamined or (set(best_opt_cells) != cons_set)
    should_inq = has_unex and (voi > thresh)
    witness = best_disagreement.distinguishing_worlds[0] if best_disagreement.distinguishing_worlds else None
    witness_cell = _decode_cell_from_world_map(cell_spec.contract_ids, witness)

    return SemanticVoIBracket(
        contract_ids=cell_spec.contract_ids,
        has_unexamined=has_unex,
        conservative_relation=cell_spec.derived_relation(cons_cells),
        optimistic_relation=cell_spec.derived_relation(best_opt_cells),
        certified_lower_bound_usd=lower_l,
        optimistic_upper_bound_usd=upper_u,
        voi_usd=voi,
        phantom_loss_if_unverified_usd=best_disagreement.phantom_loss_1_under_2,
        distinguishing_world=witness,
        distinguishing_cell=witness_cell,
        conservative_report=cons_report,
        optimistic_report=opt_report,
        disagreement=best_disagreement,
        inquiry_tickets=best_disagreement.tickets if should_inq else (),
        should_inquire=should_inq,
    )


def evaluate_settlement_voi_bracket(
    specs: Sequence[SettlementSpec],
    books: Sequence[OrderBookLadder],
    *,
    fact_constraints: Sequence[AtomPred] = (),
    materiality_threshold: Number = Fraction(1, 1000),
    evaluate_partial_fills: bool = True,
) -> SemanticVoIBracket:
    """Compute the exact `[L, U]` Value-of-Information bracket for `SettlementSpec`s with `ObservationRule.UNKNOWN`.

    Eliminates silent `$0.00` collapse of unexamined contracts:
      - `Omega_cons` keeps every `ObservationRule.UNKNOWN` contract on its own isolated `FactVar` (zero
        phantom arbitrage without reading!).
      - `Omega_opt` links unexamined `UNKNOWN` contracts to candidate same-source/same-timestamp/same-decimals
        fixing variables via exact pairwise `AtomPred.var_eq` constraints on their shared settlement lattice.
      - Emits prioritized `SourceInquiryTicket`s ONLY when `voi_usd = U - L > materiality_threshold`.
    """
    if not specs or len(specs) != len(books):
        raise ValueError("specs and books must be non-empty and have equal length")
    thresh = as_fraction(materiality_threshold)
    base_constraints = tuple(fact_constraints)

    programs, unique_fks, contract_to_var = _build_settlement_programs(specs, share_candidate_lattice=True)

    # Group specs by structured candidate fixing identity (source, end_ms, decimals) — ZERO prose/slug heuristics!
    by_cand: dict[tuple[str, int, int], list[SettlementSpec]] = {}
    for sp in specs:
        ckey = (sp.fixing_key.fixing_source, sp.fixing_key.fixing_end_ms, sp.fixing_key.price_decimals)
        by_cand.setdefault(ckey, []).append(sp)

    has_unexamined = any(sp.fixing_key.observation_rule is ObservationRule.UNKNOWN for sp in specs)

    # Per candidate group containing at least one UNKNOWN spec and >= 2 distinct variables, enumerate exact
    # candidate equality bindings (anchor = each distinct known FactVar in the group, or the first UNKNOWN var).
    group_options: list[list[tuple[AtomPred, ...]]] = []
    for ckey in sorted(by_cand.keys()):
        grp = by_cand[ckey]
        unk_vars = sorted({contract_to_var[sp.contract_id] for sp in grp if sp.fixing_key.observation_rule is ObservationRule.UNKNOWN})
        known_vars = sorted({contract_to_var[sp.contract_id] for sp in grp if sp.fixing_key.observation_rule is not ObservationRule.UNKNOWN})
        if not unk_vars or (len(unk_vars) + len(known_vars)) < 2:
            continue
        opts: list[tuple[AtomPred, ...]] = []
        for kv in known_vars:
            opts.append(tuple(AtomPred.var_eq(kv, uv) for uv in unk_vars))
        if len(unk_vars) >= 2:
            anchor = unk_vars[0]
            opts.append(tuple(AtomPred.var_eq(anchor, uv) for uv in unk_vars[1:]))
        if opts:
            group_options.append(opts)

    if not group_options:
        candidate_opt_constraints: list[tuple[AtomPred, ...]] = [base_constraints]
    else:
        total_combos = 1
        for opts in group_options:
            total_combos *= len(opts)
        if total_combos <= 32:
            candidate_opt_constraints = [
                base_constraints + tuple(c for grp_c in combo for c in grp_c)
                for combo in itertools.product(*group_options)
            ]
        else:
            # Large multi-group fallback: choose each group's first anchor linkage cleanly.
            candidate_opt_constraints = [
                base_constraints + tuple(c for opts in group_options for c in opts[0])
            ]

    best_opt_constraints = candidate_opt_constraints[0]
    best_disagreement: DisagreementReport | None = None
    for opt_c in candidate_opt_constraints:
        rep = analyze_interpretation_disagreement(
            programs,
            programs,
            books,
            constraints_1=opt_c,
            constraints_2=base_constraints,
            materiality_threshold=thresh,
        )
        if best_disagreement is None or (rep.arb_value_1, rep.economic_impact) > (
            best_disagreement.arb_value_1,
            best_disagreement.economic_impact,
        ):
            best_opt_constraints = opt_c
            best_disagreement = rep

    assert best_disagreement is not None
    cids = tuple(sp.contract_id for sp in specs)
    vens = tuple(sp.venue for sp in specs)

    cons_market, cons_receipt = RulebookCompiler.compile_market(programs, books, fact_constraints=base_constraints)
    cons_report = _certify_compiled_market(
        cons_market,
        cons_receipt,
        fixing_keys=unique_fks,
        contract_ids=cids,
        venues=vens,
        evaluate_partial_fills=evaluate_partial_fills,
    )
    opt_market, opt_receipt = RulebookCompiler.compile_market(programs, books, fact_constraints=best_opt_constraints)
    opt_report = _certify_compiled_market(
        opt_market,
        opt_receipt,
        fixing_keys=unique_fks,
        contract_ids=cids,
        venues=vens,
        evaluate_partial_fills=evaluate_partial_fills,
    )

    lower_l = best_disagreement.arb_value_2
    upper_u = best_disagreement.arb_value_1
    voi = max(Fraction(0), upper_u - lower_l)
    should_inq = has_unexamined and (voi > thresh)
    witness = best_disagreement.distinguishing_worlds[0] if best_disagreement.distinguishing_worlds else None

    return SemanticVoIBracket(
        contract_ids=cids,
        has_unexamined=has_unexamined,
        conservative_relation="isolated_unexamined" if has_unexamined else "verified_fixing_schema",
        optimistic_relation="candidate_shared_fixing" if best_opt_constraints != base_constraints else "verified_fixing_schema",
        certified_lower_bound_usd=lower_l,
        optimistic_upper_bound_usd=upper_u,
        voi_usd=voi,
        phantom_loss_if_unverified_usd=best_disagreement.phantom_loss_1_under_2,
        distinguishing_world=witness,
        distinguishing_cell=None,
        conservative_report=cons_report,
        optimistic_report=opt_report,
        disagreement=best_disagreement,
        inquiry_tickets=best_disagreement.tickets if should_inq else (),
        should_inquire=should_inq,
    )


# --------------------------------------------------------------------------- #
# Graded Non-Binary Credal Portfolio Valuation (`evaluate_graded_semantic_portfolio`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class WorldPayoffDetail:
    """Exact portfolio payoff, net P&L, and credal probability interval in one admissible world."""

    world: World
    decoded_world: dict[str, str]
    cell_label: str | None
    payoff_lo_usd: Fraction
    payoff_hi_usd: Fraction
    net_pnl_lo_usd: Fraction
    net_pnl_hi_usd: Fraction
    prob_lo: Fraction
    prob_hi: Fraction


@dataclass(frozen=True, slots=True)
class GradedSemanticValuation:
    """Exact rational credal valuation of a portfolio over any compiled non-binary world space.

    Unifies 0-1 riskless arbitrage (vacuous `[0, 1]` beliefs over every world) with graded semantic edges
    where an edge-case world (e.g. BoJ `TF` meeting postponement) is feasible with bounded probability:
    reports exact `[ev_lo_usd, ev_hi_usd]`, names every exact loss-bearing world, worst-case tail loss,
    upper probability bound on losing worlds, and worst/best extremal credal measures.
    """

    contract_ids: tuple[str, ...]
    portfolio: tuple[Fraction, ...]
    execution_cost_usd: Fraction
    ev_lo_usd: Fraction
    ev_hi_usd: Fraction
    worst_world_net_pnl_usd: Fraction
    best_world_net_pnl_usd: Fraction
    worst_case_tail_loss_usd: Fraction
    max_loss_probability_upper: Fraction
    loss_bearing_worlds: tuple[WorldPayoffDetail, ...]
    all_worlds: tuple[WorldPayoffDetail, ...]
    worst_credal_measure: tuple[tuple[str, Fraction], ...]
    best_credal_measure: tuple[tuple[str, Fraction], ...]
    is_certified_riskless_arb: bool
    is_credally_positive_ev: bool
    ev_lo_to_tail_loss_ratio: Fraction | None


def _enumerate_admissible_worlds(
    graph: SemanticFactorGraph,
    *,
    max_worlds: int = 16_384,
) -> tuple[World, ...]:
    """Enumerate all globally consistent worlds of `graph` by backtracking over cliques."""
    n_vars = len(graph.alphabet_sizes)
    order = sorted(range(graph.num_cliques), key=lambda c: (len(graph.tables[c]), -len(graph.cliques[c])))
    assign: list[int | None] = [None] * n_vars
    found: list[World] = []

    def backtrack(pos: int) -> None:
        if len(found) > max_worlds:
            raise ValueError(f"admissible world space exceeds max_worlds={max_worlds}")
        if pos == len(order):
            if any(v is None for v in assign):
                raise RuntimeError("factor graph cliques do not cover all variables")
            found.append(tuple(int(v) for v in assign if v is not None))
            return
        cid = order[pos]
        scope = graph.cliques[cid]
        for row in graph.tables[cid]:
            ok = True
            newly_set: list[int] = []
            for var_idx, sym in zip(scope, row):
                cur = assign[var_idx]
                if cur is None:
                    assign[var_idx] = sym
                    newly_set.append(var_idx)
                elif cur != sym:
                    ok = False
                    break
            if ok:
                backtrack(pos + 1)
            for var_idx in newly_set:
                assign[var_idx] = None

    backtrack(0)
    if not found:
        raise FactualContradiction("factor graph admits no globally consistent worlds")
    return tuple(sorted(set(found)))


def _solve_credal_expectation(
    keys: Sequence[str],
    values: Sequence[Fraction],
    lo_bounds: Sequence[Fraction],
    hi_bounds: Sequence[Fraction],
    *,
    minimize: bool,
) -> tuple[Fraction, tuple[tuple[str, Fraction], ...]]:
    """Exact closed-form linear optimization over `{p in Delta : lo_i <= p_i <= hi_i}` in exact `Fraction`s."""
    probs = list(lo_bounds)
    remaining = Fraction(1) - sum(probs, Fraction(0))
    order = sorted(
        range(len(values)),
        key=lambda i: (values[i], keys[i]) if minimize else (-values[i], keys[i]),
    )
    for idx in order:
        if remaining == 0:
            break
        room = hi_bounds[idx] - probs[idx]
        if room > 0:
            add = min(remaining, room)
            probs[idx] += add
            remaining -= add
    if remaining != 0:
        raise ValueError("infeasible credal probability bounds: cannot allocate unit probability mass")
    ev = sum((p * v for p, v in zip(probs, values)), Fraction(0))
    measure = tuple((k, p) for k, p in zip(keys, probs) if p > 0)
    return ev, measure


def evaluate_graded_semantic_portfolio(
    market: ClashMarket,
    receipt: CompilationReceipt,
    portfolio: Sequence[Number],
    *,
    world_prob_bounds: Mapping[str | World, Number | tuple[Number, Number]] | None = None,
    max_worlds: int = 16_384,
) -> GradedSemanticValuation:
    """Evaluate any executable portfolio over a compiled `ClashMarket` under exact credal beliefs `[p_lo, p_hi]`.

    - `world_prob_bounds`: Optional mapping from world identifier (`cell_label` like `'TF'` in
      `receipt.contract_ids` order, exact `World` tuple, or `'var=val,...'` key) to either a point
      probability `p` or an interval `(p_lo, p_hi)`. Any admissible world omitted from `world_prob_bounds`
      defaults to the vacuous interval `(0, 1)`.
    - Passing `world_prob_bounds=None` yields exact worst-case riskless arbitrage certification (`ev_lo > 0`
      iff the portfolio is a certified riskless arbitrage across every admissible world!).
    """
    w = tuple(as_fraction(v) for v in portfolio)
    if len(w) != len(market.instruments):
        raise ValueError("portfolio length must match number of market instruments")
    cost = market.execution_cost(w)
    if not isinstance(cost, Fraction):
        raise ValueError("portfolio exceeds available order book depth")

    worlds = _enumerate_admissible_worlds(market.graph, max_worlds=max_worlds)
    bounds_in = dict(world_prob_bounds or {})
    matched_keys: set[str | World] = set()
    details: list[WorldPayoffDetail] = []
    display_keys: list[str] = []

    for world in worlds:
        decoded = receipt.decode_world(world)
        cell_lbl = _decode_cell_from_world_map(receipt.contract_ids, decoded)
        canonical_str = cell_lbl if cell_lbl is not None else ",".join(f"{k}={decoded[k]}" for k in receipt.var_names)

        raw_bound: Number | tuple[Number, Number] | None = None
        for cand_key in (world, cell_lbl, canonical_str):
            if cand_key is not None and cand_key in bounds_in:
                raw_bound = bounds_in[cand_key]
                matched_keys.add(cand_key)
                break

        if raw_bound is None:
            p_lo, p_hi = Fraction(0), Fraction(1)
        elif isinstance(raw_bound, (tuple, list)):
            if len(raw_bound) != 2:
                raise ValueError(f"credal probability bound for {canonical_str!r} must be a (p_lo, p_hi) pair")
            p_lo, p_hi = as_fraction(raw_bound[0]), as_fraction(raw_bound[1])
        else:
            p_lo = p_hi = as_fraction(raw_bound)

        if p_lo < 0 or p_hi > 1 or p_lo > p_hi:
            raise ValueError(f"invalid probability interval [{p_lo}, {p_hi}] for world {canonical_str!r}")

        box = market.payoff_box(world)
        pay_lo = Fraction(0)
        pay_hi = Fraction(0)
        for pos, interval in zip(w, box):
            if pos > 0:
                pay_lo += pos * interval.lo
                pay_hi += pos * interval.hi
            elif pos < 0:
                pay_lo += pos * interval.hi
                pay_hi += pos * interval.lo

        details.append(
            WorldPayoffDetail(
                world=world,
                decoded_world=decoded,
                cell_label=cell_lbl,
                payoff_lo_usd=pay_lo,
                payoff_hi_usd=pay_hi,
                net_pnl_lo_usd=pay_lo - cost,
                net_pnl_hi_usd=pay_hi - cost,
                prob_lo=p_lo,
                prob_hi=p_hi,
            )
        )
        display_keys.append(canonical_str)

    # Validate that no caller-supplied bound key went silently unmatched (except explicit (0, 0) on an impossible cell).
    k_c = len(receipt.contract_ids)
    for k_in, raw_b in bounds_in.items():
        if k_in in matched_keys:
            continue
        if isinstance(raw_b, (tuple, list)):
            if len(raw_b) != 2:
                raise ValueError(f"credal probability bound for {k_in!r} must be a (p_lo, p_hi) pair")
            lo_b, hi_b = as_fraction(raw_b[0]), as_fraction(raw_b[1])
        else:
            lo_b = hi_b = as_fraction(raw_b)
        is_zero_impossible_cell = (
            isinstance(k_in, str)
            and len(k_in) == k_c
            and all(ch in ("T", "F") for ch in k_in)
            and lo_b == 0
            and hi_b == 0
        )
        if not is_zero_impossible_cell:
            raise ValueError(f"world_prob_bounds key {k_in!r} does not match any admissible world ({display_keys})")

    lo_vec = [d.prob_lo for d in details]
    hi_vec = [d.prob_hi for d in details]
    sum_lo = sum(lo_vec, Fraction(0))
    sum_hi = sum(hi_vec, Fraction(0))
    if sum_lo > 1 or sum_hi < 1:
        raise ValueError(
            f"inconsistent credal bounds across admissible worlds: sum(p_lo)={sum_lo}, sum(p_hi)={sum_hi}"
        )

    ev_lo, worst_meas = _solve_credal_expectation(
        display_keys,
        [d.net_pnl_lo_usd for d in details],
        lo_vec,
        hi_vec,
        minimize=True,
    )
    ev_hi, best_meas = _solve_credal_expectation(
        display_keys,
        [d.net_pnl_hi_usd for d in details],
        lo_vec,
        hi_vec,
        minimize=False,
    )

    worst_net = min(d.net_pnl_lo_usd for d in details)
    best_net = max(d.net_pnl_hi_usd for d in details)
    tail_loss = max(Fraction(0), -worst_net)
    loss_worlds = tuple(sorted((d for d in details if d.net_pnl_lo_usd < 0), key=lambda d: d.net_pnl_lo_usd))

    sum_loss_hi = sum((d.prob_hi for d in loss_worlds), Fraction(0))
    sum_nonloss_lo = sum((d.prob_lo for d in details if d.net_pnl_lo_usd >= 0), Fraction(0))
    max_loss_prob = min(sum_loss_hi, Fraction(1) - sum_nonloss_lo) if loss_worlds else Fraction(0)

    is_riskless = worst_net > 0
    ratio = None if tail_loss == 0 else (ev_lo / tail_loss)

    return GradedSemanticValuation(
        contract_ids=receipt.contract_ids,
        portfolio=w,
        execution_cost_usd=cost,
        ev_lo_usd=ev_lo,
        ev_hi_usd=ev_hi,
        worst_world_net_pnl_usd=worst_net,
        best_world_net_pnl_usd=best_net,
        worst_case_tail_loss_usd=tail_loss,
        max_loss_probability_upper=max_loss_prob,
        loss_bearing_worlds=loss_worlds,
        all_worlds=tuple(details),
        worst_credal_measure=worst_meas,
        best_credal_measure=best_meas,
        is_certified_riskless_arb=is_riskless,
        is_credally_positive_ev=ev_lo > 0,
        ev_lo_to_tail_loss_ratio=ratio,
    )


# --------------------------------------------------------------------------- #
# Counterfactual Venue Collateral Shadow Price (`Exact Rational LP`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class VenueCollateralShadowPrice:
    """Exact counterfactual value of an incremental dollar on `target_venue` across live certified baskets."""

    target_venue: VenueKind
    base_budget_usd: Fraction
    delta_usd: Fraction
    base_certified_profit_usd: Fraction
    expanded_certified_profit_usd: Fraction
    shadow_price_per_dollar: Fraction  # exact (V*(B + delta) - V*(B)) / delta


def compute_venue_collateral_shadow_price(
    *,
    baskets: Sequence[tuple[Mapping[VenueKind, Fraction], Fraction, Fraction]],
    venue_budgets: Mapping[VenueKind, Number],
    target_venue: VenueKind,
    delta_usd: Number = Fraction(1),
) -> VenueCollateralShadowPrice:
    """Solve exact rational LP `max sum_k profit_k * alpha_k` subject to `0 <= alpha_k <= max_scale_k`
    and `sum_k collateral_{k,v} * alpha_k <= budget_v` for every venue `v`, both at `B` and `B + delta * e_target`.

    Each basket tuple is `(unit_collateral_by_venue, unit_certified_profit_usd, max_depth_units)`.
    This gives `treasury_rail.py` its exact economic trigger: a transfer is justified IFF
    `shadow_price_per_dollar * transfer_usd > transfer_cost + risk_premium`!
    """
    delta = as_fraction(delta_usd)
    if delta <= 0:
        raise ValueError("delta_usd must be positive")
    budgets = {v: max(Fraction(0), as_fraction(b)) for v, b in venue_budgets.items()}
    budgets.setdefault(target_venue, Fraction(0))

    def _solve_max_profit(caps: Mapping[VenueKind, Fraction]) -> Fraction:
        valid = [(col, prof, cap) for col, prof, cap in baskets if prof > 0 and cap > 0]
        if not valid:
            return Fraction(0)
        venues_ord = sorted(caps.keys(), key=lambda v: v.value)
        n_b = len(valid)
        n_v = len(venues_ord)
        # Rows: n_v venue budget rows (<=) + n_b basket capacity rows (<=)
        num_rows = n_v + n_b
        columns: list[list[tuple[int, Fraction]]] = []
        costs: list[Fraction] = []
        # Decision variables alpha_k >= 0 (minimize -profit_k * alpha_k)
        for k, (col_map, prof, _max_q) in enumerate(valid):
            col: list[tuple[int, Fraction]] = []
            for vi, vk in enumerate(venues_ord):
                req_c = as_fraction(col_map.get(vk, Fraction(0)))
                if req_c > 0:
                    col.append((vi, req_c))
            col.append((n_v + k, Fraction(1)))
            columns.append(col)
            costs.append(-as_fraction(prof))
        # Slack variables s_r >= 0 for each <= row
        for r in range(num_rows):
            columns.append([(r, Fraction(1))])
            costs.append(Fraction(0))
        rhs = [caps[vk] for vk in venues_ord] + [as_fraction(max_q) for _, _, max_q in valid]
        lp = StandardFormLP.build(num_rows=num_rows, columns=columns, rhs=rhs, cost=costs)
        sol = solve_exact_lp(lp)
        if sol.status is not LPStatus.OPTIMAL or sol.objective is None:
            return Fraction(0)
        return -sol.objective

    base_v = _solve_max_profit(budgets)
    expanded = dict(budgets)
    expanded[target_venue] = budgets[target_venue] + delta
    exp_v = _solve_max_profit(expanded)
    shadow = (exp_v - base_v) / delta
    return VenueCollateralShadowPrice(
        target_venue=target_venue,
        base_budget_usd=budgets[target_venue],
        delta_usd=delta,
        base_certified_profit_usd=base_v,
        expanded_certified_profit_usd=exp_v,
        shadow_price_per_dollar=shadow,
    )


# --------------------------------------------------------------------------- #
# Deterministic Exact TWAP Remaining-Average Flip Bounds (Zero Gaussian Proxy!)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class TWAPFlipCertificate:
    """Exact deterministic remaining-average threshold `R*` required to flip a 60-sample TWAP contract,
    with explicit adversarial interval bounds `[flip_if_missing_high, flip_if_missing_low]` over any missing ticks.
    """

    strike: Fraction
    total_samples: int
    elapsed_samples: int
    observed_samples: int
    missing_samples: int
    remaining_samples: int
    observed_mean: Fraction
    missing_price_lo: Fraction | None
    missing_price_hi: Fraction | None
    # Exact required remaining-sample average to reach `strike` under best-case & worst-case missing ticks:
    required_remaining_avg_optimistic_yes: Fraction | None  # assuming missing ticks were at missing_price_hi
    required_remaining_avg_pessimistic_yes: Fraction | None  # assuming missing ticks were at missing_price_lo
    live_spot: Fraction
    # Signed distance in bps from live spot to the conservative flip threshold (+ => YES favored, - => NO favored, 0 => ambiguous)
    conservative_flip_margin_bps: Fraction
    missing_ambiguity_band_bps: Fraction
    is_missing_band_ambiguous: bool  # True if live spot lies INSIDE the missing-sample flip ambiguity interval!
    deterministic_outcome: str | None  # "YES" | "NO" | None (guaranteed even across missing bounds when remaining == 0)
    breakeven_missing_avg: Fraction | None = None
    missing_bounds_supplied: bool = True


def compute_twap_flip_bounds(
    *,
    strike: Number,
    live_spot: Number,
    observed_by_sec: Mapping[int, Number],
    elapsed_samples: int,
    total_samples: int = 60,
    missing_price_lo: Number | None = None,
    missing_price_hi: Number | None = None,
    tie_goes_to_yes: bool = True,
) -> TWAPFlipCertificate:
    """Compute exact deterministic TWAP flip thresholds in `Fraction` arithmetic.

    NEVER invents arbitrary price bands for missing official samples: if `missing_samples > 0`
    and `(missing_price_lo, missing_price_hi)` are not explicitly supplied, reports exact
    `breakeven_missing_avg` and marks the certificate ambiguous unless nonnegativity alone
    (`obs_sum >= target_sum`) already guarantees YES.
    """
    k_strike = as_fraction(strike)
    spot = as_fraction(live_spot)
    n_tot = int(total_samples)
    elap = max(0, min(n_tot, int(elapsed_samples)))
    obs_vals = [as_fraction(v) for _, v in sorted(observed_by_sec.items())]
    k_obs = min(elap, len(obs_vals))
    obs_used = obs_vals[-k_obs:] if k_obs > 0 else []
    missing = max(0, elap - k_obs)
    rem = max(0, n_tot - elap)

    obs_sum = sum(obs_used, Fraction(0))
    obs_mean = (obs_sum / k_obs) if k_obs > 0 else spot
    target_sum = n_tot * k_strike

    bounds_supplied = True
    breakeven_missing: Fraction | None = None
    if missing > 0:
        if rem == 0:
            breakeven_missing = (target_sum - obs_sum) / missing
        if missing_price_lo is not None and missing_price_hi is not None:
            m_lo = as_fraction(missing_price_lo)
            m_hi = as_fraction(missing_price_hi)
            if m_lo > m_hi:
                m_lo, m_hi = m_hi, m_lo
        else:
            bounds_supplied = False
            m_lo = None
            m_hi = None
    else:
        m_lo = None
        m_hi = None

    if missing > 0 and not bounds_supplied:
        det_unbounded: str | None = None
        if rem == 0:
            if (tie_goes_to_yes and obs_sum >= target_sum) or (not tie_goes_to_yes and obs_sum > target_sum):
                det_unbounded = "YES"
        return TWAPFlipCertificate(
            strike=k_strike,
            total_samples=n_tot,
            elapsed_samples=elap,
            observed_samples=k_obs,
            missing_samples=missing,
            remaining_samples=rem,
            observed_mean=obs_mean,
            missing_price_lo=None,
            missing_price_hi=None,
            required_remaining_avg_optimistic_yes=None,
            required_remaining_avg_pessimistic_yes=None,
            live_spot=spot,
            conservative_flip_margin_bps=Fraction(0),
            missing_ambiguity_band_bps=Fraction(0),
            is_missing_band_ambiguous=(det_unbounded is None),
            deterministic_outcome=det_unbounded,
            breakeven_missing_avg=breakeven_missing,
            missing_bounds_supplied=False,
        )

    sum_lo = obs_sum + (missing * m_lo if m_lo is not None else Fraction(0))
    sum_hi = obs_sum + (missing * m_hi if m_hi is not None else Fraction(0))

    if rem == 0:
        det: str | None = None
        if tie_goes_to_yes:
            if sum_lo >= target_sum:
                det = "YES"
            elif sum_hi < target_sum:
                det = "NO"
        else:
            if sum_lo > target_sum:
                det = "YES"
            elif sum_hi <= target_sum:
                det = "NO"
        amb = det is None
        return TWAPFlipCertificate(
            strike=k_strike,
            total_samples=n_tot,
            elapsed_samples=elap,
            observed_samples=k_obs,
            missing_samples=missing,
            remaining_samples=0,
            observed_mean=obs_mean,
            missing_price_lo=m_lo,
            missing_price_hi=m_hi,
            required_remaining_avg_optimistic_yes=None,
            required_remaining_avg_pessimistic_yes=None,
            live_spot=spot,
            conservative_flip_margin_bps=Fraction(0),
            missing_ambiguity_band_bps=Fraction(0),
            is_missing_band_ambiguous=amb,
            deterministic_outcome=det,
            breakeven_missing_avg=breakeven_missing,
            missing_bounds_supplied=True,
        )

    # Required average over the remaining `rem` ticks to reach `target_sum`:
    #   - If missing ticks were HIGH (`sum_hi`), we need LESS from remaining ticks (`r_opt_yes`) to settle YES.
    #   - If missing ticks were LOW  (`sum_lo`), we need MORE from remaining ticks (`r_pess_yes`) to settle YES.
    r_opt_yes = (target_sum - sum_hi) / rem
    r_pess_yes = (target_sum - sum_lo) / rem
    lo_flip = min(r_opt_yes, r_pess_yes)
    hi_flip = max(r_opt_yes, r_pess_yes)

    denom = spot if spot > 0 else Fraction(1)
    band_bps = ((hi_flip - lo_flip) / denom) * 10_000
    is_amb = lo_flip <= spot <= hi_flip
    if is_amb:
        margin_bps = Fraction(0)
    elif spot > hi_flip:
        # Even under worst-case LOW missing ticks, spot is ABOVE the flip threshold -> YES favored!
        margin_bps = ((spot - hi_flip) / denom) * 10_000
    else:
        # Even under worst-case HIGH missing ticks, spot is BELOW the flip threshold -> NO favored!
        margin_bps = -((lo_flip - spot) / denom) * 10_000

    return TWAPFlipCertificate(
        strike=k_strike,
        total_samples=n_tot,
        elapsed_samples=elap,
        observed_samples=k_obs,
        missing_samples=missing,
        remaining_samples=rem,
        observed_mean=obs_mean,
        missing_price_lo=m_lo,
        missing_price_hi=m_hi,
        required_remaining_avg_optimistic_yes=r_opt_yes,
        required_remaining_avg_pessimistic_yes=r_pess_yes,
        live_spot=spot,
        conservative_flip_margin_bps=margin_bps,
        missing_ambiguity_band_bps=band_bps,
        is_missing_band_ambiguous=is_amb,
        deterministic_outcome=None,
    )
