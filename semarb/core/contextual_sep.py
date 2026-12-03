"""Treewidth-free contextual arbitrage separation (section 9).

For a price family ``nu`` on the clique states of a semantic factor graph, the
contextual negativity is

    N_b(nu) = inf { sum(mu^-) : P(mu^+ - mu^-) = nu, sum(mu^+ - mu^-) = 1 }
            = sup { -<u, nu> - u0 : 0 <= (P^T u)(w) + u0 <= 1 for every w }

The numeraire position ``u0`` pays and costs one. Its normalization row is
redundant when a quoted clique sums to one; it detects complete-set arbitrage
otherwise. Equal clique totals alone do not imply any nonnegative global
extension. On normalized families this is the negativity of Theorem 9.2.

``P`` and ``P^T`` are ``SemanticFactorGraph.marginalize`` and
``SemanticFactorGraph.settle``; ``R^Omega`` is never materialized, so ``P``
acts on finitely supported measures and ``P^T u`` is evaluated world by world.

``separate`` computes ``N_b(nu)`` by column generation (Thm. 9.3): a ``D+1``-row master
over a growing set of worlds, solved exactly, and a clique-additive pricing
oracle that either certifies the master's dual portfolio on every world or
returns a world that violates it.  The worlds are never enumerated.

The three outcomes of Lemma 9.1(2) are each returned with an exact witness:

* non-contextual: a probability measure on at most ``D`` worlds with marginals ``nu``;
* probabilistically contextual: a Bell-type portfolio ``u`` with payoff in
  ``[0, 1]`` on every world and price ``-N(nu) < 0``, plus the optimal signed
  extension;
* affinely contextual: a Farkas ray ``u`` with zero payoff on every world and
  price ``<u, nu> < 0``, so ``N(nu) = +inf`` and there is no finite optimum.

``pairwise_relaxation_negativity`` is the same quantity over the pairwise
local polytope of Cor. 3.4.  It never exceeds ``N(nu)`` and is zero on every
locally consistent family, which is what makes it blind on cycles.
"""

from __future__ import annotations

import enum
from functools import lru_cache
import math
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

from flint import fmpq, fmpq_mat

from .epistemic import FactualContradiction, Number, as_fraction
from .exact_lp import IncrementalRationalLP, LPStatus, StandardFormLP, solve
from .factor_graph import SemanticFactorGraph, World

__all__ = [
    "ContextualRegime",
    "SeparationTelemetry",
    "ContextualCertificate",
    "separate",
    "verify_certificate",
    "is_locally_consistent",
    "pairwise_relaxation_negativity",
]


class ContextualRegime(enum.Enum):
    NON_CONTEXTUAL = "non-contextual"
    PROBABILISTICALLY_CONTEXTUAL = "probabilistically contextual"
    AFFINELY_CONTEXTUAL = "affinely contextual"


@dataclass(frozen=True, slots=True)
class SeparationTelemetry:
    master_solves: int
    worlds_generated: int
    oracle_calls: int
    lp_seconds: float
    oracle_seconds: float
    total_seconds: float
    lp_routes: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class ContextualCertificate:
    """Exact outcome of contextual separation.

    ``negativity`` is ``N(nu)``: a ``Fraction``, or ``math.inf`` in the affine
    regime.  ``portfolio`` is ``u`` in clique-state numbering and ``price`` is
    ``<u, nu> + bond_position``. ``payoff_min`` and ``payoff_max`` include the
    bond payoff as well. ``extension_plus`` and ``extension_minus`` are
    the parts of the optimal signed extension (empty in the affine regime,
    where no extension exists).
    """

    regime: ContextualRegime
    negativity: Fraction | float
    portfolio: tuple[Fraction, ...] | None
    price: Fraction | None
    payoff_min: Fraction | None
    payoff_max: Fraction | None
    extension_plus: tuple[tuple[World, Fraction], ...]
    extension_minus: tuple[tuple[World, Fraction], ...]
    worlds: tuple[World, ...]
    telemetry: SeparationTelemetry
    bond_position: Fraction = Fraction(0)

    @property
    def is_arbitrage(self) -> bool:
        return self.regime is not ContextualRegime.NON_CONTEXTUAL

    @property
    def guaranteed_profit(self) -> Fraction:
        """Riskless profit of buying ``portfolio`` once: worst payoff minus price."""
        if not self.is_arbitrage:
            return Fraction(0)
        return self.payoff_min - self.price


@dataclass(frozen=True, slots=True)
class _StructuralReduction:
    """Identities ``R a_w = 0`` across all global worlds and an exact retained row basis."""

    identities: tuple[tuple[tuple[int, Fraction], ...], ...]
    retained_rows: tuple[int, ...]
    row_map: tuple[int, ...]


@lru_cache(maxsize=64)
def _structural_reduction(graph: SemanticFactorGraph) -> _StructuralReduction:
    """Derive structural row identities ``R A = 0`` over the full admissible world space.

    Every world column activates one state per clique (matching the mass coordinate ``D``)
    and assigns the same value to variables shared by overlapping cliques. Removing a
    pivot basis of ``R`` preserves the primal feasible set whenever ``R b = 0`` and lifts
    reduced duals into original coordinates by zero-padding removed rows.
    """
    d = graph.num_states
    one, neg_one = Fraction(1), Fraction(-1)
    identities: list[tuple[tuple[int, Fraction], ...]] = []
    seen: set[tuple[tuple[int, Fraction], ...]] = set()

    def add_identity(entries: dict[int, Fraction]) -> None:
        canonical = tuple(sorted((col, val) for col, val in entries.items() if val != 0))
        if canonical and canonical not in seen:
            seen.add(canonical)
            identities.append(canonical)

    # 1. Clique normalization identities: sum_{x in Omega_k} e_{k,x} - 1 = 0.
    for k in range(graph.num_cliques):
        row = {i: one for i in graph.state_range(k)}
        row[d] = neg_one
        add_identity(row)

    # 2. Overlapping-clique marginal consistency identities.
    # For single shared variables, a star anchored at the first clique containing v
    # spans all pairwise equalities across cliques containing v (including one-sided
    # locally impossible projections); multi-variable overlaps are added directly.
    first_clique: dict[int, int] = {}
    for k, clique in enumerate(graph.cliques):
        for v in clique:
            first_clique.setdefault(v, k)
    for j in range(graph.num_cliques):
        for k in range(j + 1, graph.num_cliques):
            shared = tuple(v for v in graph.cliques[j] if v in graph.cliques[k])
            if not shared:
                continue
            if len(shared) == 1 and j != first_clique[shared[0]]:
                continue
            pos_j = tuple(graph.cliques[j].index(v) for v in shared)
            pos_k = tuple(graph.cliques[k].index(v) for v in shared)
            by_assignment: dict[tuple[int, ...], dict[int, Fraction]] = {}
            for table_row in graph.tables[j]:
                key = tuple(table_row[p] for p in pos_j)
                by_assignment.setdefault(key, {})[graph.state_index(j, table_row)] = one
            for table_row in graph.tables[k]:
                key = tuple(table_row[p] for p in pos_k)
                by_assignment.setdefault(key, {})[graph.state_index(k, table_row)] = neg_one
            for entries in by_assignment.values():
                add_identity(entries)

    if not identities:
        retained = tuple(range(d + 1))
        return _StructuralReduction((), retained, retained)

    dense = [[fmpq(0)] * (d + 1) for _ in range(len(identities))]
    for r_idx, row in enumerate(identities):
        for col, val in row:
            dense[r_idx][col] = fmpq(val.numerator, val.denominator)
    reduced, rank = fmpq_mat(len(identities), d + 1, [v for r in dense for v in r]).rref()
    pivots: set[int] = set()
    col_cursor = 0
    for r_idx in range(rank):
        while col_cursor <= d and reduced[r_idx, col_cursor] == 0:
            col_cursor += 1
        if col_cursor <= d:
            pivots.add(col_cursor)
            col_cursor += 1
    retained = tuple(c for c in range(d + 1) if c not in pivots)
    row_map = [-1] * (d + 1)
    for new_row, orig_row in enumerate(retained):
        row_map[orig_row] = new_row
    return _StructuralReduction(tuple(identities), retained, tuple(row_map))


def _add_world(
    master: IncrementalRationalLP,
    graph: SemanticFactorGraph,
    world: World,
    row_map: Sequence[int],
) -> None:
    """Append the reduced positive and negative world columns."""
    one = Fraction(1)
    positive: dict[int, Fraction] = {}
    for orig in graph.column(world):
        mapped = row_map[orig]
        if mapped >= 0:
            positive[mapped] = one
    mass_mapped = row_map[graph.num_states]
    if mass_mapped >= 0:
        positive[mass_mapped] = one
    master.add_column(positive, Fraction(0))
    master.add_column({i: -v for i, v in positive.items()}, one)


def _fold_bond(
    graph: SemanticFactorGraph, prices: Sequence[Fraction], portfolio: tuple[Fraction, ...], bond: Fraction,
) -> tuple[tuple[Fraction, ...], Fraction]:
    """Absorb the bond into a normalized clique, preserving payoff and cost."""
    if bond:
        for clique in range(graph.num_cliques):
            states = graph.state_range(clique)
            if sum((prices[i] for i in states), Fraction(0)) == 1:
                folded = list(portfolio)
                for i in states:
                    folded[i] += bond
                return tuple(folded), Fraction(0)
    return portfolio, bond


def separate(
    graph: SemanticFactorGraph,
    nu: Sequence[Number],
    *,
    initial_worlds: Iterable[World] = (),
) -> ContextualCertificate:
    """Compute ``N(nu)`` exactly and return the witness for its regime."""
    started = time.perf_counter()
    prices = tuple(as_fraction(v) for v in nu)
    if len(prices) != graph.num_states:
        raise ValueError("nu needs one price per clique state")
    oracle = graph.oracle()
    calls_before, oracle_before = oracle.calls, oracle.seconds

    worlds: list[World] = list(dict.fromkeys(tuple(w) for w in initial_worlds))
    for world in worlds:
        graph.column(world)

    reduction = _structural_reduction(graph)
    full_rhs = prices + (Fraction(1),)
    for identity in reduction.identities:
        delta = sum((coeff * full_rhs[col] for col, coeff in identity), Fraction(0))
        if delta != 0:
            # Structural identity violated (R b != 0): check non-empty Omega, then return exact Farkas ray.
            if not worlds:
                seed = oracle.any_world()
                if seed is None:
                    raise FactualContradiction("the factor graph has no world (K_fact)")
                worlds.append(seed)
            sign = Fraction(1) if delta < 0 else Fraction(-1)
            u_full = [Fraction(0)] * (graph.num_states + 1)
            for col, coeff in identity:
                u_full[col] = sign * coeff
            portfolio, bond = _fold_bond(graph, prices, tuple(u_full[: graph.num_states]), u_full[graph.num_states])
            price = sum((u * p for u, p in zip(portfolio, prices)), Fraction(0)) + bond
            return ContextualCertificate(
                regime=ContextualRegime.AFFINELY_CONTEXTUAL,
                negativity=math.inf,
                portfolio=portfolio,
                price=price,
                payoff_min=Fraction(0),
                payoff_max=Fraction(0),
                extension_plus=(),
                extension_minus=(),
                worlds=tuple(worlds),
                telemetry=SeparationTelemetry(
                    master_solves=0,
                    worlds_generated=len(worlds),
                    oracle_calls=oracle.calls - calls_before,
                    lp_seconds=0.0,
                    oracle_seconds=oracle.seconds - oracle_before,
                    total_seconds=time.perf_counter() - started,
                    lp_routes=(),
                ),
                bond_position=bond,
            )

    if not worlds:
        # Any starting set is valid (Thm. 9.3(2)).  One world through each priced
        # clique state spares most of the infeasible masters a single seed goes through.
        seen: set[World] = set()
        for state, price in enumerate(prices):
            if price != 0:
                through = oracle.world_through(state)
                if through is not None and through not in seen:
                    seen.add(through)
                    worlds.append(through)
    if not worlds:
        seed = oracle.any_world()
        if seed is None:
            raise FactualContradiction("the factor graph has no world (K_fact)")
        worlds.append(seed)

    reduced_rhs = tuple(full_rhs[orig] for orig in reduction.retained_rows)
    master = IncrementalRationalLP(len(reduction.retained_rows), reduced_rhs)
    for world in worlds:
        _add_world(master, graph, world, reduction.row_map)

    lp_seconds = 0.0
    routes: list[str] = []
    solves = 0

    def telemetry() -> SeparationTelemetry:
        return SeparationTelemetry(
            master_solves=solves,
            worlds_generated=len(worlds),
            oracle_calls=oracle.calls - calls_before,
            lp_seconds=lp_seconds,
            oracle_seconds=oracle.seconds - oracle_before,
            total_seconds=time.perf_counter() - started,
            lp_routes=tuple(routes),
        )

    while True:
        solution = master.solve()
        solves += 1
        lp_seconds += solution.highs_seconds + solution.exact_seconds
        routes.append(solution.route)
        if solution.status not in (LPStatus.OPTIMAL, LPStatus.INFEASIBLE):
            raise RuntimeError("the negativity master has a non-negative objective")
        y_full = [Fraction(0)] * (graph.num_states + 1)
        for new_row, orig_row in enumerate(reduction.retained_rows):
            y_full[orig_row] = solution.y[new_row]
        portfolio, bond = _fold_bond(
            graph, prices, tuple(-v for v in y_full[: graph.num_states]), -y_full[graph.num_states],
        )
        price = sum((u * p for u, p in zip(portfolio, prices)), Fraction(0)) + bond

        if solution.status is LPStatus.INFEASIBLE:
            # Farkas ray of the master: zero payoff on the current worlds, negative price.
            low, high = oracle.minimize(portfolio), oracle.maximize(portfolio)
            low_value, high_value = low.value + bond, high.value + bond
            if low_value == 0 and high_value == 0:
                return ContextualCertificate(
                    regime=ContextualRegime.AFFINELY_CONTEXTUAL,
                    negativity=math.inf,
                    portfolio=portfolio,
                    price=price,
                    payoff_min=low_value,
                    payoff_max=high_value,
                    extension_plus=(),
                    extension_minus=(),
                    worlds=tuple(worlds),
                    telemetry=telemetry(),
                    bond_position=bond,
                )
            violators = [p.world for p, value in ((low, low_value), (high, high_value)) if value != 0]
        else:
            plus = tuple((w, solution.x[2 * i]) for i, w in enumerate(worlds) if solution.x[2 * i] > 0)
            minus = tuple(
                (w, solution.x[2 * i + 1]) for i, w in enumerate(worlds) if solution.x[2 * i + 1] > 0
            )
            if solution.objective == 0:
                # A non-negative extension exists; that alone proves nu is in M_glob.
                return ContextualCertificate(
                    regime=ContextualRegime.NON_CONTEXTUAL,
                    negativity=Fraction(0),
                    portfolio=None,
                    price=None,
                    payoff_min=None,
                    payoff_max=None,
                    extension_plus=plus,
                    extension_minus=(),
                    worlds=tuple(worlds),
                    telemetry=telemetry(),
                )
            low, high = oracle.minimize(portfolio), oracle.maximize(portfolio)
            low_value, high_value = low.value + bond, high.value + bond
            if low_value >= 0 and high_value <= 1:
                return ContextualCertificate(
                    regime=ContextualRegime.PROBABILISTICALLY_CONTEXTUAL,
                    negativity=solution.objective,
                    portfolio=portfolio,
                    price=price,
                    payoff_min=low_value,
                    payoff_max=high_value,
                    extension_plus=plus,
                    extension_minus=minus,
                    worlds=tuple(worlds),
                    telemetry=telemetry(),
                    bond_position=bond,
                )
            violators = []
            if low_value < 0:
                violators.append(low.world)
            if high_value > 1:
                violators.append(high.world)

        known = set(worlds)
        fresh = [w for w in dict.fromkeys(violators) if w not in known]
        if not fresh:
            raise RuntimeError("pricing returned no new world for an uncertified portfolio")
        worlds.extend(fresh)
        for world in fresh:
            _add_world(master, graph, world, reduction.row_map)


def verify_certificate(
    graph: SemanticFactorGraph,
    nu: Sequence[Number],
    certificate: ContextualCertificate,
) -> None:
    """Re-derive ``certificate`` from the graph and ``nu``; raise ``ValueError`` if it fails."""
    prices = tuple(as_fraction(v) for v in nu)
    oracle = graph.fresh_oracle()

    def require(condition: bool, message: str) -> None:
        if not condition:
            raise ValueError(f"contextual certificate rejected: {message}")

    require(len(prices) == graph.num_states, "one price is required per clique state")
    require(type(certificate.regime) is ContextualRegime, "unknown contextual regime")
    require(type(certificate.bond_position) is Fraction, "bond position must be an exact Fraction")
    if certificate.regime is not ContextualRegime.AFFINELY_CONTEXTUAL:
        require(type(certificate.negativity) is Fraction, "negativity must be an exact Fraction")
        signed: dict[World, Fraction] = {}
        for world, mass in certificate.extension_plus:
            require(graph.contains(world), "positive support is outside the global world set")
            require(type(mass) is Fraction, "positive mass must be an exact Fraction")
            require(mass > 0, "non-positive mass in the positive part")
            signed[world] = signed.get(world, Fraction(0)) + mass
        negative_mass = Fraction(0)
        for world, mass in certificate.extension_minus:
            require(graph.contains(world), "negative support is outside the global world set")
            require(type(mass) is Fraction, "negative mass must be an exact Fraction")
            require(mass > 0, "non-positive mass in the negative part")
            signed[world] = signed.get(world, Fraction(0)) - mass
            negative_mass += mass
        require(sum(signed.values(), Fraction(0)) == 1, "signed mass must equal one")
        require(graph.marginalize(signed) == prices, "extension does not marginalize to nu")
        require(negative_mass == certificate.negativity, "negative mass differs from N(nu)")
    if certificate.regime is ContextualRegime.NON_CONTEXTUAL:
        require(certificate.negativity == 0, "non-contextual family with non-zero negativity")
        require(certificate.portfolio is None and certificate.bond_position == 0, "non-contextual certificate has a portfolio")
        require(certificate.price is None and certificate.payoff_min is None and certificate.payoff_max is None,
                "non-contextual certificate has a claimed portfolio value")
        return

    portfolio = certificate.portfolio
    require(portfolio is not None and len(portfolio) == graph.num_states, "missing portfolio")
    require(all(type(u) is Fraction for u in portfolio), "portfolio must contain exact Fractions")
    require(all(type(v) is Fraction for v in (certificate.price, certificate.payoff_min, certificate.payoff_max)),
            "portfolio values must be exact Fractions")
    bond = certificate.bond_position
    price = sum((u * p for u, p in zip(portfolio, prices)), Fraction(0)) + bond
    require(price == certificate.price, "price differs from portfolio and bond cash flow")
    low, high = oracle.minimize(portfolio).value + bond, oracle.maximize(portfolio).value + bond
    require(low == certificate.payoff_min and high == certificate.payoff_max, "payoff range differs")
    if certificate.regime is ContextualRegime.AFFINELY_CONTEXTUAL:
        require(low == 0 and high == 0, "Farkas ray pays off in some world")
        require(price < 0, "Farkas ray has non-negative price")
        require(certificate.negativity == math.inf, "affine regime has infinite negativity")
        require(not certificate.extension_plus and not certificate.extension_minus, "affine regime has no signed extension")
    else:
        require(low >= 0 and high <= 1, "portfolio payoff leaves [0, 1]")
        require(certificate.negativity > 0, "contextual family with zero negativity")
        require(-price == certificate.negativity, "duality gap between -<u, nu> and N(nu)")


# --------------------------------------------------------------------------- #
# The pairwise (loopy) relaxation of Cor. 3.4
# --------------------------------------------------------------------------- #


def _consistency_rows(graph: SemanticFactorGraph) -> list[dict[int, Fraction]]:
    """Homogeneous rows ``r . tau = 0`` cutting out pairwise-consistent families.

    For each pair of cliques, one row per assignment of their shared variables
    equates the two marginals; for disjoint cliques the shared assignment is
    empty and the row equates total masses.
    """
    rows: list[dict[int, Fraction]] = []
    one = Fraction(1)
    for j in range(graph.num_cliques):
        for k in range(j + 1, graph.num_cliques):
            shared = [v for v in graph.cliques[j] if v in graph.cliques[k]]
            position_j = [graph.cliques[j].index(v) for v in shared]
            position_k = [graph.cliques[k].index(v) for v in shared]
            by_assignment: dict[tuple[int, ...], dict[int, Fraction]] = {}
            for row in graph.tables[j]:
                key = tuple(row[p] for p in position_j)
                by_assignment.setdefault(key, {})[graph.state_index(j, row)] = one
            for row in graph.tables[k]:
                key = tuple(row[p] for p in position_k)
                by_assignment.setdefault(key, {})[graph.state_index(k, row)] = -one
            rows.extend(by_assignment.values())
    return rows


def is_locally_consistent(graph: SemanticFactorGraph, nu: Sequence[Number]) -> bool:
    """Whether ``nu`` is in ``L(G)``: non-negative, normalized, pairwise consistent."""
    prices = tuple(as_fraction(v) for v in nu)
    if len(prices) != graph.num_states or any(p < 0 for p in prices):
        return False
    for k in range(graph.num_cliques):
        if sum((prices[i] for i in graph.state_range(k)), Fraction(0)) != 1:
            return False
    return all(
        sum((c * prices[i] for i, c in row.items()), Fraction(0)) == 0
        for row in _consistency_rows(graph)
    )


def pairwise_relaxation_negativity(graph: SemanticFactorGraph, nu: Sequence[Number]) -> Fraction | float:
    """Negativity of ``nu`` when global measures are replaced by pairwise-consistent families.

    ``inf { mass(tau^-) : tau^+ - tau^- = nu, mass(tau^+) - mass(tau^-) = 1,
    tau^+/- >= 0 pairwise consistent }``.
    Every signed extension ``mu`` of ``nu`` gives a feasible ``tau^+/- = P mu^+/-``
    of the same cost, so the value is at most ``N(nu)``.  It is ``0`` for every
    ``nu`` in ``L(G)`` and ``math.inf`` when normalization or pairwise
    consistency fails.
    """
    prices = tuple(as_fraction(v) for v in nu)
    if len(prices) != graph.num_states:
        raise ValueError("nu needs one price per clique state")
    d = graph.num_states
    consistency = _consistency_rows(graph)
    num_rows = d + 2 * len(consistency) + 1
    columns: list[dict[int, Fraction]] = [dict() for _ in range(2 * d)]
    for i in range(d):
        columns[i][i] = Fraction(1)
        columns[d + i][i] = Fraction(-1)
    for r, row in enumerate(consistency):
        for i, c in row.items():
            columns[i][d + r] = c
            columns[d + i][d + len(consistency) + r] = c
    for i in graph.state_range(0):
        columns[i][num_rows - 1] = Fraction(1)
        columns[d + i][num_rows - 1] = Fraction(-1)
    cost = [Fraction(0)] * d + [
        Fraction(1) if i in graph.state_range(0) else Fraction(0) for i in range(d)
    ]
    rhs = list(prices) + [Fraction(0)] * (2 * len(consistency)) + [Fraction(1)]
    solution = solve(StandardFormLP.build(num_rows, columns, rhs, cost))
    if solution.status is LPStatus.INFEASIBLE:
        return math.inf
    return solution.objective
