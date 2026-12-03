"""Treewidth-free contextual arbitrage separation (section 9).

For a price family ``nu`` on the clique states of a semantic factor graph, the
contextual negativity is

    N(nu) = inf { sum(mu^-) : P mu = nu }
          = sup { -<u, nu> : 0 <= (P^T u)(w) <= 1 for every world w }   (Thm. 9.2)

``P`` and ``P^T`` are ``SemanticFactorGraph.marginalize`` and
``SemanticFactorGraph.settle``; ``R^Omega`` is never materialized, so ``P``
acts on finitely supported measures and ``P^T u`` is evaluated world by world.

``separate`` computes ``N(nu)`` by column generation (Thm. 9.3): a ``D``-row master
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
import math
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

from .epistemic import FactualContradiction, Number, as_fraction
from .exact_lp import LPStatus, StandardFormLP, solve
from .factor_graph import CliqueAdditiveOracle, SemanticFactorGraph, World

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
    ``<u, nu>``.  ``payoff_min`` and ``payoff_max`` are the exact extremes of
    ``P^T u`` over all worlds.  ``extension_plus`` and ``extension_minus`` are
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

    @property
    def is_arbitrage(self) -> bool:
        return self.regime is not ContextualRegime.NON_CONTEXTUAL

    @property
    def guaranteed_profit(self) -> Fraction:
        """Riskless profit of buying ``portfolio`` once: worst payoff minus price."""
        if not self.is_arbitrage:
            return Fraction(0)
        return self.payoff_min - self.price


def _master(graph: SemanticFactorGraph, nu: Sequence[Fraction], worlds: Sequence[World]) -> StandardFormLP:
    """``min 1.mu^-`` subject to ``P_S mu^+ - P_S mu^- = nu``, all variables in ``[0, +inf)``."""
    one = Fraction(1)
    columns, cost = [], []
    for world in worlds:
        states = graph.column(world)
        columns.append(tuple((index, one) for index in sorted(states)))
        cost.append(Fraction(0))
    for world in worlds:
        states = graph.column(world)
        columns.append(tuple((index, -one) for index in sorted(states)))
        cost.append(one)
    return StandardFormLP(graph.num_states, tuple(columns), tuple(nu), tuple(cost))


def separate(
    graph: SemanticFactorGraph,
    nu: Sequence[Number],
    *,
    oracle: CliqueAdditiveOracle | None = None,
    initial_worlds: Iterable[World] = (),
) -> ContextualCertificate:
    """Compute ``N(nu)`` exactly and return the witness for its regime."""
    started = time.perf_counter()
    prices = tuple(as_fraction(v) for v in nu)
    if len(prices) != graph.num_states:
        raise ValueError("nu needs one price per clique state")
    oracle = oracle or CliqueAdditiveOracle(graph)
    calls_before, oracle_before = oracle.calls, oracle.seconds

    worlds: list[World] = list(dict.fromkeys(tuple(w) for w in initial_worlds))
    for world in worlds:
        graph.column(world)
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
        solution = solve(_master(graph, prices, worlds))
        solves += 1
        lp_seconds += solution.highs_seconds + solution.exact_seconds
        routes.append(solution.route)
        portfolio = tuple(-v for v in solution.y)
        price = sum((u * p for u, p in zip(portfolio, prices)), Fraction(0))
        count = len(worlds)

        if solution.status is LPStatus.INFEASIBLE:
            # Farkas ray of the master: zero payoff on the current worlds, negative price.
            low, high = oracle.minimize(portfolio), oracle.maximize(portfolio)
            if low.value == 0 and high.value == 0:
                return ContextualCertificate(
                    regime=ContextualRegime.AFFINELY_CONTEXTUAL,
                    negativity=math.inf,
                    portfolio=portfolio,
                    price=price,
                    payoff_min=low.value,
                    payoff_max=high.value,
                    extension_plus=(),
                    extension_minus=(),
                    worlds=tuple(worlds),
                    telemetry=telemetry(),
                )
            violators = [p.world for p in (low, high) if p.value != 0]
        else:
            plus = tuple((w, solution.x[i]) for i, w in enumerate(worlds) if solution.x[i] > 0)
            minus = tuple(
                (w, solution.x[count + i]) for i, w in enumerate(worlds) if solution.x[count + i] > 0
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
            if low.value >= 0 and high.value <= 1:
                return ContextualCertificate(
                    regime=ContextualRegime.PROBABILISTICALLY_CONTEXTUAL,
                    negativity=solution.objective,
                    portfolio=portfolio,
                    price=price,
                    payoff_min=low.value,
                    payoff_max=high.value,
                    extension_plus=plus,
                    extension_minus=minus,
                    worlds=tuple(worlds),
                    telemetry=telemetry(),
                )
            violators = []
            if low.value < 0:
                violators.append(low.world)
            if high.value > 1:
                violators.append(high.world)

        known = set(worlds)
        fresh = [w for w in dict.fromkeys(violators) if w not in known]
        if not fresh:
            raise RuntimeError("pricing returned no new world for an uncertified portfolio")
        worlds.extend(fresh)


def verify_certificate(
    graph: SemanticFactorGraph,
    nu: Sequence[Number],
    certificate: ContextualCertificate,
    *,
    oracle: CliqueAdditiveOracle | None = None,
) -> None:
    """Re-derive ``certificate`` from the graph and ``nu``; raise ``ValueError`` if it fails."""
    prices = tuple(as_fraction(v) for v in nu)
    oracle = oracle or CliqueAdditiveOracle(graph)

    def require(condition: bool, message: str) -> None:
        if not condition:
            raise ValueError(f"contextual certificate rejected: {message}")

    if certificate.regime is not ContextualRegime.AFFINELY_CONTEXTUAL:
        signed: dict[World, Fraction] = {}
        for world, mass in certificate.extension_plus:
            require(mass > 0, "non-positive mass in the positive part")
            signed[world] = signed.get(world, Fraction(0)) + mass
        negative_mass = Fraction(0)
        for world, mass in certificate.extension_minus:
            require(mass > 0, "non-positive mass in the negative part")
            signed[world] = signed.get(world, Fraction(0)) - mass
            negative_mass += mass
        require(graph.marginalize(signed) == prices, "extension does not marginalize to nu")
        require(negative_mass == certificate.negativity, "negative mass differs from N(nu)")
    if certificate.regime is ContextualRegime.NON_CONTEXTUAL:
        require(certificate.negativity == 0, "non-contextual family with non-zero negativity")
        return

    portfolio = certificate.portfolio
    require(portfolio is not None and len(portfolio) == graph.num_states, "missing portfolio")
    price = sum((u * p for u, p in zip(portfolio, prices)), Fraction(0))
    require(price == certificate.price, "price is not <u, nu>")
    low, high = oracle.minimize(portfolio).value, oracle.maximize(portfolio).value
    require(low == certificate.payoff_min and high == certificate.payoff_max, "payoff range differs")
    if certificate.regime is ContextualRegime.AFFINELY_CONTEXTUAL:
        require(low == 0 and high == 0, "Farkas ray pays off in some world")
        require(price < 0, "Farkas ray has non-negative price")
        require(certificate.negativity == math.inf, "affine regime has infinite negativity")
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

    ``inf { mass(tau^-) : tau^+ - tau^- = nu, tau^+/- >= 0 pairwise consistent }``.
    Every signed extension ``mu`` of ``nu`` gives a feasible ``tau^+/- = P mu^+/-``
    of the same cost, so the value is at most ``N(nu)``.  It is ``0`` for every
    ``nu`` in ``L(G)`` and ``math.inf`` when ``nu`` is not pairwise consistent.
    """
    prices = tuple(as_fraction(v) for v in nu)
    if len(prices) != graph.num_states:
        raise ValueError("nu needs one price per clique state")
    d = graph.num_states
    consistency = _consistency_rows(graph)
    num_rows = d + 2 * len(consistency)
    columns: list[dict[int, Fraction]] = [dict() for _ in range(2 * d)]
    for i in range(d):
        columns[i][i] = Fraction(1)
        columns[d + i][i] = Fraction(-1)
    for r, row in enumerate(consistency):
        for i, c in row.items():
            columns[i][d + r] = c
            columns[d + i][d + len(consistency) + r] = c
    cost = [Fraction(0)] * d + [
        Fraction(1) if i in graph.state_range(0) else Fraction(0) for i in range(d)
    ]
    rhs = list(prices) + [Fraction(0)] * (2 * len(consistency))
    solution = solve(StandardFormLP.build(num_rows, columns, rhs, cost))
    if solution.status is LPStatus.INFEASIBLE:
        return math.inf
    return solution.objective
