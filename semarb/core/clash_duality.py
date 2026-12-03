"""Pre-collapse normative-clash arbitrage and finite-depth C* duality (sections 4 and 10).

Each instrument has a finite-depth order book and, in every world, a
pre-collapse payoff interval ``[y_lo(w), y_hi(w)]`` that depends on one clique
of a semantic factor graph.  For a portfolio ``w`` of net positions:

    C(w)      = sum_i phi_i(w_i)                    exact book-sweep cost, C(0) = 0
    Pi(w; w') = sum_i w_i^+ y_lo_i(w') - w_i^- y_hi_i(w')    adversarial payoff
    V_arb     = sup_w ( min over worlds Pi(w; .) - C(w) )
              = min over p in P_N of C*(p)          (Thm. 10.5)

``solve_clash`` computes ``V_arb`` by column generation over worlds
(Thm. 10.8) and returns both sides of the duality in exact rationals: the
portfolio with its certified worst-case payoff, and a price vector in ``P_N``
with a supporting measure on at most ``n + 1`` worlds.  The two values are
equal as ``Fraction``s.  When ``V_arb = 0`` the price vector lies inside every
book's bid-ask spread, which is the no-arbitrage certificate of Thm. 4.4(1).

The restricted master is the Fenchel dual in bid/ask form.  Because books are
non-crossed, ``min over p_i in [E[y_lo_i], E[y_hi_i]] of phi_i*(p_i)`` equals
``sum_k q+_k (E[y_lo_i] - a_k)^+ + sum_l q-_l (b_l - E[y_hi_i])^+``, so worlds
enter only as columns and the row count is fixed at one plus the number of
book levels.  Every variable has bounds ``(0, +inf)``; level capacities appear
as objective coefficients, never as variable bounds.
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Sequence

from flint import fmpq, fmpq_mat

from .epistemic import (
    N4,
    FactualContradiction,
    Number,
    PayoffInterval,
    Settlement,
    VenueDisputeMap,
    as_fraction,
    world_payoff,
)
from .exact_lp import LPStatus, StandardFormLP, solve
from .factor_graph import CliqueAdditiveOracle, SemanticFactorGraph, World

__all__ = [
    "PriceLevel",
    "OrderBookLadder",
    "Instrument",
    "ClashMarket",
    "PortfolioCertificate",
    "ClashTelemetry",
    "ClashCertificate",
    "certify_portfolio",
    "solve_clash",
    "verify_certificate",
    "caratheodory_reduce",
]


# --------------------------------------------------------------------------- #
# Finite-depth order books (Def. 4.1, Lemma 4.2)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class PriceLevel:
    """A resting level: fee-adjusted price and available quantity."""

    price: Fraction
    quantity: Fraction

    def __init__(self, price: Number, quantity: Number) -> None:
        price_f, quantity_f = as_fraction(price), as_fraction(quantity)
        if quantity_f < 0:
            raise ValueError("level quantity cannot be negative")
        object.__setattr__(self, "price", price_f)
        object.__setattr__(self, "quantity", quantity_f)


@dataclass(frozen=True, slots=True)
class OrderBookLadder:
    """Non-crossed finite-depth book: asks ascending, bids descending.

    Levels whose quantity is exactly zero are dropped on construction; a level
    with any positive quantity, however small, is kept.
    """

    asks: tuple[PriceLevel, ...]
    bids: tuple[PriceLevel, ...]

    def __init__(self, asks: Iterable[PriceLevel] = (), bids: Iterable[PriceLevel] = ()) -> None:
        ask_levels = tuple(level for level in asks if level.quantity != 0)
        bid_levels = tuple(level for level in bids if level.quantity != 0)
        if any(x.price > y.price for x, y in zip(ask_levels, ask_levels[1:])):
            raise ValueError("ask prices must be ascending")
        if any(x.price < y.price for x, y in zip(bid_levels, bid_levels[1:])):
            raise ValueError("bid prices must be descending")
        if ask_levels and bid_levels and bid_levels[0].price > ask_levels[0].price:
            raise ValueError("crossed book")
        object.__setattr__(self, "asks", ask_levels)
        object.__setattr__(self, "bids", bid_levels)

    @property
    def max_buy(self) -> Fraction:
        return sum((level.quantity for level in self.asks), Fraction(0))

    @property
    def max_sell(self) -> Fraction:
        return sum((level.quantity for level in self.bids), Fraction(0))

    def cost(self, position: Number) -> Fraction | float:
        """``phi(z)``: cash paid to reach net position ``z`` (negative when selling).

        ``math.inf`` beyond the book's depth.
        """
        z = as_fraction(position)
        if z > self.max_buy or -z > self.max_sell:
            return math.inf
        total, remaining = Fraction(0), abs(z)
        for level in self.asks if z > 0 else self.bids:
            if remaining == 0:
                break
            take = min(remaining, level.quantity)
            total += take * level.price
            remaining -= take
        return total if z > 0 else -total

    def conjugate(self, price: Number) -> Fraction:
        """``phi*(p) = sum q+ (p - a)^+ + sum q- (b - p)^+`` (Lemma 4.2)."""
        p = as_fraction(price)
        total = Fraction(0)
        for level in self.asks:
            if p > level.price:
                total += level.quantity * (p - level.price)
        for level in self.bids:
            if level.price > p:
                total += level.quantity * (level.price - p)
        return total


# --------------------------------------------------------------------------- #
# Instruments and the market
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class Instrument:
    """A tradeable claim whose payoff interval depends on one clique's assignment.

    ``payoffs[r]`` is the interval in worlds that project onto row ``r`` of the
    clique's table.  A multi-leg complex book is one instrument with one book.
    """

    instrument_id: str
    clique: int
    payoffs: tuple[PayoffInterval, ...]
    book: OrderBookLadder

    @classmethod
    def from_rulebook(
        cls,
        instrument_id: str,
        clique: int,
        verdicts: Sequence[N4],
        rho: VenueDisputeMap,
        phi: Settlement,
        book: OrderBookLadder,
    ) -> "Instrument":
        """Payoffs ``phi(rho(R(row)))`` from a compiled rulebook's verdict per clique row.

        A ``kRule`` verdict becomes the venue's dispute interval; it is neither
        dropped nor widened to ``[0, 1]``.
        """
        return cls(instrument_id, clique, tuple(world_payoff(v, rho, phi) for v in verdicts), book)


@dataclass(frozen=True, slots=True)
class ClashMarket:
    graph: SemanticFactorGraph
    instruments: tuple[Instrument, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "instruments", tuple(self.instruments))
        if not self.instruments:
            raise ValueError("a market needs at least one instrument")
        for instrument in self.instruments:
            if not 0 <= instrument.clique < self.graph.num_cliques:
                raise ValueError(f"{instrument.instrument_id}: unknown clique")
            if len(instrument.payoffs) != len(self.graph.tables[instrument.clique]):
                raise ValueError(f"{instrument.instrument_id}: one payoff interval per clique row")

    def restrict(self, clique: int, keep) -> "ClashMarket":
        """The market after a fact rules out the rows of ``clique`` failing ``keep``."""
        table = self.graph.tables[clique]
        kept = [i for i, row in enumerate(table) if keep(row)]
        graph = self.graph.restrict(clique, keep)
        instruments = tuple(
            Instrument(x.instrument_id, x.clique, tuple(x.payoffs[i] for i in kept), x.book)
            if x.clique == clique
            else x
            for x in self.instruments
        )
        return ClashMarket(graph, instruments)

    def payoff_box(self, world: World) -> tuple[PayoffInterval, ...]:
        """``I(world)``: one interval per instrument."""
        out = []
        for instrument in self.instruments:
            row = self.graph.project(world, instrument.clique)
            local = self.graph.state_index(instrument.clique, row) - self.graph.state_range(instrument.clique)[0]
            out.append(instrument.payoffs[local])
        return tuple(out)

    def adversarial_payoff(self, portfolio: Sequence[Fraction], world: World) -> Fraction:
        """``Pi(w; world)``: longs settle at the low end, shorts at the high end."""
        total = Fraction(0)
        for position, interval in zip(portfolio, self.payoff_box(world)):
            total += position * (interval.lo if position > 0 else interval.hi)
        return total

    def execution_cost(self, portfolio: Sequence[Fraction]) -> Fraction | float:
        """``C(w)``, or ``math.inf`` if some leg exceeds its book."""
        total: Fraction | float = Fraction(0)
        for position, instrument in zip(portfolio, self.instruments):
            total = total + instrument.book.cost(position)
        return total

    def conjugate(self, prices: Sequence[Fraction]) -> Fraction:
        """``C*(p) = sum_i phi_i*(p_i)``."""
        return sum(
            (instrument.book.conjugate(p) for p, instrument in zip(prices, self.instruments)), Fraction(0)
        )

    def pricing_objective(self, portfolio: Sequence[Fraction]) -> tuple[Fraction, ...]:
        """``Pi(w; .)`` as a clique-additive function on clique states."""
        psi = [Fraction(0)] * self.graph.num_states
        for position, instrument in zip(portfolio, self.instruments):
            if position == 0:
                continue
            base = self.graph.state_range(instrument.clique)[0]
            for local, interval in enumerate(instrument.payoffs):
                psi[base + local] += position * (interval.lo if position > 0 else interval.hi)
        return tuple(psi)


# --------------------------------------------------------------------------- #
# Certificates
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class PortfolioCertificate:
    """Exact worst case of one portfolio over every world.

    ``surplus = payoff_lower_bound - execution_cost`` is a riskless profit in
    every world when it is positive (Thm. 10.8(3)).
    """

    portfolio: tuple[Fraction, ...]
    execution_cost: Fraction | float
    payoff_lower_bound: Fraction
    worst_world: World

    @property
    def surplus(self) -> Fraction | float:
        return self.payoff_lower_bound - self.execution_cost

    @property
    def is_arbitrage(self) -> bool:
        return self.surplus > 0


def certify_portfolio(
    market: ClashMarket, portfolio: Sequence[Number], *, oracle: CliqueAdditiveOracle | None = None
) -> PortfolioCertificate:
    """Price ``portfolio`` against every world in exact arithmetic."""
    w = tuple(as_fraction(v) for v in portfolio)
    if len(w) != len(market.instruments):
        raise ValueError("one position per instrument")
    oracle = oracle or CliqueAdditiveOracle(market.graph)
    worst = oracle.minimize(market.pricing_objective(w))
    if worst.value != market.adversarial_payoff(w, worst.world):
        raise RuntimeError("pricing objective disagrees with the adversarial payoff")
    return PortfolioCertificate(w, market.execution_cost(w), worst.value, worst.world)


@dataclass(frozen=True, slots=True)
class ClashTelemetry:
    master_solves: int
    worlds_generated: int
    oracle_calls: int
    lp_seconds: float
    oracle_seconds: float
    total_seconds: float
    lp_routes: tuple[str, ...]


@dataclass(frozen=True, slots=True)
class ClashCertificate:
    """Both sides of Thm. 10.5 at the optimum, in exact rationals.

    Primal: ``primal`` certifies ``portfolio`` with surplus ``V_arb``; ``fills``
    gives, per instrument, the quantity taken at each ask level and each bid
    level.  Dual: ``fair_price = sum_w measure(w) * realizations(w)`` lies in
    ``P_N`` and ``C*(fair_price) == V_arb``.  ``measure`` is supported on at
    most ``n + 1`` worlds.
    """

    primal: PortfolioCertificate
    fills: tuple[tuple[tuple[Fraction, ...], tuple[Fraction, ...]], ...]
    fair_price: tuple[Fraction, ...]
    measure: tuple[tuple[World, Fraction], ...]
    realizations: tuple[tuple[World, tuple[Fraction, ...]], ...]
    dual_value: Fraction
    worlds: tuple[World, ...]
    telemetry: ClashTelemetry

    @property
    def portfolio(self) -> tuple[Fraction, ...]:
        return self.primal.portfolio

    @property
    def surplus(self) -> Fraction:
        return self.primal.surplus  # type: ignore[return-value]

    @property
    def is_arbitrage(self) -> bool:
        return self.surplus > 0

    @property
    def duality_gap(self) -> Fraction:
        return self.dual_value - self.surplus


# --------------------------------------------------------------------------- #
# Caratheodory reduction (Thm. 10.8(1))
# --------------------------------------------------------------------------- #


def caratheodory_reduce(
    points: Sequence[Sequence[Fraction]], weights: Sequence[Fraction]
) -> list[tuple[int, Fraction]]:
    """Rewrite a convex combination in ``R^n`` on at most ``n + 1`` of its points.

    Returns ``(index, weight)`` pairs with positive weights and the same
    barycenter and total weight.
    """
    active = [(i, w) for i, w in enumerate(weights) if w > 0]
    dimension = len(points[0]) if points else 0
    while len(active) > dimension + 1:
        rows = [[fmpq(p.numerator, p.denominator) for p in (points[i][d] for i, _ in active)] for d in range(dimension)]
        rows.append([fmpq(1)] * len(active))
        reduced, rank = fmpq_mat(rows).rref()
        pivots, row = [], 0
        for column in range(len(active)):
            if row < rank and reduced[row, column] != 0:
                pivots.append(column)
                row += 1
        free = next(c for c in range(len(active)) if c not in pivots)
        # An affine dependency: coefficient 1 on the free column, -rref entry on each pivot.
        dependency = [Fraction(0)] * len(active)
        dependency[free] = Fraction(1)
        for r, column in enumerate(pivots):
            entry = reduced[r, free]
            dependency[column] = -Fraction(int(entry.p), int(entry.q))
        step = min(w / c for (_, w), c in zip(active, dependency) if c > 0)
        active = [
            (i, w - step * c) for (i, w), c in zip(active, dependency) if w - step * c > 0
        ]
    return active


# --------------------------------------------------------------------------- #
# Column generation (Thm. 10.8)
# --------------------------------------------------------------------------- #


def _master(market: ClashMarket, worlds: Sequence[World]) -> tuple[StandardFormLP, list[tuple[int, str, int]]]:
    """The restricted Fenchel dual over ``worlds`` and the meaning of rows ``1..``.

    Columns: one ``mu`` per world, then per level a slack ``s`` (cost = level
    quantity) and a surplus ``e`` (cost 0).  Row 0 is ``sum mu = 1``; each ask
    level has ``s - E[y_lo] - e = -a`` and each bid level ``s + E[y_hi] - e = b``.
    """
    one = Fraction(1)
    levels: list[tuple[int, str, int]] = []
    for i, instrument in enumerate(market.instruments):
        levels.extend((i, "ask", k) for k in range(len(instrument.book.asks)))
        levels.extend((i, "bid", k) for k in range(len(instrument.book.bids)))
    rows_of: dict[int, list[tuple[int, str]]] = {}
    for r, (i, side, _) in enumerate(levels, start=1):
        rows_of.setdefault(i, []).append((r, side))
    columns: list[tuple[tuple[int, Fraction], ...]] = []
    cost: list[Fraction] = []
    for world in worlds:
        entries = [(0, one)]
        for i, interval in enumerate(market.payoff_box(world)):
            for r, side in rows_of.get(i, ()):
                value = -interval.lo if side == "ask" else interval.hi
                if value != 0:
                    entries.append((r, value))
        columns.append(tuple(sorted(entries)))
        cost.append(Fraction(0))
    rhs = [one]
    for r, (i, side, k) in enumerate(levels, start=1):
        book = market.instruments[i].book
        level = book.asks[k] if side == "ask" else book.bids[k]
        columns.append(((r, one),))
        cost.append(level.quantity)
        columns.append(((r, -one),))
        cost.append(Fraction(0))
        rhs.append(-level.price if side == "ask" else level.price)
    return StandardFormLP(1 + len(levels), tuple(columns), tuple(rhs), tuple(cost)), levels


def solve_clash(
    market: ClashMarket,
    *,
    oracle: CliqueAdditiveOracle | None = None,
    initial_worlds: Iterable[World] = (),
) -> ClashCertificate:
    """Compute ``V_arb`` exactly with its primal and dual witnesses."""
    started = time.perf_counter()
    oracle = oracle or CliqueAdditiveOracle(market.graph)
    calls_before, oracle_before = oracle.calls, oracle.seconds
    worlds: list[World] = list(dict.fromkeys(tuple(w) for w in initial_worlds))
    for world in worlds:
        market.graph.column(world)
    if not worlds:
        seed = oracle.any_world()
        if seed is None:
            raise FactualContradiction("the factor graph has no world (K_fact)")
        worlds.append(seed)

    n = len(market.instruments)
    lp_seconds, routes, solves = 0.0, [], 0
    while True:
        lp, levels = _master(market, worlds)
        solution = solve(lp)
        solves += 1
        lp_seconds += solution.highs_seconds + solution.exact_seconds
        routes.append(solution.route)
        if solution.status is not LPStatus.OPTIMAL:
            raise RuntimeError(f"restricted master is {solution.status.value}; it is feasible and bounded")
        # Row multipliers of the level rows are the fills; net them into positions.
        asks = [[Fraction(0)] * len(x.book.asks) for x in market.instruments]
        bids = [[Fraction(0)] * len(x.book.bids) for x in market.instruments]
        for r, (i, side, k) in enumerate(levels, start=1):
            (asks if side == "ask" else bids)[i][k] = solution.y[r]
        portfolio = tuple(sum(asks[i], Fraction(0)) - sum(bids[i], Fraction(0)) for i in range(n))
        primal = certify_portfolio(market, portfolio, oracle=oracle)
        if primal.surplus == solution.objective:
            break
        if primal.surplus > solution.objective or primal.worst_world in worlds:
            raise RuntimeError("restricted master is not an upper bound on the certified surplus")
        worlds.append(primal.worst_world)

    # Dual witness.  E[y_lo] and E[y_hi] come from the master's measure; the fair
    # price of each instrument is the point of [E[y_lo], E[y_hi]] nearest its spread.
    support = [(w, solution.x[j]) for j, w in enumerate(worlds) if solution.x[j] > 0]
    boxes = {w: market.payoff_box(w) for w, _ in support}
    fair_price, blend = [], []
    for i, instrument in enumerate(market.instruments):
        low = sum((m * boxes[w][i].lo for w, m in support), Fraction(0))
        high = sum((m * boxes[w][i].hi for w, m in support), Fraction(0))
        price = low
        if instrument.book.bids:
            price = max(price, min(high, instrument.book.bids[0].price))
        if instrument.book.asks:
            price = min(price, max(low, instrument.book.asks[0].price))
        fair_price.append(price)
        blend.append((price - low) / (high - low) if high > low else Fraction(0))
    realized = {
        w: tuple(boxes[w][i].lo + blend[i] * boxes[w][i].width for i in range(n)) for w, _ in support
    }
    reduced = caratheodory_reduce([realized[w] for w, _ in support], [m for _, m in support])
    measure = tuple((support[j][0], mass) for j, mass in reduced)
    certificate = ClashCertificate(
        primal=primal,
        fills=tuple((tuple(asks[i]), tuple(bids[i])) for i in range(n)),
        fair_price=tuple(fair_price),
        measure=measure,
        realizations=tuple((w, realized[w]) for w, _ in measure),
        dual_value=market.conjugate(fair_price),
        worlds=tuple(worlds),
        telemetry=ClashTelemetry(
            master_solves=solves,
            worlds_generated=len(worlds),
            oracle_calls=oracle.calls - calls_before,
            lp_seconds=lp_seconds,
            oracle_seconds=oracle.seconds - oracle_before,
            total_seconds=time.perf_counter() - started,
            lp_routes=tuple(routes),
        ),
    )
    verify_certificate(market, certificate, oracle=oracle)
    return certificate


def verify_certificate(
    market: ClashMarket, certificate: ClashCertificate, *, oracle: CliqueAdditiveOracle | None = None
) -> None:
    """Re-derive both sides of the duality from the market; raise ``ValueError`` on any mismatch."""

    def require(condition: bool, message: str) -> None:
        if not condition:
            raise ValueError(f"clash certificate rejected: {message}")

    n = len(market.instruments)
    fresh = certify_portfolio(market, certificate.portfolio, oracle=oracle)
    require(fresh.payoff_lower_bound == certificate.primal.payoff_lower_bound, "payoff lower bound")
    require(fresh.execution_cost == certificate.primal.execution_cost, "execution cost")
    require(certificate.surplus >= 0, "negative surplus")
    for i, instrument in enumerate(market.instruments):
        ask_fills, bid_fills = certificate.fills[i]
        require(
            all(0 <= f <= level.quantity for f, level in zip(ask_fills, instrument.book.asks))
            and all(0 <= f <= level.quantity for f, level in zip(bid_fills, instrument.book.bids)),
            "fill outside a level's quantity",
        )
        require(
            sum(ask_fills, Fraction(0)) - sum(bid_fills, Fraction(0)) == certificate.portfolio[i],
            "fills do not net to the position",
        )
    total = sum((mass for _, mass in certificate.measure), Fraction(0))
    require(total == 1 and all(mass > 0 for _, mass in certificate.measure), "measure is not a probability")
    require(len(certificate.measure) <= n + 1, "measure has more than n + 1 worlds")
    realized = dict(certificate.realizations)
    price = [Fraction(0)] * n
    for world, mass in certificate.measure:
        box = market.payoff_box(world)
        for i in range(n):
            require(box[i].lo <= realized[world][i] <= box[i].hi, "realization outside its payoff box")
            price[i] += mass * realized[world][i]
    require(tuple(price) == certificate.fair_price, "fair price is not the measure's expectation")
    require(market.conjugate(certificate.fair_price) == certificate.dual_value, "dual value")
    require(certificate.dual_value == certificate.surplus, "duality gap is not zero")
