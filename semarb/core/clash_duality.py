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

import enum
import math
import time
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Iterable, Mapping, Sequence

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
from .exact_lp import IncrementalRationalLP, LPStatus
from .factor_graph import (
    CliqueAdditiveOracle,
    PricedWorld,
    PricingBound,
    SemanticFactorGraph,
    World,
    verify_pricing_bound,
)

__all__ = [
    "PriceLevel",
    "OrderBookLadder",
    "Instrument",
    "ClashMarket",
    "PortfolioCertificate",
    "PortfolioBound",
    "DualUpperCertificate",
    "PrimalDualBracket",
    "ActionTier",
    "ActionAdmissibility",
    "ClashTelemetry",
    "ClashCertificate",
    "certify_portfolio",
    "bound_portfolio",
    "verify_portfolio_bound",
    "build_dual_upper_certificate",
    "verify_dual_upper_certificate",
    "bracket_portfolio",
    "verify_primal_dual_bracket",
    "classify_action",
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
        asks, bids = tuple(asks), tuple(bids)
        if any(not isinstance(level, PriceLevel) for level in asks + bids):
            raise TypeError("book levels must be PriceLevel values")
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

    def evaluate_fills(
        self, ask_fills: Sequence[Fraction], bid_fills: Sequence[Fraction],
    ) -> tuple[Fraction, Fraction]:
        """Return net position and actual cash paid by a complete fill plan.

        This is distinct from ``cost(position)``, which minimizes acquisition
        cost over all fills attaining that position. A certificate must pay
        for its submitted fills, including any simultaneous buys and sells.
        """
        if len(ask_fills) != len(self.asks) or len(bid_fills) != len(self.bids):
            raise ValueError("one fill quantity is required per book level")
        if any(type(f) is not Fraction for f in (*ask_fills, *bid_fills)):
            raise ValueError("fill quantities must be exact Fractions")
        for fills, levels in ((ask_fills, self.asks), (bid_fills, self.bids)):
            if any(f < 0 or f > level.quantity for f, level in zip(fills, levels)):
                raise ValueError("fill quantity exceeds its level capacity")
        position = sum(ask_fills, Fraction(0)) - sum(bid_fills, Fraction(0))
        cash = sum((f * level.price for f, level in zip(ask_fills, self.asks)), Fraction(0))
        cash -= sum((f * level.price for f, level in zip(bid_fills, self.bids)), Fraction(0))
        return position, cash

    def canonical_fills(self, position: Number) -> tuple[tuple[Fraction, ...], tuple[Fraction, ...]]:
        """Build the canonical one-sided minimum-cost fill plan for ``position``.

        Sweeps asks greedily for positive positions, bids greedily for negative
        positions, and emits zero fills for a zero position.
        """
        z = as_fraction(position)
        if z > self.max_buy or -z > self.max_sell:
            raise ValueError("portfolio exceeds available book depth")
        ask_fills = [Fraction(0)] * len(self.asks)
        bid_fills = [Fraction(0)] * len(self.bids)
        if z > 0:
            remaining = z
            for k, level in enumerate(self.asks):
                if remaining == 0:
                    break
                take = min(remaining, level.quantity)
                ask_fills[k] = take
                remaining -= take
        elif z < 0:
            remaining = -z
            for k, level in enumerate(self.bids):
                if remaining == 0:
                    break
                take = min(remaining, level.quantity)
                bid_fills[k] = take
                remaining -= take
        return tuple(ask_fills), tuple(bid_fills)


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

    def __post_init__(self) -> None:
        object.__setattr__(self, "payoffs", tuple(self.payoffs))
        if type(self.clique) is not int or self.clique < 0:
            raise ValueError("instrument clique must be a non-negative integer")
        if not isinstance(self.book, OrderBookLadder) or any(not isinstance(p, PayoffInterval) for p in self.payoffs):
            raise TypeError("instrument needs exact payoff intervals and an order book")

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
        self.graph._validate_clique(clique)
        table = self.graph.tables[clique]
        kept = [i for i, row in enumerate(table) if keep(row)]
        tables = list(self.graph.tables)
        tables[clique] = tuple(table[i] for i in kept)
        graph = SemanticFactorGraph(self.graph.alphabet_sizes, self.graph.cliques, tuple(tables))
        instruments = tuple(
            Instrument(x.instrument_id, x.clique, tuple(x.payoffs[i] for i in kept), x.book)
            if x.clique == clique
            else x
            for x in self.instruments
        )
        return ClashMarket(graph, instruments)

    def payoff_box(self, world: World) -> tuple[PayoffInterval, ...]:
        """``I(world)``: one interval per instrument in a globally valid world."""
        if not self.graph.contains(world):
            raise ValueError("payoff evaluation requires a globally admissible world")
        out = []
        for instrument in self.instruments:
            row = self.graph.project(world, instrument.clique)
            local = self.graph.state_index(instrument.clique, row) - self.graph.state_range(instrument.clique)[0]
            out.append(instrument.payoffs[local])
        return tuple(out)

    def adversarial_payoff(self, portfolio: Sequence[Fraction], world: World) -> Fraction:
        """``Pi(w; world)``: longs settle at the low end, shorts at the high end."""
        self._validate_vector(portfolio)
        total = Fraction(0)
        for position, interval in zip(portfolio, self.payoff_box(world)):
            total += position * (interval.lo if position > 0 else interval.hi)
        return total

    def execution_cost(self, portfolio: Sequence[Fraction]) -> Fraction | float:
        """``C(w)``, or ``math.inf`` if some leg exceeds its book."""
        self._validate_vector(portfolio)
        total: Fraction | float = Fraction(0)
        for position, instrument in zip(portfolio, self.instruments):
            total = total + instrument.book.cost(position)
        return total

    def conjugate(self, prices: Sequence[Fraction]) -> Fraction:
        """``C*(p) = sum_i phi_i*(p_i)``."""
        self._validate_vector(prices)
        return sum(
            (instrument.book.conjugate(p) for p, instrument in zip(prices, self.instruments)), Fraction(0)
        )

    def pricing_objective(self, portfolio: Sequence[Fraction]) -> tuple[Fraction, ...]:
        """``Pi(w; .)`` as a clique-additive function on clique states."""
        self._validate_vector(portfolio)
        psi = [Fraction(0)] * self.graph.num_states
        for position, instrument in zip(portfolio, self.instruments):
            if position == 0:
                continue
            base = self.graph.state_range(instrument.clique)[0]
            for local, interval in enumerate(instrument.payoffs):
                psi[base + local] += position * (interval.lo if position > 0 else interval.hi)
        return tuple(psi)

    def canonical_fills(
        self, portfolio: Sequence[Number],
    ) -> tuple[tuple[tuple[Fraction, ...], tuple[Fraction, ...]], ...]:
        """Canonical one-sided minimum-cost fill plan across all instruments."""
        w = tuple(as_fraction(v) for v in portfolio)
        self._validate_vector(w)
        return tuple(instrument.book.canonical_fills(pos) for pos, instrument in zip(w, self.instruments))

    def _validate_vector(self, values: Sequence[Fraction]) -> None:
        if len(values) != len(self.instruments) or any(type(v) is not Fraction for v in values):
            raise ValueError("one exact Fraction is required per instrument")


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
    market: ClashMarket, portfolio: Sequence[Number],
) -> PortfolioCertificate:
    """Price ``portfolio`` against every world in exact arithmetic."""
    return _certify_portfolio(market, portfolio, market.graph.oracle())


def _certify_portfolio(
    market: ClashMarket, portfolio: Sequence[Number], oracle: CliqueAdditiveOracle,
) -> PortfolioCertificate:
    w = tuple(as_fraction(v) for v in portfolio)
    if len(w) != len(market.instruments):
        raise ValueError("one position per instrument")
    worst = oracle.minimize(market.pricing_objective(w))
    if worst.value != market.adversarial_payoff(w, worst.world):
        raise RuntimeError("pricing objective disagrees with the adversarial payoff")
    return PortfolioCertificate(w, market.execution_cost(w), worst.value, worst.world)


@dataclass(frozen=True, slots=True)
class PortfolioBound:
    """Executable fill plan with a certified, possibly conservative payoff bound.

    ``fills`` records the complete per-level ask/bid quantities verified against
    book capacities and actual cash flow. ``feasible_world`` proves that the
    factual model is nonempty. The pricing dual proves the bound over all its
    worlds. Positive surplus certifies an opportunity; nonpositive surplus says
    only that this bound has not certified one.
    """

    portfolio: tuple[Fraction, ...]
    fills: tuple[tuple[tuple[Fraction, ...], tuple[Fraction, ...]], ...]
    execution_cost: Fraction
    feasible_world: World
    pricing: PricingBound | PricedWorld

    @property
    def payoff_lower_bound(self) -> Fraction:
        return self.pricing.value if isinstance(self.pricing, PricedWorld) else self.pricing.lower_bound

    @property
    def surplus(self) -> Fraction:
        return self.payoff_lower_bound - self.execution_cost

    @property
    def is_arbitrage(self) -> bool:
        return self.surplus > 0


def bound_portfolio(
    market: ClashMarket, portfolio: Sequence[Number], *, feasible_world: World,
    max_updates: int = 100, time_limit_seconds: float | None = None,
    warm_start: PricingBound | None = None,
) -> PortfolioBound:
    """Certify a payoff lower bound with a complete one-sided fill plan.

    A supplied global feasibility witness can come from compilation or prior
    exact pricing and is checked against this graph. The operation performs
    no global optimization, including for an uncached objective or graph.
    """
    w = tuple(as_fraction(v) for v in portfolio)
    market._validate_vector(w)
    if not market.graph.contains(feasible_world):
        raise ValueError("a globally admissible feasibility witness is required")
    fills = market.canonical_fills(w)
    cost = Fraction(0)
    for pos, (ask_fills, bid_fills), instrument in zip(w, fills, market.instruments):
        net_pos, leg_cash = instrument.book.evaluate_fills(ask_fills, bid_fills)
        if net_pos != pos:
            raise RuntimeError("canonical fills do not net to target position")
        cost += leg_cash
    pricing = market.graph.lower_bound(
        market.pricing_objective(w), max_updates=max_updates,
        time_limit_seconds=time_limit_seconds, warm_start=warm_start,
    )
    return PortfolioBound(w, fills, cost, tuple(feasible_world), pricing)


def verify_portfolio_bound(market: ClashMarket, certificate: PortfolioBound) -> None:
    """Check the fill plan and the submitted relaxation dual or exact minimum."""
    market._validate_vector(certificate.portfolio)
    if type(certificate.execution_cost) is not Fraction:
        raise ValueError("portfolio bound execution cost must be an exact Fraction")
    if len(certificate.fills) != len(market.instruments):
        raise ValueError("portfolio bound needs one fill vector per instrument")
    cash_flow = Fraction(0)
    for pos, (ask_fills, bid_fills), instrument in zip(certificate.portfolio, certificate.fills, market.instruments):
        net_pos, leg_cash = instrument.book.evaluate_fills(ask_fills, bid_fills)
        if net_pos != pos:
            raise ValueError("portfolio bound fills do not net to its portfolio")
        cash_flow += leg_cash
    if cash_flow != certificate.execution_cost:
        raise ValueError("portfolio bound execution cost differs from actual fill cash flow")
    if market.execution_cost(certificate.portfolio) != certificate.execution_cost:
        raise ValueError("portfolio bound has an incorrect execution cost")
    for ask_fills, bid_fills in certificate.fills:
        if any(f > 0 for f in ask_fills) and any(f > 0 for f in bid_fills):
            raise ValueError("canonical fill plan cannot execute both sides of the same book")
    if not market.graph.contains(certificate.feasible_world):
        raise ValueError("portfolio bound has no valid global feasibility witness")
    objective = market.pricing_objective(certificate.portfolio)
    if isinstance(certificate.pricing, PricedWorld):
        worst = certificate.pricing
        if (type(worst.value) is not Fraction or not market.graph.contains(worst.world)
                or market.graph.settle(objective, worst.world) != worst.value):
            raise ValueError("exact portfolio bound has no valid minimizing witness")
        if market.graph.fresh_oracle().minimize(objective).value != worst.value:
            raise ValueError("exact portfolio bound overstates the global minimum")
    else:
        verify_pricing_bound(market.graph, objective, certificate.pricing)


@dataclass(frozen=True, slots=True)
class DualUpperCertificate:
    """Sparse admissible world-mixture certificate upper-bounding ``V_arb``.

    Each support world ``w_j`` is checked globally against every clique of the
    factor graph, each realization ``y_j`` lies in ``I(w_j)``, and the simplex
    weights ``alpha_j > 0`` sum to ``1``. Hence ``fair_price = sum_j alpha_j y_j``
    lies in ``P_N``, and by weak duality (Thm. 10.5(a)) ``V_arb <= C*(fair_price)``
    with zero global oracle calls required for verification.
    """

    fair_price: tuple[Fraction, ...]
    measure: tuple[tuple[World, Fraction], ...]
    realizations: tuple[tuple[World, tuple[Fraction, ...]], ...]
    upper_bound: Fraction

    @property
    def certifies_no_arbitrage(self) -> bool:
        return self.upper_bound == 0


def _optimal_box_realizations(
    market: ClashMarket, support: Sequence[tuple[World, Fraction]],
) -> tuple[tuple[Fraction, ...], dict[World, tuple[Fraction, ...]]]:
    """Choose exact realizations ``y_w in I(w)`` minimizing ``C*(E[y])`` for fixed weights."""
    n = len(market.instruments)
    boxes = {w: market.payoff_box(w) for w, _ in support}
    fair_price: list[Fraction] = []
    blend: list[Fraction] = []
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
    return tuple(fair_price), realized


def build_dual_upper_certificate(
    market: ClashMarket,
    worlds: Sequence[World],
    weights: Sequence[Number] | None = None,
    *,
    realizations: Mapping[World, Sequence[Number]] | None = None,
    compress: bool = True,
) -> DualUpperCertificate:
    """Construct a verified upper bound ``U(p) = C*(p) >= V_arb`` from candidate worlds.

    If ``weights`` is omitted, solves the small restricted dual master strictly over
    ``worlds`` (zero global oracle calls) to obtain the tightest upper bound supported
    on that pool. If ``realizations`` is omitted, selects optimal within-box payouts.
    """
    unique_worlds: list[World] = []
    seen_worlds: set[World] = set()
    for raw_world in worlds:
        w = tuple(raw_world)
        if not market.graph.contains(w):
            raise ValueError(f"dual upper support world {w} is globally inadmissible")
        if w not in seen_worlds:
            seen_worlds.add(w)
            unique_worlds.append(w)
    if not unique_worlds:
        raise ValueError("dual upper certificate requires at least one admissible world")

    if weights is None:
        if realizations is not None:
            raise ValueError("explicit realizations require explicit weights")
        master, _, rows_of = _init_master(market)
        world_cols = [_add_world(master, market, rows_of, w) for w in unique_worlds]
        solution = master.solve()
        if solution.status is not LPStatus.OPTIMAL:
            raise RuntimeError(f"restricted dual pool LP returned {solution.status.value}")
        support = [(w, solution.x[col]) for w, col in zip(unique_worlds, world_cols) if solution.x[col] > 0]
        fair_price, realized_map = _optimal_box_realizations(market, support)
    else:
        if len(weights) != len(worlds):
            raise ValueError("one weight is required per world")
        agg_weights: dict[World, Fraction] = {}
        for raw_world, raw_w in zip(worlds, weights):
            w = tuple(raw_world)
            wf = as_fraction(raw_w)
            if wf < 0:
                raise ValueError("dual upper weights must be non-negative")
            if wf > 0:
                agg_weights[w] = agg_weights.get(w, Fraction(0)) + wf
        if sum(agg_weights.values(), Fraction(0)) != 1:
            raise ValueError("dual upper weights must sum to one")
        support = list(agg_weights.items())
        if realizations is None:
            fair_price, realized_map = _optimal_box_realizations(market, support)
        else:
            n = len(market.instruments)
            realized_map = {}
            price_acc = [Fraction(0)] * n
            for w, mass in support:
                if w not in realizations:
                    raise ValueError(f"missing realization for support world {w}")
                vec = tuple(as_fraction(v) for v in realizations[w])
                market._validate_vector(vec)
                box = market.payoff_box(w)
                for i in range(n):
                    if not (box[i].lo <= vec[i] <= box[i].hi):
                        raise ValueError("realization lies outside its world payoff box")
                    price_acc[i] += mass * vec[i]
                realized_map[w] = vec
            fair_price = tuple(price_acc)

    if compress and len(support) > len(market.instruments) + 1:
        reduced = caratheodory_reduce([realized_map[w] for w, _ in support], [m for _, m in support])
        measure = tuple((support[idx][0], mass) for idx, mass in reduced)
    else:
        measure = tuple(support)
    cert = DualUpperCertificate(
        fair_price=fair_price,
        measure=measure,
        realizations=tuple((w, realized_map[w]) for w, _ in measure),
        upper_bound=market.conjugate(fair_price),
    )
    verify_dual_upper_certificate(market, cert)
    return cert


def verify_dual_upper_certificate(market: ClashMarket, certificate: DualUpperCertificate) -> None:
    """Independently verify ``p in P_N`` and ``U = C*(p)`` in exact rationals (0 oracle calls)."""

    def require(condition: bool, message: str) -> None:
        if not condition:
            raise ValueError(f"dual upper certificate rejected: {message}")

    n = len(market.instruments)
    require(bool(certificate.measure), "empty support measure")
    require(type(certificate.upper_bound) is Fraction, "upper bound must be an exact Fraction")
    seen_measure: set[World] = set()
    total = Fraction(0)
    for world, mass in certificate.measure:
        require(world not in seen_measure, "duplicate support world")
        seen_measure.add(world)
        require(type(mass) is Fraction and mass > 0, "measure weights must be positive exact Fractions")
        total += mass
    require(total == 1, "measure weights do not sum to one")
    market._validate_vector(certificate.fair_price)
    realized = dict(certificate.realizations)
    require(len(realized) == len(certificate.realizations), "duplicate realization records")
    require(set(realized) == seen_measure, "realizations must match the measure support")
    price = [Fraction(0)] * n
    for world, mass in certificate.measure:
        require(market.graph.contains(world), "support world is globally inadmissible")
        vec = realized[world]
        market._validate_vector(vec)
        box = market.payoff_box(world)
        for i in range(n):
            require(box[i].lo <= vec[i] <= box[i].hi, "realization outside its payoff box")
            price[i] += mass * vec[i]
    require(tuple(price) == certificate.fair_price, "fair price is not the measure expectation")
    require(market.conjugate(certificate.fair_price) == certificate.upper_bound, "upper bound differs from C*(p)")


@dataclass(frozen=True, slots=True)
class PrimalDualBracket:
    """Simultaneous certified lower and upper bracket ``L <= V_arb <= U``.

    Combines an executable one-sided fill plan + separator-message lower bound
    with a sparse admissible world-mixture upper bound. Supports immediate
    execution (when ``L > exec_threshold``), provable pruning without calling
    the global solver (when ``U <= prune_threshold``), and gap-guided refinement.
    """

    primal: PortfolioBound
    dual: DualUpperCertificate

    @property
    def lower_bound(self) -> Fraction:
        return self.primal.surplus

    @property
    def upper_bound(self) -> Fraction:
        return self.dual.upper_bound

    @property
    def gap(self) -> Fraction:
        return self.upper_bound - self.lower_bound

    @property
    def is_exact(self) -> bool:
        return self.gap == 0

    def decision(
        self,
        *,
        exec_threshold: Number = 0,
        prune_threshold: Number = 0,
    ) -> str:
        """Return ``'executable'``, ``'pruned'``, or ``'refinable'`` from the exact bracket."""
        exec_t = as_fraction(exec_threshold)
        prune_t = as_fraction(prune_threshold)
        if self.lower_bound > exec_t:
            return "executable"
        if self.upper_bound <= prune_t:
            return "pruned"
        return "refinable"


def bracket_portfolio(
    market: ClashMarket,
    portfolio: Sequence[Number],
    *,
    upper_worlds: Sequence[World],
    upper_weights: Sequence[Number] | None = None,
    upper_realizations: Mapping[World, Sequence[Number]] | None = None,
    feasible_world: World | None = None,
    max_updates: int = 100,
    time_limit_seconds: float | None = None,
    warm_start: PricingBound | None = None,
    compress_dual: bool = True,
) -> PrimalDualBracket:
    """Build and verify a simultaneous ``[L, U]`` primal-dual bracket with zero global oracle calls."""
    dual = build_dual_upper_certificate(
        market, upper_worlds, upper_weights, realizations=upper_realizations, compress=compress_dual,
    )
    witness = dual.measure[0][0] if feasible_world is None else tuple(feasible_world)
    primal = bound_portfolio(
        market, portfolio, feasible_world=witness,
        max_updates=max_updates, time_limit_seconds=time_limit_seconds, warm_start=warm_start,
    )
    bracket = PrimalDualBracket(primal, dual)
    verify_primal_dual_bracket(market, bracket)
    return bracket


def verify_primal_dual_bracket(market: ClashMarket, bracket: PrimalDualBracket) -> None:
    """Independently verify both sides of ``L <= V_arb <= U`` against the supplied market."""
    verify_portfolio_bound(market, bracket.primal)
    verify_dual_upper_certificate(market, bracket.dual)
    if bracket.lower_bound > bracket.upper_bound:
        raise ValueError("primal-dual bracket rejected: lower bound exceeds upper bound")


class ActionTier(enum.Enum):
    """Explicit separation between certified arbitrage and risk-budgeted statistical actions."""

    TIER_1_CERTIFIED_ARB = "tier-1-certified-arbitrage"
    TIER_2_RISK_BUDGETED = "tier-2-risk-budgeted"
    INADMISSIBLE = "inadmissible"


@dataclass(frozen=True, slots=True)
class ActionAdmissibility:
    """Funded admissibility classification of a certified candidate portfolio bound."""

    tier: ActionTier
    worst_case_surplus: Fraction
    required_risk_budget: Fraction
    available_risk_budget: Fraction
    expected_net_value: Fraction | None = None

    @property
    def admissible(self) -> bool:
        return self.tier is not ActionTier.INADMISSIBLE


def classify_action(
    bound: PortfolioBound,
    *,
    available_risk_budget: Number,
    expected_net_value: Number | None = None,
) -> ActionAdmissibility:
    """Classify an executable ``PortfolioBound`` under the two-tier funding boundary.

    - ``TIER_1_CERTIFIED_ARB``: ``surplus > 0`` (guaranteed positive profit in every world;
      requires zero risk-budget draw).
    - ``TIER_2_RISK_BUDGETED``: ``surplus <= 0`` but ``-surplus <= available_risk_budget``
      (worst-case loss across all admissible worlds stays inside the hard equity floor;
      never labeled as a guaranteed-profit certificate).
    - ``INADMISSIBLE``: worst-case loss exceeds ``available_risk_budget``.
    """
    budget = as_fraction(available_risk_budget)
    if budget < 0:
        raise ValueError("available risk budget cannot be negative")
    ev = None if expected_net_value is None else as_fraction(expected_net_value)
    surplus = bound.surplus
    if surplus > 0:
        return ActionAdmissibility(ActionTier.TIER_1_CERTIFIED_ARB, surplus, Fraction(0), budget, ev)
    draw = -surplus
    if draw <= budget:
        return ActionAdmissibility(ActionTier.TIER_2_RISK_BUDGETED, surplus, draw, budget, ev)
    return ActionAdmissibility(ActionTier.INADMISSIBLE, surplus, draw, budget, ev)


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
    most ``n + 1`` worlds by the solver's compression step. A larger feasible
    support remains a valid optimality certificate.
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

    def to_dual_upper(self) -> DualUpperCertificate:
        """Extract the optimal dual witness as a standalone ``DualUpperCertificate``."""
        return DualUpperCertificate(
            fair_price=self.fair_price,
            measure=self.measure,
            realizations=self.realizations,
            upper_bound=self.dual_value,
        )

    def to_primal_dual_bracket(self, market: ClashMarket) -> PrimalDualBracket:
        """Preserve the exact fallback value, using the relaxation proof if it attains it."""
        primal = bound_portfolio(market, self.portfolio, feasible_world=self.primal.worst_world)
        if primal.payoff_lower_bound < self.primal.payoff_lower_bound:
            primal = replace(primal, pricing=PricedWorld(self.primal.worst_world, self.primal.payoff_lower_bound))
        return PrimalDualBracket(primal, self.to_dual_upper())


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
    if len(points) != len(weights):
        raise ValueError("one weight is required per point")
    dimension = len(points[0]) if points else 0
    if any(len(point) != dimension or any(type(v) is not Fraction for v in point) for point in points):
        raise ValueError("points must be exact vectors of the same dimension")
    if any(type(w) is not Fraction or w < 0 for w in weights):
        raise ValueError("weights must be non-negative exact Fractions")
    active = [(i, w) for i, w in enumerate(weights) if w > 0]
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


def _init_master(
    market: ClashMarket,
) -> tuple[IncrementalRationalLP, list[tuple[int, str, int]], dict[int, list[tuple[int, str]]]]:
    """The fixed rows of the restricted Fenchel dual and their book levels.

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
    columns: list[dict[int, Fraction]] = []
    cost: list[Fraction] = []
    rhs = [one]
    for r, (i, side, k) in enumerate(levels, start=1):
        book = market.instruments[i].book
        level = book.asks[k] if side == "ask" else book.bids[k]
        columns.append({r: one})
        cost.append(level.quantity)
        columns.append({r: -one})
        cost.append(Fraction(0))
        rhs.append(-level.price if side == "ask" else level.price)
    return IncrementalRationalLP(1 + len(levels), rhs, columns, cost), levels, rows_of


def _add_world(
    master: IncrementalRationalLP, market: ClashMarket,
    rows_of: dict[int, list[tuple[int, str]]], world: World,
) -> int:
    entries = {0: Fraction(1)}
    for i, interval in enumerate(market.payoff_box(world)):
        for row, side in rows_of.get(i, ()):
            value = -interval.lo if side == "ask" else interval.hi
            if value:
                entries[row] = value
    return master.add_column(entries, Fraction(0))


def solve_clash(
    market: ClashMarket,
    *,
    initial_worlds: Iterable[World] = (),
) -> ClashCertificate:
    """Compute ``V_arb`` exactly with its primal and dual witnesses."""
    started = time.perf_counter()
    oracle = market.graph.oracle()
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
    master, levels, rows_of = _init_master(market)
    world_columns = [_add_world(master, market, rows_of, world) for world in worlds]
    lp_seconds, routes, solves = 0.0, [], 0
    while True:
        solution = master.solve()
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
        executions = [instrument.book.evaluate_fills(asks[i], bids[i]) for i, instrument in enumerate(market.instruments)]
        portfolio = tuple(position for position, _ in executions)
        actual_cash = sum((cash for _, cash in executions), Fraction(0))
        primal = _certify_portfolio(market, portfolio, oracle)
        if actual_cash != primal.execution_cost:
            raise RuntimeError("optimal master fills do not attain their portfolio's acquisition cost")
        if primal.surplus == solution.objective:
            break
        if primal.surplus > solution.objective or primal.worst_world in worlds:
            raise RuntimeError("restricted master is not an upper bound on the certified surplus")
        worlds.append(primal.worst_world)
        world_columns.append(_add_world(master, market, rows_of, primal.worst_world))

    # Dual witness.  E[y_lo] and E[y_hi] come from the master's measure; the fair
    # price of each instrument is the point of [E[y_lo], E[y_hi]] nearest its spread.
    support = [(w, solution.x[j]) for w, j in zip(worlds, world_columns) if solution.x[j] > 0]
    fair_price, realized = _optimal_box_realizations(market, support)
    reduced = caratheodory_reduce([realized[w] for w, _ in support], [m for _, m in support])
    measure = tuple((support[j][0], mass) for j, mass in reduced)
    canonical_fills = market.canonical_fills(portfolio)
    certificate = ClashCertificate(
        primal=primal,
        fills=canonical_fills,
        fair_price=fair_price,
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
    _check_algebraic_invariants(market, certificate)
    return replace(certificate, telemetry=replace(certificate.telemetry, total_seconds=time.perf_counter() - started))


def _check_algebraic_invariants(market: ClashMarket, certificate: ClashCertificate) -> None:
    """Check the submitted fills, global support, and exact primal-dual equality."""

    def require(condition: bool, message: str) -> None:
        if not condition:
            raise ValueError(f"clash certificate rejected: {message}")

    n = len(market.instruments)
    market._validate_vector(certificate.portfolio)
    require(all(type(v) is Fraction for v in (
        certificate.primal.payoff_lower_bound, certificate.primal.execution_cost, certificate.dual_value,
    )), "certificate values must be exact Fractions")
    require(market.graph.contains(certificate.primal.worst_world), "worst world is globally inadmissible")
    require(market.adversarial_payoff(certificate.portfolio, certificate.primal.worst_world)
            == certificate.primal.payoff_lower_bound, "worst world does not attain its claimed payoff")
    require(certificate.surplus >= 0, "negative surplus")
    require(len(certificate.fills) == n, "one fill vector is required per instrument")
    cash_flow = Fraction(0)
    for i, instrument in enumerate(market.instruments):
        ask_fills, bid_fills = certificate.fills[i]
        position, cash = instrument.book.evaluate_fills(ask_fills, bid_fills)
        require(position == certificate.portfolio[i], "fills do not net to the position")
        cash_flow += cash
    require(cash_flow == certificate.primal.execution_cost, "execution cost differs from actual fill cash flow")
    for ask_fills, bid_fills in certificate.fills:
        require(
            not (any(f > 0 for f in ask_fills) and any(f > 0 for f in bid_fills)),
            "canonical fill plan cannot execute both sides of the same book",
        )
    require(all(type(mass) is Fraction and mass > 0 for _, mass in certificate.measure),
            "measure weights must be positive exact Fractions")
    total = sum((mass for _, mass in certificate.measure), Fraction(0))
    require(total == 1, "measure is not a probability")
    market._validate_vector(certificate.fair_price)
    realized = dict(certificate.realizations)
    require(len(realized) == len(certificate.realizations), "duplicate realization records")
    require(set(realized) == {w for w, _ in certificate.measure}, "realizations must match the measure's support")
    price = [Fraction(0)] * n
    for world, mass in certificate.measure:
        require(market.graph.contains(world), "support world is globally inadmissible")
        market._validate_vector(realized[world])
        box = market.payoff_box(world)
        for i in range(n):
            require(box[i].lo <= realized[world][i] <= box[i].hi, "realization outside its payoff box")
            price[i] += mass * realized[world][i]
    require(tuple(price) == certificate.fair_price, "fair price is not the measure's expectation")
    require(market.conjugate(certificate.fair_price) == certificate.dual_value, "dual value")
    require(certificate.dual_value == certificate.surplus, "duality gap is not zero")


def verify_certificate(market: ClashMarket, certificate: ClashCertificate) -> None:
    """Independently re-derive the exact optimum from this immutable market.

    Fresh pricing state is constructed internally. Support size is an output
    compression choice, not a condition of mathematical validity.
    """
    _check_algebraic_invariants(market, certificate)
    fresh = _certify_portfolio(market, certificate.portfolio, market.graph.fresh_oracle())
    if fresh.payoff_lower_bound != certificate.primal.payoff_lower_bound:
        raise ValueError("clash certificate rejected: global payoff lower bound")
    if fresh.execution_cost != certificate.primal.execution_cost:
        raise ValueError("clash certificate rejected: minimum acquisition cost")
