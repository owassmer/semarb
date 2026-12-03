"""Gate 3: normative-clash recovery (Thm. 10.5-10.8).

Soundness: no arbitrage is certified for quotes that meet the pre-collapse
polytope P_N, and every certified portfolio is re-priced in every world and at
every extreme dispute payout by enumeration.  Completeness: quotes that miss
P_N are arbitraged with the exact fractional hedge, where the post-V5
evaluation of the same market sees nothing.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction as Fr

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from semarb.core.clash_duality import (
    ClashCertificate,
    ClashMarket,
    Instrument,
    OrderBookLadder,
    PriceLevel,
    caratheodory_reduce,
    certify_portfolio,
    solve_clash,
    verify_certificate,
)
from semarb.core.epistemic import (
    ALL_B3_SUBSETS,
    B3,
    N4,
    V5,
    B3Subset,
    FactualContradiction,
    PayoffInterval,
    Settlement,
    VenueDisputeMap,
    collect,
    default_clause,
    guard,
    payoff_hull,
    q5,
)
from semarb.core.exact_lp import LPStatus, StandardFormLP, solve
from semarb.core.factor_graph import SemanticFactorGraph

from .reference import convex_hull, enumerate_worlds, in_convex_polygon, polygon_area, random_graph

RHO = VenueDisputeMap(B3.F)
CLEAN = Settlement.binary(0, 1)


def book(asks=(), bids=()) -> OrderBookLadder:
    return OrderBookLadder(
        asks=[PriceLevel(p, q) for p, q in asks], bids=[PriceLevel(p, q) for p, q in bids]
    )


# --------------------------------------------------------------------------- #
# The two-venue clash structure of Thm. 10.6, compiled through the N4 algebra
# --------------------------------------------------------------------------- #
#
# Variables: H (the headline event) and X (two unprioritized exceptions in
# venue 2's rulebook both fire).  Venue 1 has no such exceptions.

HEADLINE, EXCEPTIONS = 0, 1


def venue_one_rulebook(row) -> N4:
    return default_clause([], True, N4.top if row[HEADLINE] else N4.bot)


def venue_two_rulebook(row) -> N4:
    fires = bool(row[EXCEPTIONS])
    base = N4.top if row[HEADLINE] else N4.bot
    # Both exceptions agree with each other and still clash: op_norm is not idempotent.
    return default_clause([guard(fires, N4.top), guard(fires, N4.top)], True, base)


def clash_graph(yes_clash: bool = True, no_clash: bool = True) -> SemanticFactorGraph:
    rows = [(0, 0), (1, 0)]  # clean NO, clean YES
    if no_clash:
        rows.append((0, 1))
    if yes_clash:
        rows.append((1, 1))
    return SemanticFactorGraph((2, 2), ((HEADLINE, EXCEPTIONS),), (tuple(rows),))


def two_venue_market(
    book_one: OrderBookLadder,
    book_two: OrderBookLadder,
    dispute: Settlement,
    *,
    yes_clash: bool = True,
    no_clash: bool = True,
) -> ClashMarket:
    graph = clash_graph(yes_clash, no_clash)
    rows = graph.tables[0]
    one = Instrument.from_rulebook("venue-1", 0, [venue_one_rulebook(r) for r in rows], RHO, CLEAN, book_one)
    two = Instrument.from_rulebook("venue-2", 0, [venue_two_rulebook(r) for r in rows], RHO, dispute, book_two)
    return ClashMarket(graph, (one, two))


def post_v5_market(market: ClashMarket) -> ClashMarket:
    """The same market as a post-V5 evaluator sees it.

    Each world's settlement subset is collapsed with ``q5``; the only sound
    payout a ``V5`` value admits is the hull over every subset in its class
    (Prop. 2.2), which sends ``D`` to ``[0, 1]``.
    """

    def enclosure(value: V5, phi: Settlement) -> PayoffInterval:
        members = [payoff_hull(s, phi) for s in ALL_B3_SUBSETS if not s.is_empty and q5(s) is value]
        out = members[0]
        for m in members[1:]:
            out = out.hull(m)
        return out

    rows = market.graph.tables[0]
    rulebooks = (venue_one_rulebook, venue_two_rulebook)
    instruments = []
    for instrument, rulebook in zip(market.instruments, rulebooks):
        payoffs = tuple(
            enclosure(q5(collect(RHO, [rulebook(r)])), Settlement(instrument.payoffs[i]))
            if rulebook(r) is N4.kRule
            else instrument.payoffs[i]
            for i, r in enumerate(rows)
        )
        instruments.append(Instrument(instrument.instrument_id, 0, payoffs, instrument.book))
    return ClashMarket(market.graph, tuple(instruments))


def brute_force_check(market: ClashMarket, certificate: ClashCertificate) -> None:
    """Re-derive both sides of the duality by enumeration."""
    worlds = enumerate_worlds(market.graph)
    w = certificate.portfolio
    # Primal: cash paid now, then the worst settlement over every world and every
    # corner of its payoff box.
    cost = sum(x.book.cost(z) for z, x in zip(w, market.instruments))
    worst = None
    for world in worlds:
        box = market.payoff_box(world)
        for corner in itertools.product(*((i.lo, i.hi) for i in box)):
            payoff = sum(z * y for z, y in zip(w, corner))
            worst = payoff if worst is None or payoff < worst else worst
    assert worst == certificate.primal.payoff_lower_bound
    assert cost == certificate.primal.execution_cost
    assert worst - cost == certificate.surplus >= 0
    # Dual: a point of P_N whose conjugate equals the surplus proves optimality by weak duality.
    assert sum(m for _, m in certificate.measure) == 1
    assert len(certificate.measure) <= len(market.instruments) + 1
    realized = dict(certificate.realizations)
    for i, instrument in enumerate(market.instruments):
        price = sum(m * realized[world][i] for world, m in certificate.measure)
        assert price == certificate.fair_price[i]
        conjugate = sum(l.quantity * max(price - l.price, 0) for l in instrument.book.asks)
        conjugate += sum(l.quantity * max(l.price - price, 0) for l in instrument.book.bids)
        assert conjugate == instrument.book.conjugate(price)
    for world, _ in certificate.measure:
        assert world in worlds
        assert all(i.lo <= y <= i.hi for i, y in zip(market.payoff_box(world), realized[world]))
    assert certificate.dual_value == certificate.surplus and certificate.duality_gap == 0
    if certificate.surplus == 0:
        # Thm. 4.4(1): the fair price sits inside every spread.
        for price, instrument in zip(certificate.fair_price, market.instruments):
            assert not instrument.book.bids or instrument.book.bids[0].price <= price
            assert not instrument.book.asks or price <= instrument.book.asks[0].price


def test_rulebooks_compile_to_the_four_world_types():
    market = two_venue_market(book(), book(), Settlement.binary("1/2", "1/2"))
    rows = market.graph.tables[0]
    assert [venue_one_rulebook(r) for r in rows] == [N4.bot, N4.bot, N4.top, N4.top]
    assert [venue_two_rulebook(r) for r in rows] == [N4.bot, N4.kRule, N4.top, N4.kRule]
    half = PayoffInterval("1/2", "1/2")
    assert [market.payoff_box(w)[1] for w in rows] == [PayoffInterval(0, 0), half, PayoffInterval(1, 1), half]


# --------------------------------------------------------------------------- #
# The gate: 50-cent split
# --------------------------------------------------------------------------- #

HALF = Settlement.binary("1/2", "1/2")


def test_lower_facet_hedge_is_found_sized_and_certified_while_post_v5_holds():
    """``a2 < delta * b1``: sell half a unit of venue 1 per unit of venue 2 bought."""
    book_one = book(asks=[("0.62", 100)], bids=[("0.60", 100)])
    book_two = book(asks=[("0.25", 80), ("0.31", 50)], bids=[("0.24", 70)])
    market = two_venue_market(book_one, book_two, HALF)

    blind = solve_clash(post_v5_market(market))
    assert blind.surplus == 0 and not blind.is_arbitrage  # HOLD
    brute_force_check(post_v5_market(market), blind)

    certificate = solve_clash(market)
    assert certificate.is_arbitrage
    w1, w2 = certificate.portfolio
    assert (w1, w2) == (-40, 80)
    assert w1 / w2 == Fr(-1, 2)  # w = (-0.5, +1) per unit
    assert certificate.primal.execution_cost == -40 * Fr(60, 100) + 80 * Fr(25, 100) == -4
    assert certificate.primal.payoff_lower_bound == 0
    assert certificate.surplus == 80 * (Fr(1, 2) * Fr(60, 100) - Fr(25, 100)) == 4
    # Venue 2's second ask at 0.31 is above delta * b1 = 0.30 and is left alone.
    assert certificate.fills == (((0,), (40,)), ((80, 0), (0,)))
    brute_force_check(market, certificate)
    verify_certificate(market, certificate)


def test_upper_facet_hedge_is_found_sized_and_certified_while_post_v5_holds():
    """``b2 > delta + (1 - delta) * a1``: buy half a unit of venue 1 per unit of venue 2 sold."""
    book_one = book(asks=[("0.40", 100)], bids=[("0.38", 100)])
    book_two = book(asks=[("0.77", 80)], bids=[("0.75", 60), ("0.69", 10)])
    market = two_venue_market(book_one, book_two, HALF)

    blind = solve_clash(post_v5_market(market))
    assert blind.surplus == 0

    certificate = solve_clash(market)
    w1, w2 = certificate.portfolio
    assert (w1, w2) == (30, -60)
    assert w1 / w2 == Fr(-1, 2) and w1 > 0  # w = (+0.5, -1) per unit
    assert certificate.surplus == 60 * (Fr(75, 100) - Fr(1, 2) - Fr(1, 2) * Fr(40, 100)) == 3
    assert certificate.fills == (((30,), (0,)), ((0,), (60, 0)))
    brute_force_check(market, certificate)


quote = st.fractions(min_value=Fr(1, 50), max_value=Fr(49, 50), max_denominator=50)


def test_two_sided_clash_arbitrage_exists_exactly_when_the_spreads_miss_the_polytope():
    """Thm. 10.6(1) as an if-and-only-if over random quotes, depths and dispute bands."""
    rng = random.Random(1006)
    below_count = above_count = neither_count = 0

    def price():
        return Fr(rng.randint(1, 49), 50)

    def depth():
        return Fr(rng.randint(1, 160), 4)

    def draw():
        delta_lo, delta_hi = sorted((price(), price()))
        b1, a1 = sorted((price(), price()))
        b2, a2 = sorted((price(), price()))
        side = "below" if a2 < delta_lo * b1 else "above" if b2 > delta_hi + (1 - delta_hi) * a1 else "neither"
        return side, (delta_lo, delta_hi, b1, a1, b2, a2)

    for case in range(300):
        # Uniform quotes land inside the polytope nine times in ten, so draw until
        # each of the three regions gets a third of the cases.
        wanted = ("below", "above", "neither")[case % 3]
        side, parameters = draw()
        while side != wanted:
            side, parameters = draw()
        delta_lo, delta_hi, b1, a1, b2, a2 = parameters
        qa1, qb1, qa2, qb2 = depth(), depth(), depth(), depth()
        market = two_venue_market(
            book(asks=[(a1, qa1)], bids=[(b1, qb1)]),
            book(asks=[(a2, qa2)], bids=[(b2, qb2)]),
            Settlement.binary(delta_lo, delta_hi),
        )
        certificate = solve_clash(market)
        brute_force_check(market, certificate)
        below = a2 < delta_lo * b1
        above = b2 > delta_hi + (1 - delta_hi) * a1
        assert not (below and above)
        assert certificate.is_arbitrage == (below or above)
        w1, w2 = certificate.portfolio
        if below:
            assert w2 > 0 and w1 == -delta_lo * w2  # w = (-delta_lo, +1) per unit
            assert w2 == min(qa2, qb1 / delta_lo)  # sized by the thinner leg
            assert certificate.surplus == w2 * (delta_lo * b1 - a2)
        if above:
            assert w2 < 0 and w1 == (1 - delta_hi) * -w2  # w = (+(1 - delta_hi), -1) per unit
            assert -w2 == min(qb2, qa1 / (1 - delta_hi))
            assert certificate.surplus == -w2 * (b2 - delta_hi - (1 - delta_hi) * a1)
        # Sandwich of Thm. 10.5(3): post-V5 sees no more, the clean worlds alone no less.
        assert solve_clash(post_v5_market(market)).surplus == 0 <= certificate.surplus
        clean_only = market.restrict(0, lambda row: row[EXCEPTIONS] == 0)
        assert solve_clash(clean_only).surplus >= certificate.surplus
        below_count, above_count, neither_count = below_count + below, above_count + above, neither_count + (not below and not above)
    assert below_count == above_count == neither_count == 100


def polytope_vertices(market: ClashMarket):
    points = []
    for world in enumerate_worlds(market.graph):
        box = market.payoff_box(world)
        points.extend(itertools.product(*((i.lo, i.hi) for i in box)))
    return convex_hull(points)


@settings(max_examples=40, deadline=None)
@given(quote, quote, st.booleans(), st.booleans(), st.data())
def test_no_arbitrage_is_certified_for_quotes_that_contain_a_point_of_the_polytope(
    d0, d1, yes_clash, no_clash, data
):
    """Zero false positives inside P_N, for two-sided, one-sided and clash-free structures."""
    dispute = Settlement.binary(min(d0, d1), max(d0, d1))
    probe = two_venue_market(book(), book(), dispute, yes_clash=yes_clash, no_clash=no_clash)
    vertices = polytope_vertices(probe)
    weights = [data.draw(st.integers(0, 6)) for _ in vertices]
    if sum(weights) == 0:
        weights[0] = 1
    point = [sum(Fr(w, sum(weights)) * v[i] for w, v in zip(weights, vertices)) for i in range(2)]
    books = []
    for coordinate in point:
        down = data.draw(st.fractions(min_value=0, max_value=Fr(1, 10), max_denominator=40))
        up = data.draw(st.fractions(min_value=0, max_value=Fr(1, 10), max_denominator=40))
        books.append(book(asks=[(coordinate + up, 25)], bids=[(coordinate - down, 25)]))
    market = two_venue_market(*books, dispute, yes_clash=yes_clash, no_clash=no_clash)
    certificate = solve_clash(market)
    assert certificate.surplus == 0 and not certificate.is_arbitrage
    brute_force_check(market, certificate)
    assert in_convex_polygon(vertices, certificate.fair_price) or len(vertices) < 3


@pytest.mark.parametrize(
    "yes_clash, no_clash, area",
    [
        (True, True, lambda lo, hi: (1 + hi - lo) / 2),
        (True, False, lambda lo, hi: (1 - lo) / 2),
        (False, True, lambda lo, hi: hi / 2),
    ],
)
def test_polytope_area_and_support_function(yes_clash, no_clash, area):
    """Thm. 10.6 cases (1)-(3) and Lemma 10.4."""
    rng = random.Random(5)
    for lo, hi in [(Fr(1, 2), Fr(1, 2)), (Fr(1, 4), Fr(3, 4)), (Fr(0), Fr(1, 2)), (Fr(1, 3), Fr(1))]:
        dispute = Settlement.binary(lo, hi)
        market = two_venue_market(book(), book(), dispute, yes_clash=yes_clash, no_clash=no_clash)
        vertices = polytope_vertices(market)
        assert polygon_area(vertices) == area(lo, hi)
        post = polytope_vertices(post_v5_market(market))
        assert polygon_area(post) >= polygon_area(vertices)
        assert polygon_area(post) == (1 if yes_clash and no_clash else Fr(1, 2))
        for _ in range(10):
            w = [Fr(rng.randint(-5, 5), rng.randint(1, 3)) for _ in range(2)]
            support = min(w[0] * x + w[1] * y for x, y in vertices)
            assert certify_portfolio(market, w).payoff_lower_bound == support


# --------------------------------------------------------------------------- #
# Corollary 10.7: single-leg sniping after the facts collapse onto the clash
# --------------------------------------------------------------------------- #


def test_single_leg_snipe_after_fact_collapse_while_post_v5_holds():
    dispute = Settlement.binary("0.40", "0.55")
    book_one = book(asks=[("0.62", 100)], bids=[("0.60", 100)])
    cheap = book(asks=[("0.25", 80), ("0.31", 50), ("0.45", 10)], bids=[("0.20", 70)])
    rich = book(asks=[("0.90", 80)], bids=[("0.70", 30), ("0.58", 20), ("0.50", 99)])
    for book_two, position, profit in (
        (cheap, 130, 80 * (Fr(40, 100) - Fr(25, 100)) + 50 * (Fr(40, 100) - Fr(31, 100))),
        (rich, -50, 30 * (Fr(70, 100) - Fr(55, 100)) + 20 * (Fr(58, 100) - Fr(55, 100))),
    ):
        market = two_venue_market(book_one, book_two, dispute)
        collapsed = market.restrict(0, lambda row: row[EXCEPTIONS] == 1)
        rows = collapsed.graph.tables[0]
        subset = collect(RHO, [venue_two_rulebook(r) for r in rows])
        assert subset == B3Subset.of(B3.disp)  # K_rule: a dispute, not an empty world set
        assert payoff_hull(subset, dispute) == PayoffInterval("0.40", "0.55")
        certificate = solve_clash(collapsed)
        assert certificate.portfolio == (0, position)
        assert certificate.surplus == profit > 0
        brute_force_check(collapsed, certificate)
        assert solve_clash(post_v5_market(collapsed)).surplus == 0  # sees [0, 1]: HOLD
    # A quote inside the dispute band is not sniped.
    inside = two_venue_market(book_one, book(asks=[("0.41", 5)], bids=[("0.54", 5)][:0]), dispute)
    assert solve_clash(inside.restrict(0, lambda row: row[EXCEPTIONS] == 1)).surplus == 0


def test_fact_collapse_never_lowers_the_surplus():
    """Thm. 4.4(3)."""
    rng = random.Random(8)
    for _ in range(25):
        market = random_market(rng)
        if len(enumerate_worlds(market.graph)) < 2:
            continue
        before = solve_clash(market).surplus
        clique = rng.randrange(market.graph.num_cliques)
        if len(market.graph.tables[clique]) < 2:
            continue
        banned = rng.choice(market.graph.tables[clique])
        try:
            after = solve_clash(market.restrict(clique, lambda row: row != banned)).surplus
        except FactualContradiction:
            continue
        assert after >= before


def test_no_world_is_k_fact_not_an_arbitrage():
    graph = SemanticFactorGraph((2, 2), ((0, 1), (0, 1)), (((0, 0),), ((1, 1),)))
    unit = (PayoffInterval(1, 1),)
    market = ClashMarket(graph, (Instrument("x", 0, unit, book(asks=[("0.5", 1)])),))
    with pytest.raises(FactualContradiction):
        solve_clash(market)


# --------------------------------------------------------------------------- #
# Order books
# --------------------------------------------------------------------------- #

price = st.fractions(min_value=0, max_value=1, max_denominator=20)
quantity = st.fractions(min_value=0, max_value=9, max_denominator=3)


@st.composite
def ladders(draw):
    mid = draw(price)
    asks = sorted(mid + draw(price) for _ in range(draw(st.integers(0, 3))))
    bids = sorted((mid - draw(price) for _ in range(draw(st.integers(0, 3)))), reverse=True)
    return book(asks=[(p, draw(quantity)) for p in asks], bids=[(p, draw(quantity)) for p in bids])


def cost_by_definition(ladder: OrderBookLadder, z: Fr) -> Fr | None:
    """Def. 4.1 as written: the LP over per-level allocations, bought and sold at once."""
    levels = [(l.price, l.quantity) for l in ladder.asks] + [(-l.price, l.quantity) for l in ladder.bids]
    n = len(levels)
    columns = []
    for j in range(n):  # allocation x_j and its capacity slack
        sign = 1 if j < len(ladder.asks) else -1
        columns.append({0: sign, 1 + j: 1})
    columns += [{1 + j: 1} for j in range(n)]
    costs = [p for p, _ in levels] + [0] * n
    solution = solve(StandardFormLP.build(1 + n, columns, [z] + [q for _, q in levels], costs))
    return None if solution.status is LPStatus.INFEASIBLE else solution.objective


@settings(max_examples=80, deadline=None)
@given(ladders(), st.fractions(min_value=-12, max_value=12, max_denominator=6), price)
def test_cost_is_the_definition_and_conjugate_is_its_fenchel_dual(ladder, z, p):
    assert ladder.cost(0) == 0
    by_definition = cost_by_definition(ladder, z)
    assert ladder.cost(z) == (math.inf if by_definition is None else by_definition)
    # Zero-quantity levels are gone; positive ones, however small, are kept.
    assert all(l.quantity > 0 for l in ladder.asks + ladder.bids)
    # phi*(p) = sup_z (z p - phi(z)); phi is piecewise linear, so the sup is at a breakpoint.
    breakpoints, total = [Fr(0)], Fr(0)
    for level in ladder.asks:
        total += level.quantity
        breakpoints.append(total)
    total = Fr(0)
    for level in ladder.bids:
        total += level.quantity
        breakpoints.append(-total)
    assert ladder.conjugate(p) == max(b * p - ladder.cost(b) for b in breakpoints)
    if ladder.cost(z) != math.inf:
        assert z * p - ladder.cost(z) <= ladder.conjugate(p)  # Fenchel-Young
    best_bid = ladder.bids[0].price if ladder.bids else None
    best_ask = ladder.asks[0].price if ladder.asks else None
    inside = (best_bid is None or best_bid <= p) and (best_ask is None or p <= best_ask)
    assert (ladder.conjugate(p) == 0) == inside


def test_book_validation_and_exact_zero_pruning():
    tiny = Fr(1, 10**13)
    ladder = book(asks=[("0.40", 0), ("0.41", tiny), ("0.42", 5)], bids=[("0.39", 0)])
    assert [l.price for l in ladder.asks] == [Fr(41, 100), Fr(42, 100)] and ladder.bids == ()
    assert ladder.cost(tiny) == tiny * Fr(41, 100)
    assert ladder.max_buy == 5 + tiny and ladder.cost(6) == math.inf and ladder.cost(-1) == math.inf
    with pytest.raises(ValueError):
        book(asks=[("0.5", 1)], bids=[("0.6", 1)])  # crossed
    with pytest.raises(ValueError):
        book(asks=[("0.6", 1), ("0.5", 1)])
    with pytest.raises(ValueError):
        PriceLevel("0.5", -1)


def test_a_level_of_1e_minus_13_is_traded_and_counted_exactly():
    tiny = Fr(1, 10**13)
    # Venue 2 offers a sliver at 0.10 and then nothing below the facet at 0.30.
    market = two_venue_market(
        book(asks=[("0.62", 100)], bids=[("0.60", 100)]),
        book(asks=[("0.10", tiny), ("0.35", 50)], bids=[("0.05", 70)]),
        HALF,
    )
    certificate = solve_clash(market)
    assert certificate.portfolio == (-tiny / 2, tiny)
    assert certificate.surplus == tiny * (Fr(30, 100) - Fr(10, 100)) > 0
    brute_force_check(market, certificate)


# --------------------------------------------------------------------------- #
# Random multi-instrument markets on random factor graphs
# --------------------------------------------------------------------------- #


def random_market(rng: random.Random) -> ClashMarket:
    graph = random_graph(rng, max_vars=5)
    instruments = []
    for i in range(rng.randint(1, 4)):
        clique = rng.randrange(graph.num_cliques)
        payoffs = []
        for _ in graph.tables[clique]:
            lo = Fr(rng.randint(0, 4), 4)
            hi = lo if rng.random() < 0.6 else Fr(rng.randint(int(lo * 4), 4), 4)
            payoffs.append(PayoffInterval(lo, hi))
        mid = Fr(rng.randint(2, 18), 20)
        asks, bids, ask, bid = [], [], mid, mid
        for _ in range(rng.randint(0, 3)):
            ask += Fr(rng.randint(0, 3), 40)
            asks.append((ask, Fr(rng.randint(0, 8), 2)))
        for _ in range(rng.randint(0, 3)):
            bid -= Fr(rng.randint(0, 3), 40)
            bids.append((bid, Fr(rng.randint(0, 8), 2)))
        instruments.append(Instrument(f"i{i}", clique, tuple(payoffs), book(asks, bids)))
    return ClashMarket(graph, tuple(instruments))


def primal_value_over_all_worlds(market: ClashMarket) -> Fr:
    """``V_arb`` from the primal LP of section 10.2 over every enumerated world.

    Variables: buys per ask level, sells per bid level, the worst-case payoff
    ``t = t+ - t-``, and one slack per capacity and per world.
    """
    worlds = enumerate_worlds(market.graph)
    levels = []
    for i, x in enumerate(market.instruments):
        levels += [(i, +1, l) for l in x.book.asks] + [(i, -1, l) for l in x.book.bids]
    n, m = len(levels), len(worlds)
    rows = n + m
    columns, cost = [], []
    for j, (i, side, level) in enumerate(levels):
        column = {j: Fr(1)}
        for r, world in enumerate(worlds):
            interval = market.payoff_box(world)[i]
            # t - sum(buys * lo) + sum(sells * hi) + slack = 0
            column[n + r] = -interval.lo if side > 0 else interval.hi
        columns.append(column)
        cost.append(side * level.price)  # minimize cost - t
    columns += [{j: Fr(1)} for j in range(n)]  # capacity slacks
    cost += [Fr(0)] * n
    columns += [{n + r: Fr(1) for r in range(m)}, {n + r: Fr(-1) for r in range(m)}]  # t+, t-
    cost += [Fr(-1), Fr(1)]
    columns += [{n + r: Fr(1)} for r in range(m)]  # world slacks
    cost += [Fr(0)] * m
    rhs = [level.quantity for _, _, level in levels] + [Fr(0)] * m
    solution = solve(StandardFormLP.build(rows, columns, rhs, cost))
    assert solution.status is LPStatus.OPTIMAL
    return -solution.objective


def test_column_generation_matches_the_primal_lp_over_every_world():
    rng = random.Random(2026)
    arbitrage = flat = 0
    for _ in range(120):
        market = random_market(rng)
        if not enumerate_worlds(market.graph):
            with pytest.raises(FactualContradiction):
                solve_clash(market)
            continue
        certificate = solve_clash(market)
        brute_force_check(market, certificate)
        assert certificate.surplus == primal_value_over_all_worlds(market)
        arbitrage += certificate.is_arbitrage
        flat += not certificate.is_arbitrage
    assert arbitrage > 15 and flat > 15, (arbitrage, flat)


def test_complementary_slackness_of_the_fills():
    """Thm. 4.4(2): asks below the fair price are swept, asks above it untouched; bids mirrored."""
    rng = random.Random(31)
    strict = 0
    for _ in range(80):
        market = random_market(rng)
        if not enumerate_worlds(market.graph):
            continue
        certificate = solve_clash(market)
        for i, instrument in enumerate(market.instruments):
            # The measure prices instrument i anywhere in [E[y_lo], E[y_hi]].
            low = sum(m * market.payoff_box(w)[i].lo for w, m in certificate.measure)
            high = sum(m * market.payoff_box(w)[i].hi for w, m in certificate.measure)
            ask_fills, bid_fills = certificate.fills[i]
            for fill, level in zip(ask_fills, instrument.book.asks):
                if level.price < low:
                    assert fill == level.quantity
                    strict += 1
                if level.price > low:
                    assert fill == 0
            for fill, level in zip(bid_fills, instrument.book.bids):
                if level.price > high:
                    assert fill == level.quantity
                    strict += 1
                if level.price < high:
                    assert fill == 0
    assert strict > 10


def test_a_forged_certificate_is_rejected():
    market = two_venue_market(
        book(asks=[("0.62", 100)], bids=[("0.60", 100)]), book(asks=[("0.25", 80)], bids=[("0.24", 70)]), HALF
    )
    good = solve_clash(market)
    fields = {name: getattr(good, name) for name in good.__dataclass_fields__}
    shifted = tuple(p + Fr(1, 10**14) for p in good.fair_price)
    with pytest.raises(ValueError):
        verify_certificate(market, ClashCertificate(**{**fields, "fair_price": shifted}))
    # A portfolio that is not an arbitrage certifies as exactly that.
    assert not certify_portfolio(market, (1, 1)).is_arbitrage
    assert certify_portfolio(market, (-1000, 0)).execution_cost == math.inf
    assert certify_portfolio(market, good.portfolio).surplus == good.surplus


@settings(max_examples=60, deadline=None)
@given(st.data())
def test_caratheodory_reduction_keeps_the_barycenter_on_at_most_n_plus_one_points(data):
    dimension = data.draw(st.integers(1, 4))
    count = data.draw(st.integers(1, 9))
    coordinate = st.fractions(min_value=-3, max_value=3, max_denominator=5)
    points = [[data.draw(coordinate) for _ in range(dimension)] for _ in range(count)]
    raw = [data.draw(st.integers(0, 6)) for _ in range(count)]
    if sum(raw) == 0:
        raw[0] = 1
    weights = [Fr(r, sum(raw)) for r in raw]
    reduced = caratheodory_reduce(points, weights)
    assert len(reduced) <= dimension + 1
    assert all(w > 0 for _, w in reduced) and sum(w for _, w in reduced) == 1
    for d in range(dimension):
        assert sum(w * points[i][d] for i, w in reduced) == sum(w * p[d] for w, p in zip(weights, points))
