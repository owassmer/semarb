"""Recorded cases, written as rows of the ontology's types.

Each case is something on the desk's record that an earlier form of the schema had no place for.
Here each is rows, and the laws and the meanings of statements give the recorded outcome.

- A request for quote on Polymarket US, from the desk's quote through last look to the cross.
- The top-25 basket under both readings of its joint payout.
- The 17:45 ET fifteen-minute Bitcoin contract, from a payout interval to its determination.

The Kalshi fee with its accumulator across the fills of an order is in
tests/test_ontology_recorded.py, on every recorded fill.
"""

from __future__ import annotations

from fractions import Fraction as F
from functools import reduce

from semarb.ontology import instances, law
from semarb.ontology.instances import (
    MEMBER, OPERATOR, Rows, T, USD, clock, interest, listed, occurrence, order_book, party, protocol, role, state, step,
)
from semarb.ontology.knowledge import constraint_admits_at, flows_to, grounded, proposition_holds, stratum_of
from semarb.ontology.types import (
    Act, Basis, Bound, Constraint, Evidence, Exercise, Expr, Force, Instant, Interval, LegalRelation, MarketEvent,
    Mechanism, Conduct, PriorityKey, Proposition, Reading, Record, Relation, Scope, Stamped,
)

R = Relation


def constraint(alternatives, basis, *, passages=(), valid_until=None, instruments=()) -> Constraint:
    return Constraint(
        tuple(alternatives), basis, Evidence(tuple(passages), (), ()), None, valid_until, T(0),
        Scope(tuple(instruments), (), ()),
    )


# --- a request for quote, from quote through last look to the cross ---------------------------------


def request_for_quote():
    """Polymarket US Rule 5.3(n)(ii) to (iv), as the executor's compliance guard records it: a maker
    answers a request with a quote; the requester accepts; the maker has a last look of 30 seconds to
    confirm; the cross follows within 15 seconds; and the quoted size trades whole."""
    rows = Rows()
    v = order_book(rows)
    requester, maker = role("requester"), role("maker")
    rfq = protocol("request-for-quote")
    rows.fact(R.fixedBy, rfq, rows.passage("rulebook@1#5.3(n)", v.rules))
    rows.fact(R.priority, rfq, (PriorityKey.requester,))
    rows.fact(R.atomic, rfq, True)
    quoted, accepted, confirmed, executed, expired, declined = (
        state(name) for name in ("quoted", "accepted-last-look", "confirmed-crossing-timer", "executed", "expired", "declined")
    )
    for s, rests in ((quoted, True), (accepted, False), (confirmed, False), (executed, False), (expired, False), (declined, False)):
        rows.fact(R.rests, s, rests)
    steps = {}
    for name, origin, target, sender, within in (
        ("quote", None, quoted, maker, None), ("accept", quoted, accepted, requester, None),
        ("confirm", accepted, confirmed, maker, F(30)), ("decline", accepted, declined, maker, F(30)),
        ("cross", confirmed, executed, OPERATOR, F(15)), ("lapse", quoted, expired, OPERATOR, None),
    ):
        s = steps[name] = step(f"rfq:{name}")
        rows.fact(R.stepOf, s, rfq)
        rows.fact(R.stepTo, s, target)
        rows.fact(R.sentBy, s, sender)
        if origin is not None:
            rows.fact(R.stepFrom, s, origin)
        if within is not None:
            rows.fact(R.within, s, within)
    rows.at(Mechanism.parties(v.account), "assigned:maker", Stamped(T(0), instances.AgreementEvent.assigned(maker, instances.DESK)))
    m = listed(rows, v, "combination", fee=(instances.Expr.round(
        instances.Rounding.halfEven, F(1, 100), instances.uncertainty_fee(F(3, 100))), ()))
    rows.term(
        m.listing, "combination:quoting", rows.passage("rulebook@1#5.3(n)(ii)", v.rules), OPERATOR, MEMBER,
        LegalRelation.permission, Conduct.trade(m.held, rfq, F(1, 1000), F(1, 100)),
    )
    instances.deposit(rows, v, F(100), T(1))
    return rows, v, m, steps


def test_a_request_for_quote_runs_from_quote_through_last_look_to_the_cross():
    rows, v, m, steps = request_for_quote()
    # The listing admits its instrument under two protocols, each a set of rows: its order book and
    # the request for quote. The step names the protocol. The cross sells 40 of the combination at
    # 23.5 cents, a price on the request-for-quote grid and off the order book's.
    listing = m.listing
    quote = Act.opens(v.account, listing, (), steps["quote"], F(-40), F("0.235"))
    world = rows.world()
    assert {tr.protocol for tr in law.tradings(world, T(5), listing)} == {v.book, protocol("request-for-quote")}
    assert law.admits(world, T(5), quote) is True
    assert law.admits(world, T(5), Act.opens(v.account, listing, (), v.place, F(-40), F("0.235"))) is False

    act = rows.at(Mechanism.desk(), "act:quote", Stamped(T(10), quote))
    mine = interest("quote:1")
    rows.at(Mechanism.venue(listing), "rfq:quoted", Stamped(T(10), MarketEvent.step(mine, steps["quote"], act)))
    rows.at(Mechanism.venue(listing), "rfq:accepted", Stamped(T(100), MarketEvent.step(mine, steps["accept"], None)))
    world = rows.world()
    assert law.state_at(world, T(101), listing, mine) == (state("accepted-last-look"), T(100))

    # Last look: the maker may confirm within 30 seconds of the acceptance, and a second later it may not.
    confirm = Act.sends(mine, listing, steps["confirm"])
    assert law.admits(world, T(130), confirm) is True
    assert law.admits(world, T(131), confirm) is False
    assert law.venue_allows(world, listing, Stamped(T(131), MarketEvent.step(mine, steps["confirm"], None))) is False
    # The requester's step is the requester's: the desk fills the maker's role.
    assert law.admits(world, T(110), Act.sends(mine, listing, steps["accept"])) is False

    sent = rows.at(Mechanism.desk(), "act:confirm", Stamped(T(110), confirm))
    rows.at(Mechanism.venue(listing), "rfq:confirmed", Stamped(T(110), MarketEvent.step(mine, steps["confirm"], sent)))
    world = rows.world()
    # The crossing timer: the venue crosses within 15 seconds of the confirmation.
    assert law.venue_allows(world, listing, Stamped(T(125), MarketEvent.step(mine, steps["cross"], None))) is True
    assert law.venue_allows(world, listing, Stamped(T(126), MarketEvent.step(mine, steps["cross"], None))) is False

    rows.at(Mechanism.venue(listing), "rfq:crossed", Stamped(T(120), MarketEvent.step(mine, steps["cross"], None)))
    trade = rows.at(Mechanism.venue(listing), "rfq:trade", Stamped(T(120), MarketEvent.trade(F("0.235"), F(40))))
    world = rows.world()
    # The quoted size trades whole: the protocol is atomic.
    whole = Stamped(T(120), MarketEvent.fill(trade, mine, F(-40), False))
    part = Stamped(T(120), MarketEvent.fill(trade, mine, F(-15), False))
    assert law.venue_allows(world, listing, whole) is True
    assert law.venue_allows(world, listing, part) is False
    rows.at(Mechanism.venue(listing), "rfq:fill", whole)
    due = law.dues(rows.world(), T(200), v.account)
    by_term = {p.performs: p.amount for p in due}
    assert by_term[m.consideration] == F("9.4") and by_term[m.delivery] == F(-40)
    assert by_term[m.fee] == -instances.F("0.22")  # 0.03 x 40 x 0.235 x 0.765 = 0.21573, to the cent


# --- the top-25 basket under both readings ----------------------------------------------------------


def at_most(count: int, of: int):
    """The joint completions whose sum is at most a count: one piece, one expression."""
    total = reduce(Expr.add, (Expr.input(i) for i in range(of)))
    return ((Expr.add(total, Expr.neg(Expr.const(F(count)))),),)


def test_the_top_25_basket_holds_both_readings_each_on_its_own_basis():
    """The replay priced a short basket of nine college football teams finishing in the top 25 as if
    the basket paid one dollar in aggregate ($12,772.79 of modeled surplus). The captured terms let
    all nine rank, which is a modeled loss of $155.45 at the same books
    (docs/NORTH_STAR_AND_REALITY.md, section 4). The two readings are two constraints on one joint
    image. The cap of one was a hypothesis of the question; the cap of nine is a consequence of the
    terms. The world in which all nine rank is admitted by the second and excluded only by the first."""
    rows = Rows()
    v = order_book(rows)
    teams = [listed(rows, v, f"team-{i}") for i in range(9)]
    for team in teams:
        rows.at(Mechanism.power(team.fix), f"ranked:{team.ticker}", Stamped(T(100), Exercise.fixes(F(1))))
    world = rows.world()
    instruments = tuple(team.instrument for team in teams)
    assert [law.completion(world, T(200), i) for i in instruments] == [F(1)] * 9

    one = Proposition.jointImage(instruments, at_most(1, 9))
    nine = Proposition.jointImage(instruments, at_most(9, 9))
    assumed = constraint([one], Basis.hypothesis(), instruments=instruments)
    read = constraint([nine], Basis.consequence(), passages=[rows.passage("rulebook@1#team-0:settlement", v.rules)], instruments=instruments)
    assert proposition_holds(world, T(200), nine) and not proposition_holds(world, T(200), one)
    assert constraint_admits_at(world, read, T(200)) and not constraint_admits_at(world, assumed, T(200))
    # Before any team is ranked, both speak of a completion still to come, and neither excludes the world.
    assert constraint_admits_at(world, assumed, T(50)) and constraint_admits_at(world, read, T(50))
    # A hypothesis of a question stays in its question: it is a premise of no consequence.
    assert not flows_to(stratum_of(assumed.basis), stratum_of(read.basis))
    # A reading that leaves both open holds both, and admits the world either admits.
    either = constraint([one, nine], Basis.consequence(), instruments=instruments)
    assert constraint_admits_at(world, either, T(200))


# --- the 17:45 ET Bitcoin contract, from an interval to its determination ---------------------------


def test_the_bitcoin_contract_goes_from_a_payout_interval_to_its_determination():
    """Three open-book observations priced the contract with a cash interval of $0 to $1. The
    venue's settlement fixed No, which pays $0, and reached the desk 11.94 seconds after the venue
    stamped it; the publisher stamped the replacement 65 ms after receipt
    (docs/NORTH_STAR_AND_REALITY.md, section 4)."""
    rows = Rows()
    v = order_book(rows)
    rows.clock("venue-us", "utc", 10**6)
    rows.clock("desk-ms", "utc", 1000)
    m = listed(rows, v, "btc-1745")
    instances.deposit(rows, v, F(100), T(1))
    order = instances.place(rows, v, m, 1, F(8), F("0.40"), T(10))
    instances.fill(rows, m, order, 1, F("0.40"), F(8), False, T(11))
    rows.post_dues(v.account, T(20))

    settled = Instant(clock("venue-us"), 900 * 10**6)
    interval = constraint(
        [Proposition.amount(Reading.completion(m.instrument), Bound.within(Interval(F(0), F(1))))],
        Basis.declaration(Force.constitutive), passages=[rows.passage("rulebook@1#btc-1745:settlement", v.rules)],
        instruments=[m.instrument],
    )
    world = rows.world()
    # While the market is open the contract has no completion yet, and the interval is all the terms state.
    assert law.completion(world, T(500), m.instrument) is None
    assert constraint_admits_at(world, interval, T(500))
    assert law.read(world, T(500), Reading.balance(v.account, m.held)) == F(8)

    rows.at(Mechanism.power(m.fix), "settled:btc-1745", Stamped(settled, Exercise.fixes(F(0))))
    received = Instant(clock("desk-ms"), 911_940)
    record = Record(instances.EXCHANGE, "ws/market_lifecycle", settled, Instant(clock("monotonic"), 77), received, Instant(clock("desk-ms"), 912_005))
    rows.at(Mechanism.arrival(instances.EXCHANGE), "sha256:settlement", record)
    world = rows.world()
    # The determination is one fact of the venue's; its record reached the desk 11.94 seconds later.
    venue_at, desk_at = law.on_scale(world, record.source_instant), law.on_scale(world, record.received_wall)
    assert venue_at[0] == desk_at[0] and desk_at[1] - venue_at[1] == F("11.94")
    assert law.on_scale(world, record.available)[1] - desk_at[1] == F(65, 1000)
    assert law.log_at(world, Instant(clock("desk-ms"), 912_004), Mechanism.arrival(instances.EXCHANGE)) == []
    assert len(law.log_at(world, record.available, Mechanism.arrival(instances.EXCHANGE))) == 1

    after = T(1000)
    assert law.determined_at(world, after, m.fix) == F(0) and law.completion(world, after, m.instrument) == F(0)
    assert constraint_admits_at(world, interval, after)
    exact = constraint([Proposition.amount(Reading.completion(m.instrument), Bound.exactly(F(0)))], Basis.record(Force.constitutive))
    assert constraint_admits_at(world, exact, after)
    refuted = constraint([Proposition.amount(Reading.completion(m.instrument), Bound.exactly(F(1)))], Basis.hypothesis())
    assert not constraint_admits_at(world, refuted, after)
    # What the terms provide on the determination: no cash, and the eight contracts redeemed.
    due = [p for p in law.dues(world, after, v.account) if p.cause == occurrence("settled:btc-1745")]
    assert {(p.performs, p.amount) for p in due} == {(m.settle, F(0)), (m.redeem, F(-8))}


def test_a_constraint_about_a_term_rests_on_the_passage_that_states_it():
    rows = Rows()
    v = order_book(rows)
    m = listed(rows, v, "A")
    world = rows.world()
    stated = Proposition.fact(instances.Fact(R.content, m.fee, world.stated.value(R.content, m.fee)))
    cited = constraint([stated], Basis.declaration(Force.constitutive), passages=[world.stated.value(R.statedAt, m.fee)])
    uncited = constraint([stated], Basis.declaration(Force.constitutive), passages=[world.stated.value(R.statedAt, m.trade)])
    assert proposition_holds(world, T(5), stated)
    assert grounded(world, cited) and not grounded(world, uncited)
    assert party("exchange") == world.stated.value(R.issuer, v.rulebook)
