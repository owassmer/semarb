"""Terms on record as rows, and the worlds on which Lean and Python are held to one another.

A row is a fact of what is stated or an occurrence of what happened, in the types
lean/SemArb/Ontology.lean declares. `Rows` gathers them. The terms a venue has published are
written here once, each with the source it was read from, and each world of `vectors` is built
from them: `lean/tools/export_schema.py` writes every world out as Lean terms, Lean evaluates the
laws on it, and tests/test_ontology_schema.py holds semarb/ontology/law.py to what Lean computed.
"""

from __future__ import annotations

from fractions import Fraction as F
from types import SimpleNamespace

from semarb.ontology import law
from semarb.ontology.types import (
    Act,
    AgreementEvent,
    AssetKind,
    Cause,
    Conduct,
    Exercise,
    ExerciseInput,
    Expr,
    FillInput,
    Input,
    Instant,
    Kind,
    LegalRelation,
    MarketEvent,
    Mechanism,
    Name,
    PartyKind,
    Posting,
    PriorityKey,
    RailEvent,
    Reading,
    Record,
    Relation,
    Rounding,
    SourceEvent,
    Stamped,
    StepInput,
    TermContent,
)
from semarb.ontology.world import Fact, World

R = Relation


def _namer(kind: Kind):
    return lambda text: Name(kind, text)


(party, source, version, passage, agreement, role, term, quantity, asset, clock, protocol, state, step, interest,
 occurrence) = (_namer(kind) for kind in Kind)

UTC = clock("utc")


def T(seconds: int) -> Instant:
    """An instant on the clock that counts whole seconds of UTC."""
    return Instant(UTC, seconds)


# --- expressions ------------------------------------------------------------------------------


def const(value) -> Expr.const:
    return Expr.const(F(value))


def minus(a, b):
    return Expr.add(a, Expr.neg(b))


def own(input_):
    return Expr.input(Input.own(input_))


def carried(slot: int):
    return Expr.input(Input.carried(slot))


ZERO, ONE = const(0), const(1)
NET = Expr.input(Input.net())
QUANTITY, PRICE, MAKER, BUYS = own(FillInput.quantity), own(FillInput.price), own(FillInput.maker), own(FillInput.buys)


def when_buying(buys, bought, sold):
    return Expr.ifLe(ONE, buys, bought, sold)


def when_taking(taking, standing):
    return Expr.ifLe(MAKER, ZERO, taking, standing)


# --- terms on record ----------------------------------------------------------------------------


def uncertainty_fee(coefficient: F):
    """`coefficient × quantity × price × (1 − price)`: the fee model both venues publish."""
    return Expr.mul(const(coefficient), Expr.mul(QUANTITY, Expr.mul(PRICE, minus(ONE, PRICE))))


def consideration():
    """What a fill costs: the buyer pays the price on each unit, and the seller is paid it."""
    return when_buying(BUYS, Expr.mul(PRICE, QUANTITY), Expr.neg(Expr.mul(PRICE, QUANTITY)))


def delivery():
    """What a fill delivers: the buyer receives the quantity of the instrument, and the seller gives it."""
    return when_buying(BUYS, QUANTITY, Expr.neg(QUANTITY))


def kalshi_trade_fee(taker: F, maker: F):
    """A Kalshi trade fee: the series' model fee for a fill that took or stood, rounded up to $0.000001.

    Source: https://docs.kalshi.com/getting_started/fee_rounding, read 2026-12-06, and the fee
    schedule of 7 July 2026, which sets the fee type and multiplier by series.
    """
    return Expr.round(Rounding.up, F(1, 1_000_000), when_taking(uncertainty_fee(taker), uncertainty_fee(maker)))


def kalshi_rounding_fee(precision: F):
    """A Kalshi rounding fee with its rebate, for an account of a balance precision.

    Source: https://docs.kalshi.com/getting_started/fee_rounding, read 2026-12-06. The balance
    changes by the fill's signed revenue less the trade fee, rounded down to the account's
    precision, and the difference is the rounding fee. Rounding fees accumulate over the fills of
    an order and are rebated in whole units of the precision, a rebate being at most the fill's
    own trade fee and rounding fee. A direct member's precision is $0.0001, and an account carried
    by an intermediary has $0.01. The term reads what the account's other terms post on the fill:
    the revenue less the trade fee.
    """
    revenue = when_buying(BUYS, Expr.neg(Expr.mul(PRICE, QUANTITY)), Expr.mul(PRICE, QUANTITY))
    trade_fee = minus(revenue, NET)
    rounding = minus(NET, Expr.round(Rounding.down, precision, NET))
    accumulated = Expr.add(carried(0), rounding)
    gross = Expr.add(trade_fee, rounding)
    rebate = Expr.least(Expr.round(Rounding.down, precision, accumulated), Expr.round(Rounding.down, precision, gross))
    return minus(rounding, rebate), (minus(accumulated, rebate),)


def pmus_fee_as_published(coefficient: F):
    """A Polymarket US taker fee on a straight trade, as the venue's fee page states it.

    Source: https://docs.polymarket.us/fees, "Standard Fee Rules", read 2026-12-06. Each fill is
    charged its fee rounded to the nearest cent, a half going to the even cent, reduced so that the
    total charged over the order's fills is at most the cumulative exact fee rounded the same way.
    A fill in which the order was standing is charged by the maker schedule.

    Measured on the desk's own activity history of 3 and 4 December 2026 (1,258 fills, 244 of them
    taking, tests/fixtures/exchange_truth): at the coefficient 0.0695 this term gives what the
    venue collected on 1,255 fills. On each of the other three the venue collected one cent more
    than the fill's own rounded fee, with the order's total equal to its cumulative exact fee
    rounded. Charging every fill the rounded cumulative fee less what was collected before gives
    those three and differs on five other fills (.agents/tools/pmus_fee_sequence.py). The keeper's
    own rule is open.
    """
    cent = F(1, 100)
    exact = uncertainty_fee(coefficient)
    rounded = Expr.round(Rounding.halfEven, cent, exact)
    ceiling = minus(Expr.round(Rounding.halfEven, cent, Expr.add(carried(0), exact)), carried(1))
    charge = Expr.least(rounded, ceiling)
    return when_taking(charge, ZERO), (
        when_taking(Expr.add(carried(0), exact), carried(0)), when_taking(Expr.add(carried(1), charge), carried(1)),
    )


def unit_settlement(held: Name, power: Name):
    """A contract that pays the value fixed under a power on each unit held."""
    return Expr.mul(Expr.input(Input.balance(held)), Expr.input(Input.determined(power)))


def standalone_need(cash: Name):
    """An admission rule that checks an order's standalone need against free cash.

    A buy needs its quantity at its limit price, and a sell needs its quantity at one less the
    limit, with the position's relief left out. This is the form `PrefillAdmission` names. Free
    cash is the balance less the encumbrance on it.
    """
    quantity_, limit_, buys_ = own(StepInput.quantity), own(StepInput.limit), own(StepInput.buys)
    need = when_buying(buys_, Expr.mul(quantity_, limit_), Expr.mul(quantity_, minus(ONE, limit_)))
    free = minus(Expr.input(Input.balance(cash)), Expr.input(Input.encumbrance(cash)))
    return need, minus(need, free)


# --- rows ---------------------------------------------------------------------------------------


class Rows:
    """The rows of one world: the facts stated and the occurrences that happened, in order."""

    def __init__(self) -> None:
        self.facts: list[Fact] = []
        self.occurrences: list[tuple[object, Name, object]] = []
        self.terms: dict[Name, list[Name]] = {}
        self._issuers: set[Name] = set()

    def fact(self, relation: Relation, subject: Name, value) -> Name:
        self.facts.append(Fact(relation, subject, value))
        return subject

    def at(self, mechanism, name: str, entry) -> Name:
        self.occurrences.append((mechanism, occurrence(name), entry))
        return occurrence(name)

    def clock(self, name: str, scale: str, per_second: int) -> Name:
        self.fact(R.scale, clock(name), clock(scale))
        return self.fact(R.perSecond, clock(name), per_second)

    def issue(self, name: str, issuer: Name, edition: str, when: Instant, *, effective=None, supersedes=()) -> tuple[Name, Name]:
        if source(name) not in self._issuers:
            self.fact(R.issuer, source(name), issuer)
            self._issuers.add(source(name))
        self.at(
            Mechanism.issuer(source(name)), f"issued:{edition}",
            Stamped(when, SourceEvent.issued(version(edition), effective, tuple(supersedes))),
        )
        return source(name), version(edition)

    def passage(self, name: str, edition: Name) -> Name:
        return self.fact(R.passageOf, passage(name), edition)

    def term(self, of: Name, name: str, where: Name, bound: Name, holder: Name, relation: LegalRelation, conduct) -> Name:
        t = term(name)
        self.fact(R.statedAt, t, where)
        self.fact(R.bound, t, bound)
        self.fact(R.holder, t, holder)
        self.fact(R.content, t, TermContent(relation, conduct))
        self.terms.setdefault(of, []).append(t)
        return t

    def begin(self, a: Name, sources, fills, when: Instant) -> Name:
        self.terms.setdefault(a, [])
        self.at(Mechanism.parties(a), f"began:{a.name}", Stamped(when, AgreementEvent.began(tuple(sources), tuple(fills))))
        return a

    def all_facts(self) -> list[Fact]:
        return [*self.facts, *(Fact(R.terms, a, tuple(terms)) for a, terms in self.terms.items())]

    def world(self) -> World:
        return World.start(self.all_facts()).after_all(self.occurrences)

    def post_dues(self, account: Name, now: Instant) -> None:
        """Have the keeper post what is due and still to post, each posting at its cause's instant."""
        missing, _ = law.unposted(self.world(), now, account)
        instants = {name: law.written_at(entry) for _, name, entry in self.occurrences}
        for index, posting in enumerate(missing):
            when = instants[posting.cause] if posting.cause is not None else now
            cause = posting.cause.name if posting.cause is not None else "clock"
            self.at(Mechanism.keeper(account), f"post:{account.name}:{cause}:{posting.performs.name}:{index}", Stamped(when, posting))

    def vector(self, name: str, queries: list) -> dict:
        return dict(name=name, facts=self.all_facts(), occurrences=list(self.occurrences), queries=queries)


USD = asset("usd")
DESK, EXCHANGE, CLEARING = party("desk"), party("exchange"), party("clearing")
KEEPER, OWNER, MEMBER, HOLDER = role("keeper"), role("owner"), role("member"), role("holder")
TRADER = role("trader")
OPERATOR, CLEARER, OBLIGOR, DETERMINER = role("operator"), role("clearer"), role("obligor"), role("determiner")


def order_book(
    rows: Rows, *, taker: F = F(7, 100), maker: F = F(0), precision: F | None = F(1, 10_000), keeper_kind=None,
    lock: bool = False, operator: Name = EXCHANGE, clearing: Name = CLEARING, since: Instant = T(0), prefix: str = "",
) -> SimpleNamespace:
    """A venue of the order-book form: an exchange, a clearing house that keeps the desk's account,
    a pool with an admission rule on an order's standalone need, and the fee terms of a direct member.

    `prefix` names the venue in every row, `since` is the instant its sources were issued and its
    agreements began, and `precision` is the account's balance precision, where it has one.
    """
    v = SimpleNamespace(operator=operator, clearing=clearing, since=since, prefix=prefix)
    EXCHANGE, CLEARING = operator, clearing
    rows.clock("utc", "utc", 1)
    rows.clock("utc-ms", "utc", 1000)
    rows.clock("monotonic", "monotonic", 1_000_000_000)
    rows.fact(R.assetKind, USD, AssetKind.currency("USD"))
    for p in (DESK, EXCHANGE):
        rows.fact(R.partyKind, p, PartyKind.legalPerson())
    rows.fact(R.partyKind, CLEARING, keeper_kind or PartyKind.legalPerson())
    T = lambda _zero: since
    rows = _Prefixed(rows, prefix)
    v.rulebook, v.rules = rows.issue("rulebook", EXCHANGE, "rulebook@1", T(0))
    v.fee_schedule, v.fees = rows.issue("fee-schedule", EXCHANGE, "fee-schedule@1", T(0))
    v.membership, v.member_terms = rows.issue("member-agreement", CLEARING, "member-agreement@1", T(0))
    v.taker, v.maker, v.precision = taker, maker, precision

    v.book = protocol(f"{prefix}order-book")
    rows.fact(R.fixedBy, v.book, rows.passage("rulebook@1#order-book", v.rules))
    rows.fact(R.priority, v.book, (PriorityKey.price, PriorityKey.time))
    rows.fact(R.atomic, v.book, False)
    v.open, v.done = state(f"{prefix}open"), state(f"{prefix}done")
    rows.fact(R.rests, v.open, True)
    rows.fact(R.rests, v.done, False)
    v.place, v.cancel, v.finish = step(f"{prefix}place"), step(f"{prefix}cancel"), step(f"{prefix}finish")
    for s, origin, target, sender in ((v.place, None, v.open, TRADER), (v.cancel, v.open, v.done, TRADER), (v.finish, v.open, v.done, OPERATOR)):
        rows.fact(R.stepOf, s, v.book)
        rows.fact(R.stepTo, s, target)
        rows.fact(R.sentBy, s, sender)
        if origin is not None:
            rows.fact(R.stepFrom, s, origin)

    v.pool = rows.begin(agreement(f"{prefix}pool"), [v.membership], [(CLEARER, CLEARING)], T(0))
    need, shortfall = standalone_need(USD)
    v.admission = rows.term(
        v.pool, "pool:admission", rows.passage("member-agreement@1#admission", v.member_terms),
        CLEARER, MEMBER, LegalRelation.power, Conduct.accept(v.place, shortfall),
    )
    v.maintenance = rows.term(
        v.pool, "pool:maintenance", rows.passage("member-agreement@1#maintenance", v.member_terms),
        MEMBER, CLEARER, LegalRelation.duty,
        Conduct.hold(minus(Expr.input(Input.encumbrance(USD)), Expr.input(Input.balance(USD)))),
    )
    if lock:
        remaining, limit_, buys_ = own(StepInput.remaining), own(StepInput.limit), own(StepInput.buys)
        at_risk = when_buying(buys_, Expr.mul(remaining, limit_), Expr.mul(remaining, minus(ONE, limit_)))
        v.lock = rows.term(
            v.pool, "pool:lock", rows.passage("member-agreement@1#lock", v.member_terms),
            MEMBER, CLEARER, LegalRelation.duty, Conduct.pay(Cause.step(v.place), USD, True, Expr.neg(need), ()),
        )
        v.release = rows.term(
            v.pool, "pool:release", rows.passage("member-agreement@1#release", v.member_terms),
            MEMBER, CLEARER, LegalRelation.duty, Conduct.pay(Cause.step(v.cancel), USD, True, at_risk, ()),
        )

    v.account = rows.begin(
        agreement(f"{prefix}account"), [v.membership],
        [(KEEPER, CLEARING), (OWNER, DESK), (MEMBER, DESK), (HOLDER, DESK), (TRADER, DESK)], T(0),
    )
    v.keep = rows.term(
        v.account, "account:keep", rows.passage("member-agreement@1#account", v.member_terms),
        KEEPER, OWNER, LegalRelation.duty, Conduct.keep(v.pool),
    )
    if precision is not None:
        amount, carries = kalshi_rounding_fee(precision)
        v.rounding = rows.term(
            v.account, "account:rounding", rows.passage("member-agreement@1#rounding", v.member_terms),
            MEMBER, CLEARER, LegalRelation.duty, Conduct.pay(Cause.fill(), USD, False, amount, carries),
        )
    v.adjust = rows.term(
        v.account, "account:adjust", rows.passage("member-agreement@1#adjust", v.member_terms),
        KEEPER, OWNER, LegalRelation.power, Conduct.pay(Cause.fill(), USD, False, ZERO, ()),
    )
    return v


class _Prefixed:
    """Rows whose sources, editions, passages and terms are named under a venue's prefix."""

    def __init__(self, rows: Rows, prefix: str) -> None:
        self._rows, self._prefix = rows, prefix

    def __getattr__(self, name: str):
        return getattr(self._rows, name)

    def issue(self, name: str, issuer: Name, edition: str, when: Instant, **more):
        return self._rows.issue(f"{self._prefix}{name}", issuer, f"{self._prefix}{edition}", when, **more)

    def passage(self, name: str, edition: Name) -> Name:
        return self._rows.passage(f"{self._prefix}{name}", edition)

    def term(self, of: Name, name: str, *rest) -> Name:
        return self._rows.term(of, f"{self._prefix}{name}", *rest)


def listed(
    rows: Rows, v: SimpleNamespace, ticker: str, *, fee=None, fee_passages=None,
    tick: F = F(1, 100), minimum: F = F(1, 100),
) -> SimpleNamespace:
    """An instrument and its listing on the venue: the contract, the admission to trading, and what a fill posts.

    `fee` is the listing's fee on a fill, as an amount and what it carries. It defaults to the
    venue's trade fee at its taker and maker coefficients.
    """
    m = SimpleNamespace(ticker=ticker)
    prefix, EXCHANGE, CLEARING = v.prefix, v.operator, v.clearing
    T = lambda _zero: v.since
    fee_amount, fee_carries = fee if fee is not None else (kalshi_trade_fee(v.taker, v.maker), ())
    m.instrument, m.listing = agreement(f"{prefix}contract:{ticker}"), agreement(f"{prefix}listing:{ticker}")
    m.held = rows.fact(R.assetKind, asset(f"{prefix}holding:{ticker}"), AssetKind.instrument(m.instrument))
    m.outcome = quantity(f"{prefix}outcome:{ticker}")
    rows = _Prefixed(rows, prefix)
    rows.begin(m.instrument, [v.rulebook], [(OBLIGOR, CLEARING), (DETERMINER, EXCHANGE)], T(0))
    m.fix = rows.term(
        m.instrument, f"{ticker}:determination", rows.passage(f"rulebook@1#{ticker}:determination", v.rules),
        DETERMINER, HOLDER, LegalRelation.power, Conduct.fix(m.outcome),
    )
    m.settle = rows.term(
        m.instrument, f"{ticker}:settlement", rows.passage(f"rulebook@1#{ticker}:settlement", v.rules),
        OBLIGOR, HOLDER, LegalRelation.duty,
        Conduct.pay(Cause.determination(m.fix), USD, False, unit_settlement(m.held, m.fix), ()),
    )
    m.redeem = rows.term(
        m.instrument, f"{ticker}:redemption", rows.passage(f"rulebook@1#{ticker}:redemption", v.rules),
        HOLDER, OBLIGOR, LegalRelation.duty,
        Conduct.pay(Cause.determination(m.fix), m.held, False, Expr.input(Input.balance(m.held)), ()),
    )
    rows.begin(m.listing, [v.rulebook, v.fee_schedule], [(OPERATOR, EXCHANGE), (CLEARER, CLEARING)], T(0))
    m.trade = rows.term(
        m.listing, f"{ticker}:trading", rows.passage(f"rulebook@1#{ticker}:trading", v.rules),
        OPERATOR, MEMBER, LegalRelation.permission, Conduct.trade(m.held, v.book, tick, minimum),
    )
    m.halt = rows.term(
        m.listing, f"{ticker}:halt", rows.passage(f"rulebook@1#{ticker}:halt", v.rules),
        OPERATOR, MEMBER, LegalRelation.power, Conduct.halt(m.listing),
    )
    m.bust = rows.term(
        m.listing, f"{ticker}:bust", rows.passage(f"rulebook@1#{ticker}:bust", v.rules),
        OPERATOR, MEMBER, LegalRelation.power, Conduct.bust(m.listing),
    )
    m.consideration = rows.term(
        m.listing, f"{ticker}:consideration", rows.passage(f"rulebook@1#{ticker}:consideration", v.rules),
        MEMBER, CLEARER, LegalRelation.duty, Conduct.pay(Cause.fill(), USD, False, consideration(), ()),
    )
    m.delivery = rows.term(
        m.listing, f"{ticker}:delivery", rows.passage(f"rulebook@1#{ticker}:delivery", v.rules),
        CLEARER, MEMBER, LegalRelation.duty, Conduct.pay(Cause.fill(), m.held, False, delivery(), ()),
    )
    for edition, where in (fee_passages or (("fee-schedule@1", v.fees),)):
        m.fee = rows.term(
            m.listing, f"{ticker}:fee:{edition}", rows.passage(f"{edition}#{ticker}", where),
            MEMBER, OPERATOR, LegalRelation.duty, Conduct.pay(Cause.fill(), USD, False, fee_amount, fee_carries),
        )
    return m


def deposit(rows: Rows, v: SimpleNamespace, amount: F, when: Instant, name: str = "deposit") -> None:
    """Cash the keeper credits at its own discretion: a posting under its power to pay."""
    rows.at(Mechanism.keeper(v.account), name, Stamped(when, Posting(USD, amount, False, v.adjust, None)))


def place(rows: Rows, v: SimpleNamespace, m: SimpleNamespace, n: int, quantity_: F, limit: F, when: Instant) -> Name:
    """The desk opens an order and the venue acknowledges it."""
    act = rows.at(Mechanism.desk(), f"act:{n}", Stamped(when, Act.opens(v.account, m.listing, (), v.place, quantity_, limit)))
    rows.at(Mechanism.venue(m.listing), f"ack:{n}", Stamped(when, MarketEvent.step(interest(f"order:{n}"), v.place, act)))
    return interest(f"order:{n}")


def fill(rows: Rows, m: SimpleNamespace, order: Name, n: int, price: F, quantity_: F, maker: bool, when: Instant) -> Name:
    """The venue matches a trade and allocates it to the order."""
    trade = rows.at(Mechanism.venue(m.listing), f"trade:{n}", Stamped(when, MarketEvent.trade(price, abs(quantity_))))
    rows.at(Mechanism.venue(m.listing), f"fill:{n}", Stamped(when, MarketEvent.fill(trade, order, quantity_, maker)))
    return trade


# --- the worlds -----------------------------------------------------------------------------------


def direct_member() -> tuple[Rows, SimpleNamespace, SimpleNamespace]:
    """An order of 10.37 bought at 52 cents in two fills, by a direct member."""
    rows = Rows()
    v = order_book(rows)
    m = listed(rows, v, "A")
    deposit(rows, v, F(100), T(1))
    order = place(rows, v, m, 1, F("10.37"), F("0.52"), T(10))
    fill(rows, m, order, 1, F("0.52"), F(10), False, T(11))
    fill(rows, m, order, 2, F("0.52"), F("0.37"), False, Instant(clock("utc-ms"), 12_500))
    return rows, v, m


def _q(value: F | None) -> str | None:
    return None if value is None else f"{value.numerator}/{value.denominator}"


def answer(vector: dict, query: tuple):
    """What the Python laws give for one query of a vector's world, in the form Lean prints its own answer."""
    w = World.start(vector["facts"]).after_all(vector["occurrences"])
    kind, *arguments = query
    if kind == "dues":
        due = law.dues(w, *arguments)
        return None if due is None else [
            [p.asset.name, _q(p.amount), p.encumbers, p.performs.name, None if p.cause is None else p.cause.name] for p in due
        ]
    if kind == "admits":
        return law.admits(w, *arguments)
    if kind == "holds":
        return law.holds(w, *arguments)
    if kind == "read":
        return _q(law.read(w, *arguments))
    if kind == "filled_twice":
        return _q(law.read(w.after_all(vector["occurrences"]), *arguments))
    if kind == "terms":
        terms = law.terms_in_force(w, *arguments)
        return None if terms is None else [t.name for t in terms]
    if kind == "keeping":
        k = law.keeping(w, *arguments)
        return None if k is None else [k.pool.name, None if k.keeper is None else k.keeper.name, k.holder.name]
    if kind == "state":
        at = law.state_at(w, *arguments)
        if at is None:
            return None
        return [None if at[0] is None else at[0].name, None if at[1] is None else [at[1].clock.name, at[1].tick]]
    if kind == "venue_allows":
        return law.venue_allows(w, *arguments)
    if kind == "rail_allows":
        return law.rail_allows(w, *arguments)
    if kind == "may_adjust":
        return law.may_adjust(w, *arguments)
    if kind == "force":
        force = law.force_of(w, *arguments)
        return None if force is None else force.name
    if kind == "not_after":
        return law.not_after(w, *arguments)
    raise ValueError(f"no query named {kind!r}")


def vectors() -> dict:
    """The expressions and the worlds on which Lean and Python are held to one another."""
    worlds = []

    # 1. The cash law on two fills of one order, the tie-out, and an occurrence arriving twice.
    rows, v, m = direct_member()
    filled = Reading.filled(m.listing, interest("order:1"))
    worlds.append(rows.vector("two fills of a direct member's order", [
        ("dues", T(20), v.account), ("dues", T(11), v.account), ("terms", T(20), m.listing),
        ("keeping", T(20), v.account), ("read", T(20), filled), ("filled_twice", T(20), filled),
        ("state", T(20), m.listing, interest("order:1")), ("holds", T(20), v.account),
        ("read", T(20), Reading.balance(v.account, USD)),
    ]))

    # 2. The same history with the keeper's postings: balances, a value fixed, and the settlement due.
    rows, v, m = direct_member()
    rows.post_dues(v.account, T(20))
    rows.at(Mechanism.power(m.fix), "fixed:A", Stamped(T(100), Exercise.fixes(F(1))))
    worlds.append(rows.vector("posted, then settled at one", [
        ("dues", T(200), v.account), ("read", T(50), Reading.balance(v.account, USD)),
        ("read", T(50), Reading.balance(v.account, m.held)), ("read", T(50), Reading.completion(m.instrument)),
        ("read", T(200), Reading.completion(m.instrument)), ("read", T(200), Reading.determined(m.fix)),
        ("holds", T(50), v.account),
    ]))

    # 3. A fee schedule superseded between the two fills: the second fill is charged by the new one.
    rows = Rows()
    v = order_book(rows)
    _, fees2 = rows.issue("fee-schedule", EXCHANGE, "fee-schedule@2", T(11), effective=T(12), supersedes=[v.fees])
    v2 = SimpleNamespace(**{**vars(v), "taker": F(14, 100)})
    m = listed(rows, v, "A")
    rows.term(
        m.listing, "A:fee:fee-schedule@2", rows.passage("fee-schedule@2#A", fees2), MEMBER, OPERATOR,
        LegalRelation.duty, Conduct.pay(Cause.fill(), USD, False, kalshi_trade_fee(v2.taker, v2.maker), ()),
    )
    order = place(rows, v, m, 1, F("10.37"), F("0.52"), T(10))
    fill(rows, m, order, 1, F("0.52"), F(10), False, T(11))
    fill(rows, m, order, 2, F("0.52"), F("0.37"), False, T(13))
    worlds.append(rows.vector("a fee schedule superseded between two fills", [
        ("dues", T(20), v.account), ("terms", T(11), m.listing), ("terms", T(13), m.listing),
    ]))

    # 4. Admission through a history: the pool locks an order's need, so what the desk may do next
    #    depends on what has happened.
    rows = Rows()
    v = order_book(rows, lock=True)
    m = listed(rows, v, "A")
    deposit(rows, v, F(10), T(1))
    second = Act.opens(v.account, m.listing, (), v.place, F(10), F("0.60"))
    order = place(rows, v, m, 1, F(10), F("0.60"), T(10))
    rows.post_dues(v.account, T(10))
    cancel = rows.at(Mechanism.desk(), "act:cancel", Stamped(T(20), Act.sends(order, m.listing, v.cancel)))
    rows.at(Mechanism.venue(m.listing), "ack:cancel", Stamped(T(20), MarketEvent.step(order, v.cancel, cancel)))
    rows.post_dues(v.account, T(20))
    worlds.append(rows.vector("admission before, during and after a resting order", [
        ("admits", T(5), second), ("admits", T(15), second), ("admits", T(25), second),
        ("admits", T(15), Act.sends(order, m.listing, v.cancel)), ("admits", T(25), Act.sends(order, m.listing, v.cancel)),
        ("admits", T(5), Act.opens(v.account, m.listing, (), v.place, F(100), F("0.45"))),
        ("admits", T(5), Act.opens(v.account, m.listing, (), v.place, F(10), F("0.455"))),
        ("admits", T(5), Act.opens(v.account, m.listing, (), v.cancel, F(10), F("0.45"))),
        ("read", T(15), Reading.encumbrance(v.account, USD)), ("read", T(25), Reading.encumbrance(v.account, USD)),
        ("dues", T(25), v.account), ("holds", T(15), v.account),
        ("state", T(15), m.listing, order), ("state", T(25), m.listing, order),
    ]))

    # 5. What a venue may write: price priority, a fill within the order, a halt, and a bust.
    rows, v, m = direct_member()
    rows.at(Mechanism.venue(m.listing), "level:1", Stamped(T(30), MarketEvent.level(F("0.50"), F(40))))
    rows.at(Mechanism.venue(m.listing), "level:2", Stamped(T(30), MarketEvent.level(F("0.53"), F(-25))))
    rows.at(Mechanism.venue(m.listing), "level:3", Stamped(T(31), MarketEvent.level(F("0.51"), F(5))))
    resting = place(rows, v, m, 2, F(-3), F("0.53"), T(32))
    at_best = rows.at(Mechanism.venue(m.listing), "trade:at-best", Stamped(T(35), MarketEvent.trade(F("0.53"), F(1))))
    through = rows.at(Mechanism.venue(m.listing), "trade:through", Stamped(T(35), MarketEvent.trade(F("0.50"), F(1))))
    rows.at(Mechanism.power(m.halt), "halt:1", Stamped(T(60), Exercise.halts()))
    rows.at(Mechanism.power(m.halt), "halt:2", Stamped(T(70), Exercise.resumes()))
    rows.at(Mechanism.power(m.bust), "bust:1", Stamped(T(80), Exercise.busts(occurrence("trade:2"))))
    order = interest("order:1")
    worlds.append(rows.vector("what a venue may write", [
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.fill(at_best, resting, F(-1), True))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.fill(through, resting, F(-1), True))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.fill(at_best, resting, F(-4), True))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.fill(occurrence("trade:1"), order, F(1), True))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.fill(occurrence("trade:9"), resting, F(-1), True))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.fill(at_best, interest("order:9"), F(-1), True))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.trade(F("0.40"), F(1)))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.step(resting, v.cancel, None))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.step(resting, v.place, None))),
        ("venue_allows", m.listing, Stamped(T(40), MarketEvent.step(resting, step("of-another-protocol"), None))),
        ("admits", T(50), Act.opens(v.account, m.listing, (), step("of-another-protocol"), F(1), F("0.50"))),
        ("admits", T(65), Act.opens(v.account, m.listing, (), v.place, F(1), F("0.50"))),
        ("admits", T(75), Act.opens(v.account, m.listing, (), v.place, F(1), F("0.50"))),
        ("dues", T(90), v.account), ("dues", T(75), v.account),
    ]))

    # 6. A customer of an intermediary: the listing's fee binds the member, and the customer pays
    #    what its own agreement provides.
    rows = Rows()
    v = order_book(rows)
    fcm = rows.fact(R.partyKind, party("intermediary"), PartyKind.legalPerson())
    carrying = rows.begin(agreement("membership"), [v.membership], [(MEMBER, fcm)], T(0))
    customer = role("customer")
    account = rows.begin(
        agreement("customer-account"), [v.membership],
        [(KEEPER, fcm), (OWNER, DESK), (customer, DESK), (HOLDER, DESK), (TRADER, DESK)], T(0),
    )
    rows.term(
        account, "customer:keep", rows.passage("member-agreement@1#customer-account", v.member_terms),
        KEEPER, OWNER, LegalRelation.duty, Conduct.keep(v.pool),
    )
    credit = rows.term(
        account, "customer:adjust", rows.passage("member-agreement@1#customer-adjust", v.member_terms),
        KEEPER, OWNER, LegalRelation.power, Conduct.pay(Cause.fill(), USD, False, ZERO, ()),
    )
    rows.at(Mechanism.keeper(account), "customer:deposit", Stamped(T(1), Posting(USD, F(50), False, credit, None)))
    rows.term(
        account, "customer:consideration", rows.passage("member-agreement@1#customer-consideration", v.member_terms),
        customer, KEEPER, LegalRelation.duty, Conduct.pay(Cause.fill(), USD, False, consideration(), ()),
    )
    rows.term(
        account, "customer:commission", rows.passage("member-agreement@1#commission", v.member_terms),
        customer, KEEPER, LegalRelation.duty,
        Conduct.pay(Cause.fill(), USD, False, Expr.round(Rounding.up, F(1, 100), Expr.mul(const("0.01"), QUANTITY)), ()),
    )
    m = listed(rows, v, "A")
    rows.term(
        account, "customer:delivery", rows.passage("member-agreement@1#customer-delivery", v.member_terms),
        KEEPER, customer, LegalRelation.duty, Conduct.pay(Cause.fill(), m.held, False, delivery(), ()),
    )
    act = rows.at(Mechanism.desk(), "act:1", Stamped(T(10), Act.opens(account, m.listing, (carrying,), v.place, F(10), F("0.52"))))
    rows.at(Mechanism.venue(m.listing), "ack:1", Stamped(T(10), MarketEvent.step(interest("order:1"), v.place, act)))
    fill(rows, m, interest("order:1"), 1, F("0.52"), F(10), False, T(11))
    worlds.append(rows.vector("a customer of an intermediary", [
        ("dues", T(20), account), ("keeping", T(20), account),
        ("admits", T(5), Act.opens(account, m.listing, (carrying,), v.place, F(10), F("0.52"))),
        ("admits", T(5), Act.opens(account, m.listing, (carrying,), v.place, F(100), F("0.52"))),
        ("read", T(20), Reading.filled(m.listing, interest("order:1"))),
    ]))

    # 7. Force, discretion, and clocks on another scale.
    rows, v, m = direct_member()
    received = lambda origin: Record(origin, "rest", None, Instant(clock("monotonic"), 5), T(30), T(30))
    rows.at(Mechanism.arrival(CLEARING), "sha256:balance", received(CLEARING))
    worlds.append(rows.vector("force, discretion and clocks", [
        ("force", T(40), received(CLEARING), Mechanism.keeper(v.account)),
        ("force", T(40), received(party("vendor")), Mechanism.keeper(v.account)),
        ("force", T(40), received(EXCHANGE), Mechanism.venue(m.listing)),
        ("force", T(40), received(EXCHANGE), Mechanism.issuer(v.fee_schedule)),
        ("force", T(40), received(EXCHANGE), Mechanism.desk()),
        ("may_adjust", T(40), v.account, v.adjust), ("may_adjust", T(40), v.account, v.rounding),
        ("not_after", T(40), Instant(clock("utc-ms"), 40_000)), ("not_after", Instant(clock("utc-ms"), 40_001), T(40)),
        ("not_after", T(40), Instant(clock("monotonic"), 5)), ("dues", Instant(clock("monotonic"), 5), v.account),
        ("read", Instant(clock("utc-ms"), 11_999), Reading.filled(m.listing, interest("order:1"))),
    ]))

    # 8. A keeper that is a mechanism posts what its source fixes: its powers to pay give it no discretion.
    rows = Rows()
    v = order_book(rows, keeper_kind=PartyKind.mechanism(source("ledger-program")))
    worlds.append(rows.vector("a keeper that is a mechanism", [("may_adjust", T(40), v.account, v.adjust)]))

    # 9. A rail between two accounts of one party, with a timer on its settlement.
    rows = Rows()
    v = order_book(rows)
    bank = rows.fact(R.partyKind, party("bank"), PartyKind.legalPerson())
    network = rows.fact(R.partyKind, party("network"), PartyKind.mechanism(source("network-program")))
    rail_source, rail_terms = rows.issue("rail-terms", bank, "rail-terms@1", T(0))
    sender, receiver, carrier = role("sender"), role("receiver"), role("carrier")
    moving = protocol("transfer")
    rows.fact(R.fixedBy, moving, rows.passage("rail-terms@1#protocol", rail_terms))
    in_transit, settled = state("in-transit"), state("settled")
    rows.fact(R.rests, in_transit, True)
    rows.fact(R.rests, settled, False)
    send, settle = step("send"), step("settle")
    for s, origin, target, who in ((send, None, in_transit, sender), (settle, in_transit, settled, carrier)):
        rows.fact(R.stepOf, s, moving)
        rows.fact(R.stepTo, s, target)
        rows.fact(R.sentBy, s, who)
        if origin is not None:
            rows.fact(R.stepFrom, s, origin)
    rows.fact(R.within, settle, F(3600))
    origin_account = rows.begin(agreement("bank-account"), [rail_source], [(KEEPER, bank), (OWNER, DESK), (sender, DESK)], T(0))
    rows.term(
        origin_account, "bank:keep", rows.passage("rail-terms@1#account", rail_terms), KEEPER, OWNER,
        LegalRelation.duty, Conduct.keep(v.pool),
    )
    adjust = rows.term(
        origin_account, "bank:adjust", rows.passage("rail-terms@1#adjust", rail_terms), KEEPER, OWNER,
        LegalRelation.power, Conduct.pay(Cause.fill(), USD, False, ZERO, ()),
    )
    destination = v.account
    rows.at(Mechanism.parties(v.account), "assigned:receiver", Stamped(T(0), AgreementEvent.assigned(receiver, DESK)))
    rail = rows.begin(agreement("rail"), [rail_source], [(carrier, network)], T(0))
    amount_ = own(StepInput.quantity)
    rows.term(rail, "rail:move", rows.passage("rail-terms@1#move", rail_terms), carrier, sender, LegalRelation.duty, Conduct.move(USD, moving))
    rows.term(rail, "rail:debit", rows.passage("rail-terms@1#debit", rail_terms), sender, carrier, LegalRelation.duty, Conduct.pay(Cause.step(send), USD, False, amount_, ()))
    rows.term(rail, "rail:fee", rows.passage("rail-terms@1#fee", rail_terms), sender, carrier, LegalRelation.duty, Conduct.pay(Cause.step(send), USD, False, const("0.25"), ()))
    rows.term(rail, "rail:credit", rows.passage("rail-terms@1#credit", rail_terms), carrier, receiver, LegalRelation.duty, Conduct.pay(Cause.step(settle), USD, False, amount_, ()))
    free = minus(Expr.input(Input.balance(USD)), Expr.input(Input.encumbrance(USD)))
    rows.term(
        v.pool, "pool:withdrawal", rows.passage("member-agreement@1#withdrawal", v.member_terms), CLEARER, MEMBER,
        LegalRelation.power, Conduct.accept(send, minus(amount_, free)),
    )
    rows.at(Mechanism.keeper(origin_account), "bank:opening", Stamped(T(1), Posting(USD, F(50), False, adjust, None)))
    moved = Act.transfers(rail, origin_account, destination, send, USD, F(5))
    act = rows.at(Mechanism.desk(), "act:send", Stamped(T(10), moved))
    transfer = interest("transfer:1")
    rows.at(Mechanism.rail(rail), "rail:sent", Stamped(T(10), RailEvent(transfer, send, act)))
    rows.at(Mechanism.rail(rail), "rail:settled", Stamped(T(32), RailEvent(transfer, settle, None)))
    late = interest("transfer:2")
    act2 = rows.at(Mechanism.desk(), "act:send2", Stamped(T(10), Act.transfers(rail, origin_account, destination, send, USD, F(1))))
    rows.at(Mechanism.rail(rail), "rail:sent2", Stamped(T(10), RailEvent(late, send, act2)))
    worlds.append(rows.vector("a rail between two accounts of one party", [
        ("dues", T(20), origin_account), ("dues", T(40), origin_account), ("dues", T(20), destination),
        ("dues", T(40), destination), ("admits", T(5), moved),
        ("admits", T(5), Act.transfers(rail, origin_account, destination, send, USD, F(500))),
        ("admits", T(5), Act.transfers(rail, origin_account, destination, send, asset("eur"), F(5))),
        ("rail_allows", rail, Stamped(T(20), RailEvent(transfer, settle, None))),
        ("rail_allows", rail, Stamped(T(4000), RailEvent(transfer, settle, None))),
        ("rail_allows", rail, Stamped(T(20), RailEvent(transfer, send, None))),
        ("rail_allows", rail, Stamped(T(3000), RailEvent(late, settle, None))),
        ("rail_allows", rail, Stamped(T(4000), RailEvent(late, settle, None))),
    ]))

    # 10. Carry on a clock, and the holder's own exercise.
    rows = Rows()
    v = order_book(rows)
    rows.clock("utc-day", "utc", 1)
    rows.term(
        v.account, "account:carry", rows.passage("member-agreement@1#carry", v.member_terms), KEEPER, OWNER,
        LegalRelation.duty,
        Conduct.pay(Cause.tick(clock("utc"), 86_400), USD, False, Expr.round(Rounding.down, F(1, 10_000), Expr.mul(const(F(35, 365_000)), Expr.input(Input.balance(USD)))), ()),
    )
    m = listed(rows, v, "A")
    rows.term(
        m.instrument, "A:exercise", rows.passage("rulebook@1#A:exercise", v.rules), OBLIGOR, HOLDER, LegalRelation.duty,
        Conduct.pay(Cause.exercise(), USD, False, Expr.mul(own(ExerciseInput.quantity), const("0.25")), ()),
    )
    deposit(rows, v, F(1000), T(100))
    exercised = Act.exercises(v.account, m.instrument, F(4))
    rows.at(Mechanism.desk(), "act:exercise", Stamped(T(90_000), exercised))
    worlds.append(rows.vector("carry on a clock, and an exercise", [
        ("dues", T(86_399), v.account), ("dues", T(86_400), v.account), ("dues", T(200_000), v.account),
        ("admits", T(50), exercised), ("admits", T(50), Act.exercises(v.account, m.listing, F(4))),
    ]))

    amounts = [
        (Expr.add(Expr.input(0), Expr.mul(Expr.input(1), Expr.input(2))), [F(1), F("0.5"), F(-3)]),
        (Expr.div(Expr.input(0), Expr.input(1)), [F(1), F(0)]),
        (Expr.div(Expr.input(0), Expr.input(1)), [F(1), F(-4)]),
        (Expr.input(3), [F(1)]),
        (Expr.input(0), [None]),
        (Expr.least(Expr.input(0), Expr.greatest(Expr.input(1), const("0.3"))), [F("0.7"), F("0.1")]),
        (Expr.ifLe(Expr.input(0), Expr.input(1), const(1), Expr.div(const(1), const(0))), [F(1), F(2)]),
        (Expr.ifLe(Expr.input(0), Expr.input(1), const(1), Expr.div(const(1), const(0))), [F(3), F(2)]),
        (Expr.neg(Expr.round(Rounding.down, F(1, 100), Expr.input(0))), [F("-0.125")]),
        (Expr.round(Rounding.up, F(1, 100), Expr.input(0)), [F("-0.125")]),
        (Expr.round(Rounding.halfUp, F(1, 100), Expr.input(0)), [F("0.125")]),
        (Expr.round(Rounding.halfUp, F(1, 100), Expr.input(0)), [F("-0.125")]),
        (Expr.round(Rounding.halfEven, F(1, 100), Expr.input(0)), [F("0.125")]),
        (Expr.round(Rounding.halfEven, F(1, 100), Expr.input(0)), [F("0.135")]),
        (Expr.round(Rounding.halfEven, F(1, 100), Expr.input(0)), [F("-0.125")]),
        (Expr.round(Rounding.halfEven, F(1, 4), Expr.input(0)), [F("0.3751")]),
        (Expr.round(Rounding.up, F(0), Expr.input(0)), [F(1)]),
        (Expr.round(Rounding.down, F(-1, 100), Expr.input(0)), [F(1)]),
        (Expr.round(Rounding.up, F(1, 1_000_000), Expr.mul(const("0.07"), Expr.mul(Expr.input(0), Expr.mul(Expr.input(1), minus(const(1), Expr.input(1)))))), [F(1), F("0.055")]),
    ]
    return dict(amounts=amounts, worlds=worlds)
