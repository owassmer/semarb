"""The readings and the laws of a world: what its terms provide, and what may happen next.

These are the functions of sections 5 to 8 of lean/SemArb/Ontology.lean, each under its Lean name
in snake case. A function of a world has a value or it has none: `None` where an instant it
compares stands on another scale, where a term it evaluates reads an input that has no value, or
where the rows it needs are still to be stated. tests/test_ontology_schema.py holds every one of
them to what Lean computes on the worlds of `instances.vectors()`.

A function Lean types as an optional optional value (`filler_along`) returns `None` for no value
and a one-element tuple holding the inner value otherwise.
"""

from __future__ import annotations

import math
from collections import Counter
from collections.abc import Callable, Sequence
from fractions import Fraction

from semarb.ontology.amounts import evaluate, reads
from semarb.ontology.types import (
    Act,
    AgreementEvent,
    AssetKind,
    Cause,
    Conduct,
    ExerciseInput,
    Exercise,
    FillFacts,
    FillInput,
    Force,
    Input,
    Instant,
    Keeping,
    LegalRelation,
    MarketEvent,
    Mechanism,
    Name,
    Opened,
    PartyKind,
    Payer,
    Posting,
    PriorityKey,
    Reading,
    Record,
    Relation,
    SourceEvent,
    Standing,
    StepInput,
    Trading,
)
from semarb.ontology.world import World

R = Relation
ZERO, ONE = Fraction(0), Fraction(1)
NET = Input.net()


# --- instants ---------------------------------------------------------------------------------


def on_scale(w: World, i: Instant) -> tuple[Name, Fraction] | None:
    """Where an instant stands: the scale its clock realizes, and the seconds on it."""

    def compute():
        scale = w.stated.value(R.scale, i.clock)
        per = w.stated.value(R.perSecond, i.clock)
        if scale is None or per is None or per == 0:
            return None
        return scale, Fraction(i.tick, per)

    return w.remembered(("on scale", i), compute)


def not_after(w: World, a: Instant, b: Instant) -> bool | None:
    """`a` is at or before `b`. It has a value where their clocks realize one scale."""
    x, y = on_scale(w, a), on_scale(w, b)
    if x is None or y is None or x[0] != y[0]:
        return None
    return x[1] <= y[1]


def tick_on(w: World, clock: Name, i: Instant) -> int | None:
    """The tick of a clock at an instant of its scale: the last tick at or before it."""
    at = on_scale(w, i)
    scale = w.stated.value(R.scale, clock)
    per = w.stated.value(R.perSecond, clock)
    if at is None or scale is None or per is None or at[0] != scale:
        return None
    return math.floor(at[1] * per)


# --- what has been written ----------------------------------------------------------------------


def written_at(entry) -> Instant:
    """The instant an entry was written at. A record's is the instant it became available."""
    return entry.available if isinstance(entry, Record) else entry.instant


def log_at(w: World, now: Instant, mechanism) -> list[tuple[Name, object]] | None:
    """What a mechanism has written at or before an instant, oldest first."""

    def compute():
        out = []
        for name, entry in w.history.log(mechanism):
            by_now = not_after(w, written_at(entry), now)
            if by_now is None:
                return None
            if by_now:
                out.append((name, entry))
        return out

    return w.remembered(("log", mechanism, now), compute)


def standing_at(w: World, now: Instant, a: Name) -> Standing | None:
    """The standing of an agreement at an instant. It has one from when its parties began it."""
    return w.remembered(("standing", now, a), lambda: _standing_at(w, now, a))


def _standing_at(w: World, now: Instant, a: Name) -> Standing | None:
    entries = log_at(w, now, Mechanism.parties(a))
    if entries is None:
        return None
    standing = None
    for _, entry in entries:
        what = entry.what
        if isinstance(what, AgreementEvent.began):
            standing = Standing(what.sources, what.fills, False)
        elif standing is None:
            continue
        elif isinstance(what, AgreementEvent.assigned):
            standing = Standing(standing.sources, ((what.role, what.party), *standing.fills), standing.ended)
        else:
            standing = Standing(standing.sources, standing.fills, True)
    return standing


def version_in_force(w: World, now: Instant, source: Name, version: Name) -> bool | None:
    """A version is in force in a source at an instant."""
    entries = log_at(w, now, Mechanism.issuer(source))
    if entries is None:
        return None
    rows = []
    for _, entry in entries:
        what = entry.what
        if isinstance(what, SourceEvent.issued):
            effective = True
            if what.effective is not None:
                effective = not_after(w, what.effective, now)
                if effective is None:
                    return None
            rows.append((what.version, effective, what.supersedes, False))
        else:
            rows.append((what.version, True, (), True))
    issued = any(v == version and effective and not withdrawn for v, effective, _, withdrawn in rows)
    withdrawn = any(v == version and withdrawn for v, _, _, withdrawn in rows)
    superseded = any(effective and not withdrawn and version in supersedes for _, effective, supersedes, withdrawn in rows)
    return issued and not withdrawn and not superseded


def passage_in_force(w: World, now: Instant, sources: Sequence[Name], passage: Name) -> bool | None:
    """A passage is in force under a list of sources: its version is in force in one of them."""
    version = w.stated.value(R.passageOf, passage)
    if version is None:
        return False
    flags = []
    for source in sources:
        flag = version_in_force(w, now, source, version)
        if flag is None:
            return None
        flags.append(flag)
    return any(flags)


def terms_in_force(w: World, now: Instant, a: Name) -> list[Name] | None:
    """The terms of an agreement in force at an instant."""
    return w.remembered(("terms", now, a), lambda: _terms_in_force(w, now, a))


def _terms_in_force(w: World, now: Instant, a: Name) -> list[Name] | None:
    standing = standing_at(w, now, a)
    if standing is None:
        return None
    if standing.ended:
        return []
    out = []
    for term in w.stated.value(R.terms, a) or ():
        passage = w.stated.value(R.statedAt, term)
        if passage is None:
            continue
        flag = passage_in_force(w, now, standing.sources, passage)
        if flag is None:
            return None
        if flag:
            out.append(term)
    return out


def filler_along(w: World, now: Instant, path: Sequence[Name], role: Name) -> tuple[Name | None] | None:
    """The party that fills a role along a path of agreements: the first of them that fills it."""
    standings = []
    for a in path:
        standing = standing_at(w, now, a)
        if standing is None:
            return None
        standings.append(standing)
    for standing in standings:
        for filled, party in standing.fills:
            if filled == role:
                return (party,)
    return (None,)


def keeping(w: World, now: Instant, account: Name) -> Keeping | None:
    """The keeping of an account at an instant, from its term to record and pay balances."""
    return w.remembered(("keeping", now, account), lambda: _keeping(w, now, account))


def _keeping(w: World, now: Instant, account: Name) -> Keeping | None:
    terms = terms_in_force(w, now, account)
    if terms is None:
        return None
    for term in terms:
        content = w.stated.value(R.content, term)
        bound = w.stated.value(R.bound, term)
        holder = w.stated.value(R.holder, term)
        if content is None or bound is None or holder is None or not isinstance(content.conduct, Conduct.keep):
            continue
        keeper = filler_along(w, now, (account,), bound)
        owner = filler_along(w, now, (account,), holder)
        if keeper is not None and owner is not None and owner[0] is not None:
            return Keeping(content.conduct.pool, keeper[0], owner[0])
    return None


def tradings(w: World, now: Instant, listing: Name) -> list[Trading] | None:
    """What a listing admits to trading at an instant: one for each of its terms to trade in force,
    under a protocol that a passage in force in the listing's sources fixes."""
    standing = standing_at(w, now, listing)
    terms = terms_in_force(w, now, listing)
    if standing is None or terms is None:
        return None
    candidates = []
    for term in terms:
        content = w.stated.value(R.content, term)
        if content is not None and isinstance(content.conduct, Conduct.trade):
            c = content.conduct
            candidates.append(Trading(c.asset, c.protocol, c.tick, c.minimum))
    flags = []
    for candidate in candidates:
        passage = w.stated.value(R.fixedBy, candidate.protocol)
        flag = False if passage is None else passage_in_force(w, now, standing.sources, passage)
        if flag is None:
            return None
        flags.append(flag)
    return [candidate for candidate, flag in zip(candidates, flags) if flag]


def trading(w: World, now: Instant, listing: Name, taken: Name) -> tuple[Trading | None] | None:
    """What a listing admits to trading under the protocol a step is of, where it admits that protocol."""
    admitted = tradings(w, now, listing)
    if admitted is None:
        return None
    protocol = w.stated.value(R.stepOf, taken)
    return (next((tr for tr in admitted if protocol is not None and tr.protocol == protocol), None),)


def opening_of(w: World, now: Instant, listing: Name, interest: Name) -> Name | None:
    """The step that opened an interest on a listing: the first the venue wrote for it."""
    venue = log_at(w, now, Mechanism.venue(listing))
    if venue is None:
        return None
    return next((e.what.taken for _, e in venue if isinstance(e.what, MarketEvent.step) and e.what.interest == interest), None)


def writer(w: World, now: Instant, mechanism) -> Name | None:
    """The party that writes a mechanism's log, where what is stated names it."""
    if isinstance(mechanism, Mechanism.publisher):
        return mechanism.party
    if isinstance(mechanism, Mechanism.issuer):
        return w.stated.value(R.issuer, mechanism.source)
    if isinstance(mechanism, Mechanism.keeper):
        k = keeping(w, now, mechanism.account)
        return None if k is None else k.keeper
    if isinstance(mechanism, Mechanism.venue):
        terms = terms_in_force(w, now, mechanism.listing)
        if terms is None:
            return None
        for term in terms:
            content = w.stated.value(R.content, term)
            role = w.stated.value(R.bound, term)
            if content is not None and isinstance(content.conduct, Conduct.trade) and role is not None:
                filler = filler_along(w, now, (mechanism.listing,), role)
                if filler is not None and filler[0] is not None:
                    return filler[0]
        return None
    if isinstance(mechanism, Mechanism.arrival):
        return mechanism.origin
    return None


def force_of(w: World, now: Instant, record: Record, about) -> Force | None:
    """What a record states of a mechanism is constitutive where its origin writes that mechanism's log."""
    party = writer(w, now, about)
    if party is None:
        return None
    return Force.constitutive if party == record.origin else Force.reportive


def exercises_at(w: World, now: Instant, a: Name, select: Callable[[object], bool]) -> list | None:
    """What the powers of an agreement's terms in force have done by an instant."""
    terms = terms_in_force(w, now, a)
    if terms is None:
        return None
    out = []
    for term in terms:
        content = w.stated.value(R.content, term)
        if content is None or not select(content.conduct):
            continue
        entries = log_at(w, now, Mechanism.power(term))
        if entries is None:
            return None
        out.extend(entry for _, entry in entries)
    return out


def halted_at(w: World, now: Instant, listing: Name) -> bool | None:
    """Trading on a listing is halted at an instant."""
    exercises = exercises_at(w, now, listing, lambda conduct: isinstance(conduct, Conduct.halt))
    if exercises is None:
        return None
    halted = False
    for entry in exercises:
        if isinstance(entry.what, Exercise.halts):
            halted = True
        elif isinstance(entry.what, Exercise.resumes):
            halted = False
    return halted


def busted_at(w: World, now: Instant, listing: Name) -> list[Name] | None:
    """The trades on a listing busted by an instant."""
    exercises = exercises_at(w, now, listing, lambda conduct: isinstance(conduct, Conduct.bust))
    if exercises is None:
        return None
    return [entry.what.trade for entry in exercises if isinstance(entry.what, Exercise.busts)]


def postings_at(w: World, now: Instant, account: Name) -> list[Posting] | None:
    """The postings a keeper has made to an account by an instant, oldest first."""
    entries = log_at(w, now, Mechanism.keeper(account))
    return None if entries is None else [entry.what for _, entry in entries]


def balance_of(postings: Sequence[Posting], asset: Name) -> Fraction:
    """The balance of an asset in a list of postings: the sum of those to that balance."""
    return sum((p.amount for p in postings if p.asset == asset and not p.encumbers), ZERO)


def encumbrance_of(postings: Sequence[Posting], asset: Name) -> Fraction:
    """The encumbrance on an asset in a list of postings."""
    return sum((p.amount for p in postings if p.asset == asset and p.encumbers), ZERO)


def before_cause(w: World, now: Instant, account: Name, cause: Name | None) -> list[Posting] | None:
    """The postings to an account when a cause happens, apart from those the cause itself brought."""
    postings = postings_at(w, now, account)
    if postings is None:
        return None
    return [p for p in postings if cause is None or p.cause != cause]


def quantity_at(w: World, now: Instant, quantity: Name) -> Fraction | None:
    entries = log_at(w, now, Mechanism.nature(quantity))
    return entries[-1][1].what if entries else None


def reported_at(w: World, now: Instant, quantity: Name, publisher: Name) -> Fraction | None:
    entries = log_at(w, now, Mechanism.publisher(quantity, publisher))
    return entries[-1][1].what.value if entries else None


def determined_at(w: World, now: Instant, power: Name) -> Fraction | None:
    """The latest value fixed under a power by an instant."""
    entries = log_at(w, now, Mechanism.power(power))
    if entries is None:
        return None
    fixed = [entry.what.value for _, entry in entries if isinstance(entry.what, Exercise.fixes)]
    return fixed[-1] if fixed else None


def filled_at(w: World, now: Instant, listing: Name, interest: Name) -> Fraction | None:
    """The quantity of an interest filled on a listing by an instant. Signed: positive bought."""
    entries = log_at(w, now, Mechanism.venue(listing))
    if entries is None:
        return None
    return sum(
        (e.what.quantity for _, e in entries if isinstance(e.what, MarketEvent.fill) and e.what.interest == interest),
        ZERO,
    )


def state_at(w: World, now: Instant, listing: Name, interest: Name) -> tuple[Name | None, Instant | None] | None:
    """The state an interest on a listing is in at an instant, and the instant it entered it."""
    entries = log_at(w, now, Mechanism.venue(listing))
    if entries is None:
        return None
    state = (None, None)
    for _, e in entries:
        if isinstance(e.what, MarketEvent.step) and e.what.interest == interest:
            state = (w.stated.value(R.stepTo, e.what.taken), e.instant)
    return state


def book_at(w: World, now: Instant, listing: Name) -> list[tuple[Fraction, Fraction]] | None:
    """The quantity standing at each price on a listing: the latest level written at each price."""
    entries = log_at(w, now, Mechanism.venue(listing))
    if entries is None:
        return None
    book: list[tuple[Fraction, Fraction]] = []
    for _, e in entries:
        if isinstance(e.what, MarketEvent.level):
            book = [(e.what.price, e.what.quantity), *(level for level in book if level[0] != e.what.price)]
    return book


def env(
    w: World, now: Instant, account: Name, cause: Name | None,
    own: Callable[[object], Fraction | None], carried: Sequence[Fraction], net: Fraction | None,
) -> Callable[[object], Fraction | None]:
    """What a term reads: what its cause gives, what it carried, what the account's other terms
    post on the cause, and the standing of the world when the cause happened."""

    def read(inp) -> Fraction | None:
        if isinstance(inp, Input.own):
            return own(inp.input)
        if isinstance(inp, Input.carried):
            return carried[inp.slot] if inp.slot < len(carried) else None
        if isinstance(inp, Input.net):
            return net
        if isinstance(inp, Input.balance):
            postings = before_cause(w, now, account, cause)
            return None if postings is None else balance_of(postings, inp.asset)
        if isinstance(inp, Input.encumbrance):
            postings = before_cause(w, now, account, cause)
            return None if postings is None else encumbrance_of(postings, inp.asset)
        if isinstance(inp, Input.determined):
            return determined_at(w, now, inp.power)
        return reported_at(w, now, inp.quantity, inp.publisher)

    return read


# --- the cash law -------------------------------------------------------------------------------


def payers(w: World, now: Instant, path: Sequence[Name], party: Name, cause) -> list[Payer] | None:
    """The terms that pay a party on a cause of one kind, along a path of agreements."""
    terms: list[Name] = []
    for a in path:
        in_force = terms_in_force(w, now, a)
        if in_force is None:
            return None
        terms.extend(in_force)
    out = []
    for term in terms:
        content = w.stated.value(R.content, term)
        bound = w.stated.value(R.bound, term)
        holder = w.stated.value(R.holder, term)
        if content is None or bound is None or holder is None:
            continue
        if content.relation is not LegalRelation.duty or not isinstance(content.conduct, Conduct.pay):
            continue
        pay = content.conduct
        if pay.cause != cause:
            continue
        payer = filler_along(w, now, path, bound)
        payee = filler_along(w, now, path, holder)
        if payer is None or payee is None:
            return None
        sign = (1 if payee[0] == party else 0) - (1 if payer[0] == party else 0)
        if sign != 0:
            out.append(Payer(term, Fraction(sign), pay.asset, pay.encumbers, pay.amount, pay.carries))
    return out


Carried = tuple[tuple[Name, tuple[Fraction, ...]], ...]


def charge(
    env_of: Callable[[Sequence[Fraction], Fraction | None], Callable[[object], Fraction | None]],
    cause: Name | None, carried: Carried, paying: Sequence[Payer],
) -> tuple[list[Posting], Carried] | None:
    """What the payers post on one cause, and what each carries from it."""

    def reads_net(p: Payer) -> bool:
        return reads(p.amount, NET) or any(reads(c, NET) for c in p.carries)

    def run(net: Callable[[Name], Fraction | None], p: Payer):
        before = next((slots for term, slots in carried if term == p.term), (ZERO,) * len(p.carries))
        read = env_of(before, net(p.asset))
        amount = evaluate(p.amount, read)
        if amount is None:
            return None
        following = []
        for c in p.carries:
            value = evaluate(c, read)
            if value is None:
                return None
            following.append(value)
        return Posting(p.asset, p.sign * amount, p.encumbers, p.term, cause), (p.term, tuple(following))

    first = [run(lambda asset: None, p) for p in paying if not reads_net(p)]
    if any(r is None for r in first):
        return None
    posted_first = [r[0] for r in first]
    second = [run(lambda asset: balance_of(posted_first, asset), p) for p in paying if reads_net(p)]
    if any(r is None for r in second):
        return None
    results = first + second
    return [r[0] for r in results], (*(r[1] for r in results), *carried)


def opened(w: World, now: Instant, listing: Name, interest: Name) -> Opened | None:
    """The act of the desk that opened an interest on a listing."""
    venue = log_at(w, now, Mechanism.venue(listing))
    desk = log_at(w, now, Mechanism.desk())
    if venue is None or desk is None:
        return None
    act = next(
        (e.what.sent for _, e in venue
         if isinstance(e.what, MarketEvent.step) and e.what.sent is not None and e.what.interest == interest),
        None,
    )
    if act is None:
        return None
    for name, e in desk:
        if name == act and isinstance(e.what, Act.opens) and e.what.listing == listing:
            a = e.what
            return Opened(act, a.account, a.through, a.taken, a.quantity, a.limit)
    return None


def fill_own(f: FillFacts) -> Callable[[object], Fraction | None]:
    """The inputs a fill binds."""
    values = {
        FillInput.quantity: f.quantity, FillInput.price: f.price,
        FillInput.maker: ONE if f.maker else ZERO, FillInput.buys: ONE if f.buys else ZERO,
    }
    return values.get


def fills_of(w: World, now: Instant, listing: Name, interest: Name) -> list[FillFacts] | None:
    """The fills of an interest on a listing by an instant, in the venue's sequence."""
    entries = log_at(w, now, Mechanism.venue(listing))
    busted = busted_at(w, now, listing)
    if entries is None or busted is None:
        return None
    out = []
    for name, e in entries:
        fill = e.what
        if not (isinstance(fill, MarketEvent.fill) and fill.interest == interest):
            continue
        price = next((t.what.price for n, t in entries if n == fill.trade and isinstance(t.what, MarketEvent.trade)), None)
        if price is None:
            return None
        out.append(FillFacts(name, e.instant, abs(fill.quantity), price, fill.maker, fill.quantity > 0, fill.trade in busted))
    return out


def path_of(k: Keeping, account: Name, route: Sequence[Name]) -> tuple[Name, ...]:
    """The agreements a cause of an account passes through: the account, its pool, and the route."""
    return (account, k.pool, *route)


def dues_of_fills(w: World, now: Instant, listing: Name, interest: Name) -> list[Posting] | None:
    """What an account's terms provide on the fills of an interest."""
    o = opened(w, now, listing, interest)
    fills = fills_of(w, now, listing, interest)
    if o is None or fills is None:
        return None
    out: list[Posting] = []
    carried: Carried = ()
    for f in fills:
        k = keeping(w, f.instant, o.account)
        if k is None:
            return None
        paying = payers(w, f.instant, path_of(k, o.account, (*o.through, listing)), k.holder, Cause.fill())
        if paying is None:
            return None
        charged = charge(
            lambda c, n, f=f: env(w, f.instant, o.account, f.occurrence, fill_own(f), c, n), f.occurrence, carried, paying,
        )
        if charged is None:
            return None
        posted, carried = charged
        out.extend(posted)
        if f.busted:
            out.extend(Posting(p.asset, -p.amount, p.encumbers, p.performs, p.cause) for p in posted)
    return out


def step_own(
    quantity: Fraction, limit: Fraction | None, holding: Fraction | None, remaining: Fraction | None,
) -> Callable[[object], Fraction | None]:
    """The inputs a step of an interest binds."""
    values = {
        StepInput.quantity: abs(quantity), StepInput.limit: limit,
        StepInput.buys: ONE if quantity > 0 else ZERO, StepInput.holding: holding, StepInput.remaining: remaining,
    }
    return values.get


def dues_of_steps(w: World, now: Instant, listing: Name, interest: Name) -> list[Posting] | None:
    """What an account's terms provide on the steps of an interest on a listing."""
    o = opened(w, now, listing, interest)
    venue = log_at(w, now, Mechanism.venue(listing))
    if o is None or venue is None:
        return None
    out: list[Posting] = []
    for name, e in venue:
        if not (isinstance(e.what, MarketEvent.step) and e.what.interest == interest):
            continue
        k = keeping(w, e.instant, o.account)
        admitted = trading(w, e.instant, listing, e.what.taken)
        if k is None or admitted is None or admitted[0] is None:
            return None
        tr = admitted[0]
        paying = payers(w, e.instant, path_of(k, o.account, (*o.through, listing)), k.holder, Cause.step(e.what.taken))
        if paying is None:
            return None
        before = before_cause(w, e.instant, o.account, name)
        holding = None if before is None else balance_of(before, tr.asset)
        filled = filled_at(w, e.instant, listing, interest)
        remaining = None if filled is None else abs(o.quantity) - abs(filled)
        charged = charge(
            lambda c, n, e=e, name=name, holding=holding, remaining=remaining: env(
                w, e.instant, o.account, name, step_own(o.quantity, o.limit, holding, remaining), c, n),
            name, (), paying,
        )
        if charged is None:
            return None
        out.extend(charged[0])
    return out


def interests_of(w: World, now: Instant, account: Name) -> list[tuple[Name, Name]] | None:
    """The interests the desk has opened from an account by an instant: each with its listing."""
    desk = log_at(w, now, Mechanism.desk())
    if desk is None:
        return None
    out = []
    for name, e in desk:
        if not (isinstance(e.what, Act.opens) and e.what.account == account):
            continue
        venue = log_at(w, now, Mechanism.venue(e.what.listing))
        if venue is None:
            return None
        interest = next(
            (v.what.interest for _, v in venue if isinstance(v.what, MarketEvent.step) and v.what.sent == name), None,
        )
        if interest is not None:
            out.append((e.what.listing, interest))
    return out


def held_at(w: World, now: Instant, account: Name) -> list[Name] | None:
    """The instruments an account holds or has held: those of the assets its keeper has posted."""
    postings = postings_at(w, now, account)
    if postings is None:
        return None
    out: list[Name] = []
    for p in postings:
        kind = w.stated.value(R.assetKind, p.asset)
        if isinstance(kind, AssetKind.instrument) and kind.agreement not in out:
            out.append(kind.agreement)
    return out


def _no_own(_input) -> None:
    return None


def dues_of_determinations(w: World, now: Instant, account: Name) -> list[Posting] | None:
    """What an account's terms provide on the values fixed for the instruments it holds."""
    held = held_at(w, now, account)
    if held is None:
        return None
    out: list[Posting] = []
    for a in held:
        powers: list[Name] = []
        for term in w.stated.value(R.terms, a) or ():
            content = w.stated.value(R.content, term)
            if content is not None and isinstance(content.conduct, Conduct.pay):
                cause = content.conduct.cause
                if isinstance(cause, Cause.determination) and cause.power not in powers:
                    powers.append(cause.power)
        for power in powers:
            entries = log_at(w, now, Mechanism.power(power))
            if entries is None:
                return None
            for name, e in entries:
                if not isinstance(e.what, Exercise.fixes):
                    continue
                k = keeping(w, e.instant, account)
                if k is None:
                    return None
                paying = payers(w, e.instant, path_of(k, account, (a,)), k.holder, Cause.determination(power))
                if paying is None:
                    return None
                charged = charge(
                    lambda c, n, e=e, name=name: env(w, e.instant, account, name, _no_own, c, n), name, (), paying,
                )
                if charged is None:
                    return None
                out.extend(charged[0])
    return out


def dues_of_exercises(w: World, now: Instant, account: Name) -> list[Posting] | None:
    """What an account's terms provide on its holder's own exercises."""
    desk = log_at(w, now, Mechanism.desk())
    if desk is None:
        return None
    out: list[Posting] = []
    for name, e in desk:
        act = e.what
        if not (isinstance(act, Act.exercises) and act.account == account):
            continue
        k = keeping(w, e.instant, account)
        if k is None:
            return None
        paying = payers(w, e.instant, path_of(k, account, (act.instrument,)), k.holder, Cause.exercise())
        if paying is None:
            return None
        own = {ExerciseInput.quantity: act.quantity}.get
        charged = charge(lambda c, n, e=e, name=name, own=own: env(w, e.instant, account, name, own, c, n), name, (), paying)
        if charged is None:
            return None
        out.extend(charged[0])
    return out


def dues_of_transfers(w: World, now: Instant, account: Name) -> list[Posting] | None:
    """What an account's terms provide on the steps of the transfers opened to or from it."""
    desk = log_at(w, now, Mechanism.desk())
    if desk is None:
        return None
    out: list[Posting] = []
    for name, e in desk:
        act = e.what
        if not (isinstance(act, Act.transfers) and (act.origin == account or act.destination == account)):
            continue
        rail = log_at(w, now, Mechanism.rail(act.rail))
        if rail is None:
            return None
        transfer = next((r.what.transfer for _, r in rail if r.what.sent == name), None)
        if transfer is None:
            continue
        for step_name, r in rail:
            if r.what.transfer != transfer:
                continue
            k = keeping(w, r.instant, account)
            if k is None:
                return None
            paying = payers(w, r.instant, path_of(k, account, (act.rail,)), k.holder, Cause.step(r.what.taken))
            if paying is None:
                return None
            before = before_cause(w, r.instant, account, step_name)
            holding = None if before is None else balance_of(before, act.asset)
            charged = charge(
                lambda c, n, r=r, step_name=step_name, holding=holding, act=act: env(
                    w, r.instant, account, step_name, step_own(act.amount, None, holding, None), c, n),
                step_name, (), paying,
            )
            if charged is None:
                return None
            out.extend(charged[0])
    return out


def dues_of_ticks(w: World, now: Instant, account: Name) -> list[Posting] | None:
    """What an account's terms provide on the clock: at each whole period since the account began."""
    k = keeping(w, now, account)
    held = held_at(w, now, account)
    entries = log_at(w, now, Mechanism.parties(account))
    if k is None or held is None or entries is None or not entries:
        return None
    first = entries[0][1]
    path = path_of(k, account, held)
    clocks: list[tuple[Name, int]] = []
    for a in path:
        for term in w.stated.value(R.terms, a) or ():
            content = w.stated.value(R.content, term)
            if content is not None and isinstance(content.conduct, Conduct.pay):
                cause = content.conduct.cause
                if isinstance(cause, Cause.tick) and (cause.clock, cause.period) not in clocks:
                    clocks.append((cause.clock, cause.period))
    out: list[Posting] = []
    for clock, period in clocks:
        if period <= 0:
            return None
        began = tick_on(w, clock, first.instant)
        current = tick_on(w, clock, now)
        if began is None or current is None:
            return None
        lo, hi = math.floor(Fraction(began, period)), math.floor(Fraction(current, period))
        for j in range(max(hi - lo, 0)):
            instant = Instant(clock, (lo + 1 + j) * period)
            kept = keeping(w, instant, account)
            if kept is None:
                return None
            paying = payers(w, instant, path, kept.holder, Cause.tick(clock, period))
            if paying is None:
                return None
            charged = charge(lambda c, n, instant=instant: env(w, instant, account, None, _no_own, c, n), None, (), paying)
            if charged is None:
                return None
            out.extend(charged[0])
    return out


def dues(w: World, now: Instant, account: Name) -> list[Posting] | None:
    """The cash law: what an account's terms provide by an instant, on every cause in the history."""
    interests = interests_of(w, now, account)
    if interests is None:
        return None
    steps = [dues_of_steps(w, now, listing, interest) for listing, interest in interests]
    fills = [dues_of_fills(w, now, listing, interest) for listing, interest in interests]
    rest = [
        dues_of_determinations(w, now, account), dues_of_exercises(w, now, account),
        dues_of_transfers(w, now, account), dues_of_ticks(w, now, account),
    ]
    if any(part is None for part in (*steps, *fills, *rest)):
        return None
    return [p for part in (*steps, *fills, *rest) for p in part]


def unposted(w: World, now: Instant, account: Name) -> tuple[list[Posting], list[Posting]] | None:
    """The tie-out of an account: what is due and still to post, and what is posted beyond what is due.

    Both lists are empty exactly when the keeper conforms (`World.KeeperConforms`).
    """
    due = dues(w, now, account)
    posted = postings_at(w, now, account)
    if due is None or posted is None:
        return None
    still_due = Counter(due)
    extra = []
    for p in posted:
        if still_due[p] > 0:
            still_due[p] -= 1
        else:
            extra.append(p)
    missing = []
    for p in due:  # in the order the terms provide them
        if still_due[p] > 0:
            still_due[p] -= 1
            missing.append(p)
    return missing, extra


# --- what may happen next -----------------------------------------------------------------------


def step_allowed(
    w: World, now: Instant, protocol: Name, current: Name | None, entered: Instant | None, taken: Name,
) -> bool | None:
    """A step is one of a protocol, taken from the state an interest is in, within its timer."""
    if w.stated.value(R.stepOf, taken) != protocol:
        return False
    if w.stated.value(R.stepFrom, taken) != current:
        return False
    limit = w.stated.value(R.within, taken)
    if limit is None or entered is None:
        return True
    a, b = on_scale(w, entered), on_scale(w, now)
    if a is None or b is None or a[0] != b[0]:
        return None
    return b[1] <= a[1] + limit


def may_send(w: World, now: Instant, path: Sequence[Name], party: Name, taken: Name) -> bool | None:
    """A party may send a step: it fills, along the path, the role that sends it."""
    role = w.stated.value(R.sentBy, taken)
    if role is None:
        return False
    filler = filler_along(w, now, path, role)
    return None if filler is None else filler[0] == party


def accepts(w: World, now: Instant, account: Name, pool: Name, taken: Name, own) -> bool | None:
    """A pool accepts a step of an interest charged to an account."""
    terms = terms_in_force(w, now, pool)
    if terms is None:
        return None
    read = env(w, now, account, None, own, (), None)
    shortfalls = []
    for term in terms:
        content = w.stated.value(R.content, term)
        if content is not None and isinstance(content.conduct, Conduct.accept) and content.conduct.taken == taken:
            value = evaluate(content.conduct.shortfall, read)
            if value is None:
                return None
            shortfalls.append(value)
    return all(x <= 0 for x in shortfalls)


def holds(w: World, now: Instant, account: Name) -> bool | None:
    """An account keeps its pool's limits: each is at most zero."""
    k = keeping(w, now, account)
    if k is None:
        return None
    terms = terms_in_force(w, now, k.pool)
    if terms is None:
        return None
    read = env(w, now, account, None, _no_own, (), None)
    limits = []
    for term in terms:
        content = w.stated.value(R.content, term)
        if content is not None and isinstance(content.conduct, Conduct.hold):
            value = evaluate(content.conduct.limit, read)
            if value is None:
                return None
            limits.append(value)
    return all(x <= 0 for x in limits)


def all_of(answers: Sequence[bool | None]) -> bool | None:
    """Every one of the answers is yes. It has a value when each of them has."""
    return None if any(a is None for a in answers) else all(answers)


def is_multiple_of(unit: Fraction, x: Fraction) -> bool:
    """`x` is a whole multiple of a positive unit."""
    return unit > 0 and (x / unit).denominator == 1


def admits(w: World, now: Instant, act) -> bool | None:
    """Admission: the desk may do an act now."""
    if isinstance(act, Act.opens):
        k = keeping(w, now, act.account)
        admitted = trading(w, now, act.listing, act.taken)
        if k is None or admitted is None:
            return None
        if admitted[0] is None:
            return False
        tr = admitted[0]
        path = path_of(k, act.account, (*act.through, act.listing))
        before = before_cause(w, now, act.account, None)
        holding = None if before is None else balance_of(before, tr.asset)
        halted = halted_at(w, now, act.listing)
        return all_of([
            None if halted is None else not halted,
            step_allowed(w, now, tr.protocol, None, None, act.taken),
            may_send(w, now, path, k.holder, act.taken),
            act.quantity != 0 and is_multiple_of(tr.minimum, abs(act.quantity)) and is_multiple_of(tr.tick, act.limit),
            accepts(w, now, act.account, k.pool, act.taken, step_own(act.quantity, act.limit, holding, abs(act.quantity))),
        ])
    if isinstance(act, Act.sends):
        o = opened(w, now, act.listing, act.interest)
        admitted = trading(w, now, act.listing, act.taken)
        state = state_at(w, now, act.listing, act.interest)
        if o is None or admitted is None or state is None:
            return None
        if admitted[0] is None:
            return False
        tr = admitted[0]
        k = keeping(w, now, o.account)
        if k is None:
            return None
        path = path_of(k, o.account, (*o.through, act.listing))
        before = before_cause(w, now, o.account, None)
        holding = None if before is None else balance_of(before, tr.asset)
        filled = filled_at(w, now, act.listing, act.interest)
        remaining = None if filled is None else abs(o.quantity) - abs(filled)
        return all_of([
            step_allowed(w, now, tr.protocol, state[0], state[1], act.taken),
            may_send(w, now, path, k.holder, act.taken),
            accepts(w, now, o.account, k.pool, act.taken, step_own(o.quantity, o.limit, holding, remaining)),
        ])
    if isinstance(act, Act.transfers):
        k = keeping(w, now, act.origin)
        terms = terms_in_force(w, now, act.rail)
        if k is None or terms is None:
            return None
        protocol = None
        for term in terms:
            content = w.stated.value(R.content, term)
            if content is not None and isinstance(content.conduct, Conduct.move) and content.conduct.asset == act.asset:
                protocol = content.conduct.protocol
                break
        if protocol is None:
            return False
        before = before_cause(w, now, act.origin, None)
        holding = None if before is None else balance_of(before, act.asset)
        return all_of([
            step_allowed(w, now, protocol, None, None, act.taken),
            may_send(w, now, path_of(k, act.origin, (act.rail,)), k.holder, act.taken),
            act.amount > 0,
            accepts(w, now, act.origin, k.pool, act.taken, step_own(act.amount, None, holding, act.amount)),
        ])
    if isinstance(act, Act.exercises):
        k = keeping(w, now, act.account)
        if k is None:
            return None
        paying = payers(w, now, path_of(k, act.account, (act.instrument,)), k.holder, Cause.exercise())
        return None if paying is None else bool(paying) and act.quantity > 0
    return True


def venue_allows(w: World, listing: Name, e) -> bool | None:
    """A venue's protocol may write an entry on a listing."""
    what = e.what
    if isinstance(what, MarketEvent.level):
        return True
    if isinstance(what, MarketEvent.trade):
        return True
    if isinstance(what, MarketEvent.fill):
        entries = log_at(w, e.instant, Mechanism.venue(listing))
        state = state_at(w, e.instant, listing, what.interest)
        book = book_at(w, e.instant, listing)
        if entries is None or state is None or book is None:
            return None
        opening = opening_of(w, e.instant, listing, what.interest)
        if opening is None:
            return False
        admitted = trading(w, e.instant, listing, opening)
        if admitted is None:
            return None
        if admitted[0] is None:
            return False
        tr = admitted[0]
        standing = state[0] is not None and (not what.maker or w.stated.value(R.rests, state[0]) is True)
        within = True
        o = opened(w, e.instant, listing, what.interest)
        filled = filled_at(w, e.instant, listing, what.interest)
        if o is not None and filled is not None:
            atomic = w.stated.value(R.atomic, tr.protocol) is True
            within = abs(filled) + abs(what.quantity) <= abs(o.quantity) and (
                not atomic or abs(what.quantity) == abs(o.quantity)
            )
        price = next((t.what.price for name, t in entries if name == what.trade and isinstance(t.what, MarketEvent.trade)), None)
        if price is None:
            at_best = False
        else:
            priority = w.stated.value(R.priority, tr.protocol)
            if priority and priority[0] is PriorityKey.price:
                bids = [level for level, quantity in book if quantity > 0]
                offers = [level for level, quantity in book if quantity < 0]
                at_best = (price in bids and all(b <= price for b in bids)) or (
                    price in offers and all(price <= a for a in offers)
                )
            else:
                at_best = True
        return standing and within and at_best
    admitted = trading(w, e.instant, listing, what.taken)
    state = state_at(w, e.instant, listing, what.interest)
    if admitted is None or state is None:
        return None
    if admitted[0] is None:
        return False
    return step_allowed(w, e.instant, admitted[0].protocol, state[0], state[1], what.taken)


def transfer_state_at(w: World, now: Instant, rail: Name, transfer: Name) -> tuple[Name | None, Instant | None] | None:
    """The state a transfer on a rail is in at an instant, and the instant it entered it."""
    entries = log_at(w, now, Mechanism.rail(rail))
    if entries is None:
        return None
    state = (None, None)
    for _, e in entries:
        if e.what.transfer == transfer:
            state = (w.stated.value(R.stepTo, e.what.taken), e.instant)
    return state


def rail_allows(w: World, rail: Name, e) -> bool | None:
    """A rail's protocol may write a step of a transfer."""
    terms = terms_in_force(w, e.instant, rail)
    state = transfer_state_at(w, e.instant, rail, e.what.transfer)
    if terms is None or state is None:
        return None
    flags = []
    for term in terms:
        content = w.stated.value(R.content, term)
        if content is not None and isinstance(content.conduct, Conduct.move):
            flag = step_allowed(w, e.instant, content.conduct.protocol, state[0], state[1], e.what.taken)
            if flag is None:
                return None
            flags.append(flag)
    return any(flags)


def may_adjust(w: World, now: Instant, account: Name, term: Name) -> bool | None:
    """The keeper of an account may post under a term at its own discretion."""
    k = keeping(w, now, account)
    if k is None:
        return None
    own = terms_in_force(w, now, account)
    pooled = terms_in_force(w, now, k.pool)
    if own is None or pooled is None:
        return None
    discretion = k.keeper is not None and w.stated.value(R.partyKind, k.keeper) == PartyKind.legalPerson()
    content = w.stated.value(R.content, term)
    power = content is not None and content.relation is LegalRelation.power and isinstance(content.conduct, Conduct.pay)
    return discretion and power and term in (*own, *pooled)


# --- what a statement reads ---------------------------------------------------------------------


def completion(w: World, now: Instant, instrument: Name) -> Fraction | None:
    """What one unit of an instrument has paid its holder by an instant."""
    terms = terms_in_force(w, now, instrument)
    if terms is None:
        return None

    def unit(inp) -> Fraction | None:
        if isinstance(inp, Input.balance):
            return ONE if w.stated.value(R.assetKind, inp.asset) == AssetKind.instrument(instrument) else ZERO
        if isinstance(inp, Input.encumbrance):
            return ZERO
        if isinstance(inp, Input.determined):
            return determined_at(w, now, inp.power)
        if isinstance(inp, Input.reported):
            return reported_at(w, now, inp.quantity, inp.publisher)
        return None

    total = ZERO
    for term in terms:
        content = w.stated.value(R.content, term)
        if content is None or content.relation is not LegalRelation.duty or not isinstance(content.conduct, Conduct.pay):
            continue
        pay = content.conduct
        if not isinstance(pay.cause, Cause.determination) or pay.encumbers:
            continue
        if isinstance(w.stated.value(R.assetKind, pay.asset), AssetKind.instrument):
            continue
        value = evaluate(pay.amount, unit)
        if value is None:
            return None
        total += value
    return total


def read(w: World, now: Instant, reading) -> Fraction | None:
    """An amount the world has at an instant."""
    if isinstance(reading, Reading.quantity):
        return quantity_at(w, now, reading.quantity)
    if isinstance(reading, Reading.reported):
        return reported_at(w, now, reading.quantity, reading.publisher)
    if isinstance(reading, Reading.determined):
        return determined_at(w, now, reading.power)
    if isinstance(reading, Reading.balance):
        postings = postings_at(w, now, reading.account)
        return None if postings is None else balance_of(postings, reading.asset)
    if isinstance(reading, Reading.encumbrance):
        postings = postings_at(w, now, reading.account)
        return None if postings is None else encumbrance_of(postings, reading.asset)
    if isinstance(reading, Reading.filled):
        return filled_at(w, now, reading.listing, reading.interest)
    return completion(w, now, reading.instrument)
