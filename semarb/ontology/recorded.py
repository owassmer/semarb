"""The desk's own account histories at each venue, as rows.

Each function reads a venue's own records of the desk's account, in the shapes the venue's read
endpoints return them (tests/fixtures/exchange_truth holds the responses), and writes them as the
occurrences of a world whose terms are that venue's: the desk's orders as its acts, the venue's
acknowledgements, trades and fills on each listing, the values fixed at resolution, and the cash
the keeper credited. The laws then say what the account's terms provide on that history, and the
tie-out compares it with what the keeper charged and with the balance the venue states.
"""

from __future__ import annotations

from fractions import Fraction as F
from types import SimpleNamespace

from semarb.ontology import instances, law
from semarb.ontology.instances import Rows, clock, interest, listed, occurrence, order_book, party
from semarb.ontology.instants import rfc3339
from semarb.ontology.types import Act, Exercise, Instant, MarketEvent, Mechanism, Posting, Stamped

NS = clock("utc-ns")
US = clock("utc-us")


def _ns(text: str) -> Instant:
    return rfc3339(text, NS, 10**9)


def _us(text: str) -> Instant:
    return rfc3339(text, US, 10**6)


def pmus_account(activities: list, fee: tuple) -> SimpleNamespace:
    """The desk's Polymarket US account from its activity history (`GET /v1/portfolio/activities`).

    `fee` is the taker fee term of the venue's listings, as an amount and what it carries. The
    returned namespace holds the rows, the account, each listing by market, each fill with the fee
    the venue collected on it, and the cash the keeper credited.
    """
    rows = Rows()
    v = order_book(
        rows, operator=party("polymarket-us"), clearing=party("polymarket-clearing"), precision=None,
        since=_ns("2026-12-01T00:00:00Z"), prefix="pmus:",
    )
    rows.clock("utc-ns", "utc", 10**9)
    v.rows, v.markets, v.charged, v.credited, v.resolutions = rows, {}, [], F(0), []

    def market(slug: str, record: dict | None = None) -> SimpleNamespace:
        if slug not in v.markets:
            tick = F(str(record["orderPriceMinTickSize"])) if record else F(1, 100)
            minimum = F(str(record["minimumTradeQty"])) if record else F(1, 100)
            v.markets[slug] = listed(rows, v, slug, fee=fee, tick=tick, minimum=minimum)
        return v.markets[slug]

    orders: dict[str, list] = {}
    for activity in activities:
        if activity["type"] != "ACTIVITY_TYPE_TRADE":
            continue
        trade = activity["trade"]
        ours = trade["aggressorExecution"] if trade["isAggressor"] else trade["passiveExecution"]
        orders.setdefault(ours["order"]["id"], []).append((ours["transactTime"], ours["id"], trade, ours))
    for order_id, fills in orders.items():
        fills.sort(key=lambda fill: (fill[0], fill[1]))
        order = fills[0][3]["order"]
        m = market(order["marketSlug"], fills[0][2].get("market"))
        sign = {"ORDER_SIDE_BUY": 1, "ORDER_SIDE_SELL": -1}[order["side"]]
        opened = min(_ns(order["insertTime"]), _ns(fills[0][0]), key=lambda i: i.tick)
        act = rows.at(Mechanism.desk(), f"order:{order_id}", Stamped(opened, Act.opens(
            v.account, m.listing, (), v.place, sign * F(str(order["quantity"])), F(order["price"]["value"]),
        )))
        rows.at(Mechanism.venue(m.listing), f"accepted:{order_id}", Stamped(opened, MarketEvent.step(interest(order_id), v.place, act)))
        for when, execution, trade, ours in fills:
            quantity, price = F(ours["lastShares"]), F(ours["lastPx"]["value"])
            printed = rows.at(Mechanism.venue(m.listing), f"trade:{trade['id']}", Stamped(_ns(when), MarketEvent.trade(price, quantity)))
            name = rows.at(Mechanism.venue(m.listing), f"fill:{execution}", Stamped(
                _ns(when), MarketEvent.fill(printed, interest(order_id), sign * quantity, not trade["isAggressor"]),
            ))
            v.charged.append(SimpleNamespace(
                order=order_id, fill=name, term=m.fee, collected=F(ours["commissionNotionalCollected"]["value"]),
                taker=bool(trade["isAggressor"]), quantity=quantity, price=price, market=order["marketSlug"], when=when,
            ))
    for activity in activities:
        if activity["type"] == "ACTIVITY_TYPE_POSITION_RESOLUTION":
            resolution = activity["positionResolution"]
            value = {"POSITION_RESOLUTION_SIDE_LONG": F(1), "POSITION_RESOLUTION_SIDE_SHORT": F(0)}[resolution["side"]]
            m = market(resolution["marketSlug"], resolution.get("market"))
            v.resolutions.append((
                Mechanism.power(m.fix), f"resolved:{resolution['marketSlug']}:{resolution['updateTime']}",
                Stamped(_ns(resolution["updateTime"]), Exercise.fixes(value)),
            ))
        elif "accountBalanceChange" in activity:
            change = activity["accountBalanceChange"]
            status = change["status"].removeprefix("ACCOUNT_BALANCE_CHANGE_STATUS_")
            if status == "COMPLETED":
                amount = F(change["amount"]["value"])
            elif status == "PENDING":  # the keeper has credited what it advanced
                amount = sum((F(t["advancedAmount"]["value"]) for t in change["transactions"] if t.get("advancedAmount")), F(0))
            elif status == "REJECTED":
                continue
            else:
                raise ValueError(f"a cash activity in status {status!r} is outside what this history holds")
            v.credited += amount
            rows.at(
                Mechanism.keeper(v.account), f"cash:{change['transactionId']}",
                Stamped(_ns(change["createTime"]), Posting(instances.USD, amount, False, v.adjust, None)),
            )
    instants = [law.written_at(entry) for _, _, entry in rows.occurrences] + [entry.instant for _, _, entry in v.resolutions]
    v.last = max(instants, key=lambda i: i.tick)
    return v


def keep_books(v: SimpleNamespace) -> None:
    """Write the keeper's postings from the venue's own history.

    The history names each fill with the fee the keeper collected on it, and each resolution. The
    fee postings are written at what the keeper collected. The price paid and the contracts
    delivered on a fill, and the cash and the redemption of a resolution, are written as the
    account's terms provide them, which the stated balance and positions then test. The fills are
    posted first, each posting at its fill's instant, so that each resolution reads the position
    the account held when it happened.
    """
    collected = {c.fill: c.collected for c in v.charged}
    fees = {m.fee for m in v.markets.values()}
    instants = {name: law.written_at(entry) for _, name, entry in v.rows.occurrences}
    instants.update({instances.occurrence(name): entry.instant for _, name, entry in v.resolutions})

    def post(due: list[Posting], only) -> None:
        for index, p in enumerate(due):
            if not only(p):
                continue
            if p.performs in fees and p.cause in collected:
                p = Posting(p.asset, -collected[p.cause], p.encumbers, p.performs, p.cause)
            v.rows.at(
                Mechanism.keeper(v.account), f"post:{p.cause.name}:{p.performs.name}:{index}", Stamped(instants[p.cause], p),
            )

    post(law.dues(v.rows.world(), v.last, v.account), lambda p: True)
    resolved = set()
    for mechanism, name, entry in v.resolutions:
        resolved.add(v.rows.at(mechanism, name, entry))
    v.resolutions = []
    post(law.dues(v.rows.world(), v.last, v.account), lambda p: p.cause in resolved)


def kalshi_account(fills: list, orders: list, *, taker: F, maker: F, precision: F) -> SimpleNamespace:
    """The desk's Kalshi fills (`GET /portfolio/fills`) with the orders they filled (`GET /portfolio/orders`).

    Each side of a market is its own instrument, as the venue's settlement records hold them. Fills
    of one order at one timestamp are kept in the reverse of the venue's listing, which prints the
    newest first.
    """
    rows = Rows()
    v = order_book(
        rows, operator=party("kalshiex"), clearing=party("kalshi-klear"), taker=taker, maker=maker, precision=precision,
        since=_us("2026-12-01T00:00:00Z"), prefix="kalshi:",
    )
    rows.clock("utc-us", "utc", 10**6)
    v.rows, v.markets, v.charged = rows, {}, []
    known = {order["order_id"]: order for order in orders}
    by_order: dict[str, list] = {}
    for index, fill in enumerate(reversed(fills)):
        by_order.setdefault(fill["order_id"], []).append((fill["created_time"], index, fill))
    for order_id, filled in by_order.items():
        filled.sort(key=lambda entry: (_us(entry[0]).tick, entry[1]))
        first = filled[0][2]
        ticker = f"{first['ticker']}:{first['side']}"
        if ticker not in v.markets:
            v.markets[ticker] = listed(rows, v, ticker, tick=F(1, 10_000), minimum=F(1, 100))
        m = v.markets[ticker]
        sign = {"buy": 1, "sell": -1}[first["action"]]
        order = known.get(order_id)
        price_of = lambda record: F(record["yes_price_dollars"] if record["side"] == "yes" else record["no_price_dollars"])
        opened = _us(order["created_time"]) if order else _us(filled[0][0])
        quantity = F(order["initial_count_fp"]) if order else sum((F(f["count_fp"]) for _, _, f in filled), F(0))
        act = rows.at(Mechanism.desk(), f"order:{order_id}", Stamped(opened, Act.opens(
            v.account, m.listing, (), v.place, sign * quantity, price_of(order or first),
        )))
        rows.at(Mechanism.venue(m.listing), f"accepted:{order_id}", Stamped(opened, MarketEvent.step(interest(order_id), v.place, act)))
        for when, _, fill in filled:
            count, price = F(fill["count_fp"]), price_of(fill)
            printed = rows.at(Mechanism.venue(m.listing), f"trade:{fill['trade_id']}:{order_id}", Stamped(_us(when), MarketEvent.trade(price, count)))
            name = rows.at(Mechanism.venue(m.listing), f"fill:{fill['fill_id']}:{order_id}", Stamped(
                _us(when), MarketEvent.fill(printed, interest(order_id), sign * count, not fill["is_taker"]),
            ))
            v.charged.append(SimpleNamespace(
                order=order_id, fill=name, collected=F(fill["fee_cost"]), taker=bool(fill["is_taker"]),
                quantity=count, price=price, market=ticker, when=when,
            ))
    v.last = max((law.written_at(entry) for _, _, entry in rows.occurrences), key=lambda i: i.tick)
    return v


def fee_on(due: list[Posting], fill, terms: set) -> F:
    """What the fee terms post on one fill, as a charge: the sum of their postings, negated."""
    return -sum((p.amount for p in due if p.cause == fill and p.performs in terms), F(0))


__all__ = ["fee_on", "kalshi_account", "keep_books", "occurrence", "pmus_account"]
