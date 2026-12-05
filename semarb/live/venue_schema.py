"""Decoders for the order, fill and cash messages Polymarket US and Kalshi actually send.

Each decoder reads the fields its venue documents and nothing else. A message that lacks a required
field, or carries an enum value the schema does not list, raises `SchemaMismatch`; callers treat that
as "the venue said something we cannot read", which leaves the order's fill an interval. No decoder
substitutes a default for a missing quantity, price or fee.

Schemas (read 2026-12-05):
  PMUS  POST /v2/orders, GET /v2/order/{id}      docs.polymarket.us/api-reference/orders-v2 (orders-v2-schema.json)
  PMUS  GET /v1/order/{id}, /v1/portfolio/activities, wss /v1/ws/private   v1 shapes, as recorded on our account
  Kalshi POST /portfolio/events/orders (V2), GET /portfolio/{orders,fills,positions,settlements,balance,deposits}
The v1 and v2 PMUS order objects differ in spelling (`ORDER_SIDE_BUY` and numeric quantities against
`BID` and decimal strings); both decode to the same `OrderObservation`.
"""

from __future__ import annotations

from dataclasses import dataclass, replace
from datetime import datetime, timezone
from fractions import Fraction
import re
from typing import Any, Mapping, Sequence

from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.execution_state import (
    CashEvent,
    ExecutionLedger,
    FeeAssertion,
    Fill,
    OrderLifecycleState,
    OrderObservation,
    OrderSubmission,
    Settlement,
    SubmissionOutcome,
)


class SchemaMismatch(ValueError):
    """A venue message did not match its documented schema."""


class LookupUnavailable(RuntimeError):
    """An order lookup did not return an answer (transport error, 5xx, rate limit)."""


# --------------------------------------------------------------------------- #
# Scalars
# --------------------------------------------------------------------------- #


def _dec(x: Any, what: str) -> Fraction:
    if isinstance(x, bool) or x is None:
        raise SchemaMismatch(f"{what}: expected a decimal, got {x!r}")
    if isinstance(x, int):
        return Fraction(x)
    if isinstance(x, float):
        return Fraction(repr(x))
    if isinstance(x, str):
        try:
            return Fraction(x)
        except (ValueError, ZeroDivisionError) as e:
            raise SchemaMismatch(f"{what}: {x!r} is not a decimal") from e
    raise SchemaMismatch(f"{what}: expected a decimal, got {type(x).__name__}")


def _opt_dec(obj: Mapping[str, Any], key: str) -> Fraction | None:
    return _dec(obj[key], key) if obj.get(key) is not None else None


def _amount(x: Any, what: str) -> Fraction:
    if not isinstance(x, Mapping) or "value" not in x:
        raise SchemaMismatch(f"{what}: expected an Amount object")
    if x.get("currency") not in ("USD", None, ""):
        raise SchemaMismatch(f"{what}: currency {x.get('currency')!r} is not USD")
    return _dec(x["value"], what)


def _opt_amount(obj: Mapping[str, Any], key: str) -> Fraction | None:
    return _amount(obj[key], key) if obj.get(key) is not None else None


def _reported_fee(value: Any, field: str, *, amount_object: bool, version: int | None = None) -> frozenset[FeeAssertion]:
    if value is None:
        return frozenset()
    try:
        fee = _amount(value, field) if amount_object else _dec(value, field)
    except (SchemaMismatch, OverflowError, ValueError):
        fee = None
    return frozenset({FeeAssertion(fee, version)})


def _req_str(obj: Mapping[str, Any], key: str) -> str:
    v = obj.get(key)
    if not isinstance(v, str) or not v:
        raise SchemaMismatch(f"missing required string field {key!r}")
    return v


def _revision_ns(value: Any) -> int | None:
    if value is None:
        return None
    match = re.fullmatch(r"(\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d)(?:\.(\d{1,9}))?(Z|[+-]\d\d:\d\d)", str(value))
    if match is None:
        raise SchemaMismatch("invalid source revision timestamp")
    try:
        ts = datetime.fromisoformat(match[1] + match[3].replace("Z", "+00:00"))
    except ValueError as exc:
        raise SchemaMismatch("invalid source revision timestamp") from exc
    delta = ts - datetime(1970, 1, 1, tzinfo=timezone.utc)
    return (delta.days * 86400 + delta.seconds) * 10**9 + int((match[2] or "").ljust(9, "0"))


def _iso_ms(s: Any) -> int | None:
    if not isinstance(s, str) or not s:
        return None
    body, _, frac = s.rstrip("Z").partition(".")
    try:
        dt = datetime.fromisoformat(body).replace(tzinfo=timezone.utc)
    except ValueError as e:
        raise SchemaMismatch(f"{s!r} is not an ISO-8601 time") from e
    return int(dt.timestamp()) * 1000 + int((frac + "000")[:3] or 0)


def _ms(obj: Mapping[str, Any], ms_key: str, iso_key: str) -> int | None:
    if obj.get(ms_key) is not None:
        return int(_dec(obj[ms_key], ms_key))
    return _iso_ms(obj.get(iso_key))


# --------------------------------------------------------------------------- #
# Polymarket US
# --------------------------------------------------------------------------- #

_PMUS_SIDE = {"ORDER_SIDE_BUY": 1, "BID": 1, "ORDER_SIDE_SELL": -1, "ASK": -1}
_PMUS_LIVE_STATES = {"ORDER_STATE_NEW", "ORDER_STATE_PENDING_REPLACE", "ORDER_STATE_PENDING_CANCEL"}
_PMUS_STATE = {
    "ORDER_STATE_PENDING_NEW": OrderLifecycleState.PENDING,
    "ORDER_STATE_PENDING_RISK": OrderLifecycleState.PENDING,
    "ORDER_STATE_PARTIALLY_FILLED": OrderLifecycleState.PARTIALLY_FILLED,
    "ORDER_STATE_REPLACED": OrderLifecycleState.REPLACED,
    "ORDER_STATE_FILLED": OrderLifecycleState.FILLED,
    "ORDER_STATE_CANCELED": OrderLifecycleState.CANCELED,
    "ORDER_STATE_REJECTED": OrderLifecycleState.REJECTED,
    "ORDER_STATE_EXPIRED": OrderLifecycleState.EXPIRED,
}
_PMUS_FILL_TYPES = {"EXECUTION_TYPE_PARTIAL_FILL", "EXECUTION_TYPE_FILL"}
_PMUS_EXEC_TYPES = _PMUS_FILL_TYPES | {
    "EXECUTION_TYPE_NEW",
    "EXECUTION_TYPE_CANCELED",
    "EXECUTION_TYPE_REPLACE",
    "EXECUTION_TYPE_REJECTED",
    "EXECUTION_TYPE_EXPIRED",
    "EXECUTION_TYPE_DONE_FOR_DAY",
}


@dataclass(frozen=True, slots=True)
class PmusOrder:
    observation: OrderObservation
    side_sign: int  # +1 buys YES, -1 sells YES
    limit_price: Fraction | None


@dataclass(frozen=True, slots=True)
class PmusExecution:
    execution_id: str
    exec_type: str
    order: PmusOrder
    fill: Fill | None  # present iff this event is a fill
    unsolicited_cancel_reason: str
    text: str


def decode_pmus_order(o: Any, *, channel: str) -> PmusOrder:
    if not isinstance(o, Mapping):
        raise SchemaMismatch("order: expected an object")
    order_id = _req_str(o, "id")
    venue_state = _req_str(o, "state")
    side = o.get("side")
    if side not in _PMUS_SIDE:
        raise SchemaMismatch(f"order {order_id}: side {side!r} is not in the schema")
    quantity = _opt_dec(o, "quantity")
    cum = _opt_dec(o, "cumQuantity")
    leaves = _opt_dec(o, "leavesQuantity")
    if venue_state in _PMUS_LIVE_STATES:
        state = OrderLifecycleState.PARTIALLY_FILLED if (cum is not None and cum > 0) else OrderLifecycleState.WORKING
    elif venue_state in _PMUS_STATE:
        state = _PMUS_STATE[venue_state]
    else:
        raise SchemaMismatch(f"order {order_id}: state {venue_state!r} is not in the schema")
    if state is OrderLifecycleState.FILLED and leaves is not None and leaves > 0:
        raise SchemaMismatch(f"order {order_id}: FILLED with leavesQuantity {leaves}")
    avg_px = _opt_amount(o, "avgPx")
    if avg_px is not None and (avg_px == 0 or (cum is not None and cum == 0)):
        avg_px = None  # the venue prints "0.0000" before the first fill
    limit = _opt_amount(o, "price")
    order_fees = _reported_fee(o.get("commissionNotionalTotalCollected"), "commissionNotionalTotalCollected", amount_object=True)
    return PmusOrder(
        observation=OrderObservation(
            venue=VenueKind.PMUS,
            order_id=order_id,
            state=state,
            requested_qty=quantity,
            cum_qty=cum,
            leaves_qty=leaves,
            avg_px=avg_px,
            fee_total_usd=next((f.amount_usd for f in order_fees), None),
            exchange_ts_ms=_ms(o, "last_transact_time_ms", "lastTransactTime"),
            channel=channel,
            instrument_id=o.get("marketSlug") or None,
            venue_state=venue_state,
        ),
        side_sign=_PMUS_SIDE[side],
        limit_price=limit if (limit is not None and limit > 0) else None,
    )


def decode_pmus_execution(ex: Any, *, channel: str) -> PmusExecution:
    if not isinstance(ex, Mapping):
        raise SchemaMismatch("execution: expected an object")
    order = decode_pmus_order(ex.get("order"), channel=channel)
    return _decode_pmus_execution(ex, order)


def _decode_pmus_execution(ex: Mapping[str, Any], order: PmusOrder) -> PmusExecution:
    exec_type = _req_str(ex, "type")
    if exec_type not in _PMUS_EXEC_TYPES:
        raise SchemaMismatch(f"execution type {exec_type!r} is not in the schema")
    ts = _ms(ex, "transact_time_ms", "transactTime")
    fill: Fill | None = None
    if exec_type in _PMUS_FILL_TYPES:
        qty = _dec(ex.get("lastShares"), "lastShares")
        if qty <= 0:
            raise SchemaMismatch(f"fill execution with lastShares {qty}")
        if not order.observation.instrument_id:
            raise SchemaMismatch("fill execution whose order carries no marketSlug")
        aggressor = ex.get("aggressor")
        version = _revision_ns(ex.get("transactTime"))
        fill = Fill(
            venue=VenueKind.PMUS,
            order_id=order.observation.order_id,
            trade_id=_req_str(ex, "tradeId"),
            instrument_id=order.observation.instrument_id,
            yes_qty=order.side_sign * qty,
            yes_price=_amount(ex.get("lastPx"), "lastPx"),
            fee_assertions=_reported_fee(ex.get("commissionNotionalCollected"), "commissionNotionalCollected", amount_object=True, version=version),
            is_taker=aggressor if isinstance(aggressor, bool) else None,
            exchange_ts_ms=ts,
        )
    return PmusExecution(
        execution_id=str(ex.get("id") or ""),
        exec_type=exec_type,
        order=order,
        fill=fill,
        unsolicited_cancel_reason=str(ex.get("unsolicitedCancelReason") or ""),
        text=str(ex.get("text") or ""),
    )


def _pmus_error_reason(body: Any, status_code: int) -> str:
    if isinstance(body, Mapping):
        for d in body.get("details") or []:
            if isinstance(d, Mapping) and d.get("reason"):
                return str(d["reason"])
        if body.get("message"):
            return str(body["message"])
    return f"HTTP_{status_code}"


def decode_pmus_create_order_response(
    status_code: int, body: Any, *, requested_qty: Fraction, instrument_id: str
) -> OrderSubmission:
    """`POST /v2/orders`. 200 carries the order's events so far; 400/401/403/409/429 mean no fill exists."""
    if status_code in (400, 401, 403, 409, 429):
        return OrderSubmission(VenueKind.PMUS, SubmissionOutcome.REJECTED, None, reason=_pmus_error_reason(body, status_code))
    order_id = body.get("id") if isinstance(body, Mapping) else None
    order_id = order_id if isinstance(order_id, str) and order_id else None
    if status_code != 200:
        return OrderSubmission(VenueKind.PMUS, SubmissionOutcome.UNKNOWN, order_id, reason=_pmus_error_reason(body, status_code))
    if order_id is None:
        return OrderSubmission(VenueKind.PMUS, SubmissionOutcome.UNKNOWN, None, reason="200_WITHOUT_ORDER_ID")
    raw = body.get("executions")
    issues: set[str] = {"PENDING"} if body.get("pending") is True else set()
    if not isinstance(raw, list):
        raw = []
        issues.add("NO_EXECUTIONS_FIELD")

    observations = []
    fills: dict[str, Fill] = {}
    for entry in raw:
        try:
            if not isinstance(entry, Mapping):
                raise SchemaMismatch("execution: expected an object")
            order = decode_pmus_order(entry.get("order"), channel="post_order")
            obs = order.observation
            if obs.order_id != order_id or obs.instrument_id not in (None, instrument_id):
                raise SchemaMismatch("execution identifies a different order or instrument")
            observations.append(obs)
            fill = _decode_pmus_execution(entry, order).fill
        except SchemaMismatch as exc:
            issues.add(str(exc))
            continue
        if fill is not None:
            prior = fills.get(fill.trade_id)
            if prior is not None:
                if (prior.yes_qty, prior.yes_price) != (fill.yes_qty, fill.yes_price):
                    raise SchemaMismatch(f"conflicting execution terms for trade {fill.trade_id}")
                fill = replace(prior, fee_assertions=prior.fee_assertions | fill.fee_assertions)
            fills[fill.trade_id] = fill

    if not observations and not issues:
        issues.add("NO_EVENTS_READ")
    return OrderSubmission(
        VenueKind.PMUS, SubmissionOutcome.ACCEPTED, order_id, tuple(observations),
        fills=tuple(fills[k] for k in sorted(fills)), reason="; ".join(sorted(issues)) or None,
    )


def decode_pmus_get_order_response(status_code: int, body: Any, *, channel: str = "get_order") -> PmusOrder | None:
    """`GET /v2/order/{id}` or `/v1/order/{id}`. None means the venue says it has no such order."""
    if status_code == 404 or (isinstance(body, Mapping) and body.get("code") == 5 and "order" not in body):
        return None
    if status_code != 200:
        raise LookupUnavailable(f"order lookup returned HTTP {status_code}")
    if not isinstance(body, Mapping) or not isinstance(body.get("order"), Mapping):
        raise SchemaMismatch("order lookup: no `order` object in a 200 response")
    return decode_pmus_order(body["order"], channel=channel)


@dataclass(frozen=True, slots=True)
class PmusTradeActivity:
    fill: Fill
    order: PmusOrder
    exec_type: str
    unsolicited_cancel_reason: str


@dataclass(frozen=True, slots=True)
class UnrecognizedActivity:
    activity_type: str
    raw: Mapping[str, Any]


_PMUS_RESOLUTION_VALUE = {"POSITION_RESOLUTION_SIDE_LONG": Fraction(1), "POSITION_RESOLUTION_SIDE_SHORT": Fraction(0)}
_PMUS_CREDIT_KINDS = {
    "ACTIVITY_TYPE_ACCOUNT_DEPOSIT": ("deposit", 1),
    "ACTIVITY_TYPE_TAKER_FEE_REBATE": ("taker_fee_rebate", 1),
    "ACTIVITY_TYPE_REFERRAL_BONUS": ("referral_bonus", 1),
}


def decode_pmus_activity(act: Any) -> PmusTradeActivity | Settlement | CashEvent | UnrecognizedActivity:
    """One entry of `GET /v1/portfolio/activities`."""
    if not isinstance(act, Mapping):
        raise SchemaMismatch("activity: expected an object")
    kind = _req_str(act, "type")
    if kind == "ACTIVITY_TYPE_TRADE":
        tr = act.get("trade")
        if not isinstance(tr, Mapping) or not isinstance(tr.get("isAggressor"), bool):
            raise SchemaMismatch("trade activity without `trade.isAggressor`")
        ex = decode_pmus_execution(tr.get("aggressorExecution" if tr["isAggressor"] else "passiveExecution"), channel="activities")
        if ex.fill is None:
            raise SchemaMismatch(f"trade activity {tr.get('id')!r} whose execution is not a fill")
        if tr.get("id") and tr["id"] != ex.fill.trade_id:
            raise SchemaMismatch(f"trade {tr['id']!r} disagrees with its execution's tradeId {ex.fill.trade_id!r}")
        version = _revision_ns(tr.get("updateTime"))
        fill = replace(ex.fill, fee_assertions=frozenset(FeeAssertion(f.amount_usd, version) for f in ex.fill.fee_assertions))
        return PmusTradeActivity(fill=fill, order=ex.order, exec_type=ex.exec_type, unsolicited_cancel_reason=ex.unsolicited_cancel_reason)
    if kind == "ACTIVITY_TYPE_POSITION_RESOLUTION":
        pr = act.get("positionResolution")
        if not isinstance(pr, Mapping):
            raise SchemaMismatch("position resolution without a body")
        side = pr.get("side")
        if side not in _PMUS_RESOLUTION_VALUE:
            raise SchemaMismatch(f"resolution side {side!r} is not one we can price")
        return Settlement(VenueKind.PMUS, _req_str(pr, "marketSlug"), _PMUS_RESOLUTION_VALUE[side], _iso_ms(pr.get("updateTime")))
    if kind in _PMUS_CREDIT_KINDS:
        ch = act.get("accountBalanceChange")
        if not isinstance(ch, Mapping):
            raise SchemaMismatch(f"{kind} without `accountBalanceChange`")
        name, sign = _PMUS_CREDIT_KINDS[kind]
        status = _req_str(ch, "status")
        amount = _amount(ch.get("amount"), "amount")
        if amount < 0:
            raise SchemaMismatch("cash activity magnitude must be nonnegative")
        if status == "ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED":
            low = high = amount
        elif status == "ACCOUNT_BALANCE_CHANGE_STATUS_REJECTED":
            low = high = Fraction(0)
        elif status == "ACCOUNT_BALANCE_CHANGE_STATUS_PARTIALLY_REFUNDED":
            low, high = Fraction(0), amount
        elif status == "ACCOUNT_BALANCE_CHANGE_STATUS_PENDING":
            # Only identified advances establish posted cash. Preserve missing portions as bounds.
            advances = {}
            details = ch.get("transactions")
            complete = isinstance(details, list) and bool(details)
            for tr in details if isinstance(details, list) else ():
                if (not isinstance(tr, Mapping) or not isinstance(tr.get("transactionId"), str)
                        or not tr["transactionId"] or tr.get("advancedAmount") is None):
                    complete = False
                    continue
                advanced = _amount(tr["advancedAmount"], "advancedAmount")
                if advanced < 0:
                    raise SchemaMismatch("negative advance")
                advances.setdefault(tr["transactionId"], set()).add(advanced)
            low = sum((min(values) for values in advances.values()), Fraction(0))
            high = sum((max(values) for values in advances.values()), Fraction(0)) if complete else amount
            if low > amount or high > amount:
                raise SchemaMismatch("advances exceed the cash activity amount")
        else:
            raise SchemaMismatch(f"unrecognized account balance change status {status!r}")
        bounds = (low, high) if sign > 0 else (-high, -low)
        created = _revision_ns(ch.get("createTime"))
        return CashEvent(VenueKind.PMUS, _req_str(ch, "transactionId"), name, sign * amount, status, bounds,
                         created // 10**6 if created is not None else None, _revision_ns(ch.get("updateTime")))
    return UnrecognizedActivity(kind, act)


@dataclass(frozen=True, slots=True)
class PmusPrivateMessage:
    """One frame of `wss://api.polymarket.us/v1/ws/private`, decoded as far as the schema allows."""

    kind: str  # order_snapshot | order_update | position | balance_snapshot | balance_update | rfq_event | other
    orders: tuple[PmusOrder, ...] = ()
    issues: tuple[str, ...] = ()
    execution: PmusExecution | None = None
    rfq_event: str = ""
    payload: Mapping[str, Any] | None = None


@dataclass(frozen=True, slots=True)
class PmusQuoteObservation:
    quote_id: str
    rfq_id: str
    symbol: str | None
    status: str
    accepted_side: str | None
    accepted_qty: Fraction | None
    accepted_price: Fraction | None
    accepted_at_ms: int | None
    confirm_by_ms: int | None
    execution_at_ms: int | None
    confirmed_at_ms: int | None
    maker_order_id: str | None


def decode_pmus_quote(quote: Any) -> PmusQuoteObservation:
    """Read quote lifecycle evidence shared by the private stream and quote recovery."""
    if not isinstance(quote, Mapping):
        raise SchemaMismatch("RFQ quote: expected an object")
    quote_id, rfq_id, status = (_req_str(quote, key) for key in ("id", "rfqId", "status"))
    symbol = quote.get("symbol")
    if symbol is not None and not isinstance(symbol, str):
        raise SchemaMismatch("quote symbol: expected a string")
    if status not in {"QUOTE_STATUS_ACTIVE", "QUOTE_STATUS_ACCEPTED", "QUOTE_STATUS_CONFIRMED",
                      "QUOTE_STATUS_EXECUTED", "QUOTE_STATUS_DELETED"}:
        raise SchemaMismatch(f"unrecognized quote status {status!r}")
    side = quote.get("acceptedSide")
    if side not in (None, "SIDE_UNDEFINED", "SIDE_BUY", "SIDE_SELL"):
        raise SchemaMismatch(f"unrecognized quote acceptance side {side!r}")
    qty = price = None
    if side in ("SIDE_BUY", "SIDE_SELL"):
        stem = "buy" if side == "SIDE_BUY" else "sell"
        qty_key, price_key = stem + "QtyDecimal", stem + "Price"
        qty = _dec(quote[qty_key], qty_key) if quote.get(qty_key) not in (None, "") else None
        price = _dec(quote[price_key], price_key) if quote.get(price_key) not in (None, "") else None

    def ms(key: str) -> int | None:
        timestamp = _revision_ns(quote.get(key))
        return timestamp // 1_000_000 if timestamp is not None else None

    maker_order = quote.get("creatorOrderId")
    return PmusQuoteObservation(
        quote_id, rfq_id, symbol or None, status, side, qty, price, ms("acceptedTime"), ms("confirmationDeadline"),
        ms("executionDeadline"), ms("confirmedTime"), maker_order if isinstance(maker_order, str) and maker_order else None,
    )


def decode_pmus_private_message(msg: Any) -> PmusPrivateMessage:
    if not isinstance(msg, Mapping):
        raise SchemaMismatch("private stream frame: expected an object")
    if isinstance(msg.get("orderSubscriptionSnapshot"), Mapping):
        raw_orders = msg["orderSubscriptionSnapshot"].get("orders", [])
        if not isinstance(raw_orders, list):
            raise SchemaMismatch("order snapshot: expected orders array")
        orders = []
        issues = []
        for entry in raw_orders:
            try:
                orders.append(decode_pmus_order(entry, channel="ws_order_snapshot"))
            except SchemaMismatch as exc:
                issues.append(str(exc))
        return PmusPrivateMessage("order_snapshot", orders=tuple(orders), issues=tuple(issues))
    if isinstance(msg.get("orderSubscriptionUpdate"), Mapping):
        ex = msg["orderSubscriptionUpdate"].get("execution")
        if not isinstance(ex, Mapping):
            raise SchemaMismatch("order update: expected execution")
        order = decode_pmus_order(ex.get("order"), channel="ws_order_update")
        try:
            execution = _decode_pmus_execution(ex, order)
        except SchemaMismatch as exc:
            return PmusPrivateMessage("order_update", orders=(order,), issues=(str(exc),))
        return PmusPrivateMessage("order_update", orders=(order,), execution=execution)
    if isinstance(msg.get("positionSubscription"), Mapping):
        return PmusPrivateMessage("position", payload=msg["positionSubscription"])
    if isinstance(msg.get("accountBalancesSnapshot"), Mapping):
        return PmusPrivateMessage("balance_snapshot", payload=msg["accountBalancesSnapshot"])
    if isinstance(msg.get("accountBalancesUpdate"), Mapping):
        return PmusPrivateMessage("balance_update", payload=msg["accountBalancesUpdate"])
    if isinstance(msg.get("rfqEvent"), Mapping) and len(msg["rfqEvent"]) == 1:
        (name, payload), = msg["rfqEvent"].items()
        return PmusPrivateMessage("rfq_event", rfq_event=str(name), payload=payload if isinstance(payload, Mapping) else None)
    return PmusPrivateMessage("other", payload=msg)


def record_pmus_order_frame(ledger: ExecutionLedger, frame: Mapping[str, Any], recv_ms: int) -> None:
    """Persist the source frame and apply independently attributable account facts."""
    with ledger.transaction():
        obs_id = ledger.record_observation(VenueKind.PMUS, "ws_order", frame, recv_ts_ms=recv_ms)
        try:
            message = decode_pmus_private_message(frame)
        except SchemaMismatch:
            return
        for order in message.orders:
            ledger.record_order_observation(order.observation, obs_id=obs_id, recv_ts_ms=recv_ms)
        if message.execution is not None and message.execution.fill is not None:
            ledger.ingest_fill(message.execution.fill, obs_id=obs_id)


@dataclass(frozen=True, slots=True)
class PmusBalance:
    current_balance_usd: Fraction
    buying_power_usd: Fraction
    margin_requirement_usd: Fraction
    open_orders_usd: Fraction


def decode_pmus_balance(body: Any) -> PmusBalance:
    """`GET /v1/account/balances`."""
    bals = body.get("balances") if isinstance(body, Mapping) else None
    if not isinstance(bals, Sequence) or len(bals) != 1 or not isinstance(bals[0], Mapping):
        raise SchemaMismatch("balances: expected exactly one balance entry")
    b = bals[0]
    if b.get("currency") != "USD":
        raise SchemaMismatch(f"balance currency {b.get('currency')!r}")
    return PmusBalance(
        current_balance_usd=_dec(b.get("currentBalance"), "currentBalance"),
        buying_power_usd=_dec(b.get("buyingPower"), "buyingPower"),
        margin_requirement_usd=_dec(b.get("marginRequirement"), "marginRequirement"),
        open_orders_usd=_dec(b.get("openOrders"), "openOrders"),
    )


def decode_pmus_positions(body: Any) -> dict[str, Fraction]:
    """`GET /v1/portfolio/positions`: net YES position per market slug (decimal field)."""
    pos = body.get("positions") if isinstance(body, Mapping) else None
    if not isinstance(pos, Mapping):
        raise SchemaMismatch("positions: expected a map keyed by market slug")
    out: dict[str, Fraction] = {}
    for slug, entry in pos.items():
        if not isinstance(entry, Mapping):
            raise SchemaMismatch(f"position {slug!r}: expected an object")
        if entry.get("expired") is True:
            continue
        key = "netPositionDecimal" if entry.get("netPositionDecimal") is not None else "netPosition"
        out[str(slug)] = _dec(entry.get(key), key)
    return out


# --------------------------------------------------------------------------- #
# Kalshi
# --------------------------------------------------------------------------- #

_KALSHI_STATUS = {"resting", "canceled", "executed"}


def _kalshi_side_sign(obj: Mapping[str, Any], what: str) -> int:
    """`book_side` bid buys YES, ask sells YES; `outcome_side` names the contract acquired. They must agree."""
    book, outcome = obj.get("book_side"), obj.get("outcome_side")
    if (book, outcome) == ("bid", "yes"):
        return 1
    if (book, outcome) == ("ask", "no"):
        return -1
    raise SchemaMismatch(f"{what}: book_side {book!r} with outcome_side {outcome!r}")


def decode_kalshi_fill(f: Any) -> Fill:
    """One entry of `GET /portfolio/fills`."""
    if not isinstance(f, Mapping):
        raise SchemaMismatch("fill: expected an object")
    yes_price = _dec(f.get("yes_price_dollars"), "yes_price_dollars")
    if yes_price + _dec(f.get("no_price_dollars"), "no_price_dollars") != 1:
        raise SchemaMismatch("fill: yes and no prices do not sum to 1")
    qty = _dec(f.get("count_fp"), "count_fp")
    if qty <= 0:
        raise SchemaMismatch(f"fill with count {qty}")
    if not isinstance(f.get("is_taker"), bool):
        raise SchemaMismatch("fill without is_taker")
    ts = f.get("ts")
    return Fill(
        venue=VenueKind.KALSHI,
        order_id=_req_str(f, "order_id"),
        trade_id=_req_str(f, "trade_id"),
        instrument_id=_req_str(f, "ticker"),
        yes_qty=_kalshi_side_sign(f, "fill") * qty,
        yes_price=yes_price,
        fee_assertions=_reported_fee(f.get("fee_cost"), "fee_cost", amount_object=False),
        is_taker=f["is_taker"],
        exchange_ts_ms=int(ts) * 1000 if isinstance(ts, int) else _iso_ms(f.get("created_time")),
        exchange_index=f.get("exchange_index") if isinstance(f.get("exchange_index"), int) else None,
    )


def decode_kalshi_order(o: Any, *, channel: str = "get_order") -> tuple[OrderObservation, int]:
    """One order object of `GET /portfolio/orders[/{id}]`; returns the observation and the YES sign."""
    if not isinstance(o, Mapping):
        raise SchemaMismatch("order: expected an object")
    status = _req_str(o, "status")
    if status not in _KALSHI_STATUS:
        raise SchemaMismatch(f"order status {status!r} is not in the schema")
    initial = _dec(o.get("initial_count_fp"), "initial_count_fp")
    cum = _dec(o.get("fill_count_fp"), "fill_count_fp")
    leaves = _dec(o.get("remaining_count_fp"), "remaining_count_fp")
    if status == "resting":
        state = OrderLifecycleState.PARTIALLY_FILLED if cum > 0 else OrderLifecycleState.WORKING
    elif status == "executed":
        if leaves != 0:
            raise SchemaMismatch(f"order {o.get('order_id')}: executed with remaining {leaves}")
        state = OrderLifecycleState.FILLED
    else:
        state = OrderLifecycleState.CANCELED  # a cancelled order keeps whatever filled before the cancel
    cost = _dec(o.get("taker_fill_cost_dollars"), "taker_fill_cost_dollars") + _dec(o.get("maker_fill_cost_dollars"), "maker_fill_cost_dollars")
    sign = _kalshi_side_sign(o, "order")
    # Fill cost is quoted in the acquired contract's price; convert to the YES price.
    acquired_px = cost / cum if cum > 0 else None
    avg_yes_px = None if acquired_px is None else (acquired_px if sign > 0 else 1 - acquired_px)
    return (
        OrderObservation(
            venue=VenueKind.KALSHI,
            order_id=_req_str(o, "order_id"),
            state=state,
            requested_qty=initial,
            cum_qty=cum,
            leaves_qty=leaves,
            avg_px=avg_yes_px,
            fee_total_usd=_dec(o.get("taker_fees_dollars"), "taker_fees_dollars") + _dec(o.get("maker_fees_dollars"), "maker_fees_dollars"),
            exchange_ts_ms=_iso_ms(o.get("last_update_time")),
            channel=channel,
            instrument_id=_req_str(o, "ticker"),
            venue_state=status,
        ),
        sign,
    )


def decode_kalshi_create_order_response(
    status_code: int, body: Any, *, requested_qty: Fraction, instrument_id: str, immediate_or_cancel: bool,
    client_order_id: str | None = None,
) -> OrderSubmission:
    """`POST /portfolio/events/orders` (V2). The 201 body states counts, not trades: fills come from `/fills`."""
    if status_code in (400, 401, 403, 429):
        reason = str(body.get("message") or body.get("code") or f"HTTP_{status_code}") if isinstance(body, Mapping) else f"HTTP_{status_code}"
        return OrderSubmission(VenueKind.KALSHI, SubmissionOutcome.REJECTED, None, reason=reason)
    if status_code != 201 or not isinstance(body, Mapping):
        return OrderSubmission(VenueKind.KALSHI, SubmissionOutcome.UNKNOWN, None, reason=f"HTTP_{status_code}")
    if client_order_id is not None and body.get("client_order_id") != client_order_id:
        return OrderSubmission(VenueKind.KALSHI, SubmissionOutcome.UNKNOWN, None, reason="CLIENT_ORDER_ID_MISMATCH")
    order_id = body.get("order_id")
    if not isinstance(order_id, str) or not order_id:
        return OrderSubmission(VenueKind.KALSHI, SubmissionOutcome.UNKNOWN, None, reason="201_WITHOUT_ORDER_ID")
    try:
        cum = _dec(body.get("fill_count"), "fill_count")
        leaves = _dec(body.get("remaining_count"), "remaining_count")
        avg_px = _opt_dec(body, "average_fill_price")
    except SchemaMismatch as e:
        return OrderSubmission(VenueKind.KALSHI, SubmissionOutcome.ACCEPTED, order_id, reason=f"UNREADABLE_COUNTS:{e}")
    if cum < 0 or leaves < 0 or cum + leaves > requested_qty or (immediate_or_cancel and leaves != 0):
        return OrderSubmission(VenueKind.KALSHI, SubmissionOutcome.ACCEPTED, order_id, reason="INCONSISTENT_ORDER_COUNTS")
    if leaves > 0:
        state = OrderLifecycleState.PARTIALLY_FILLED if cum > 0 else OrderLifecycleState.WORKING
    elif cum >= requested_qty:
        state = OrderLifecycleState.FILLED
    elif immediate_or_cancel:
        state = OrderLifecycleState.CANCELED  # the unfilled remainder of an IOC is cancelled by the venue
    else:
        return OrderSubmission(VenueKind.KALSHI, SubmissionOutcome.ACCEPTED, order_id, reason="ZERO_REMAINING_SHORT_OF_REQUEST")
    ts = body.get("ts_ms")
    observation = OrderObservation(
        venue=VenueKind.KALSHI,
        order_id=order_id,
        state=state,
        requested_qty=requested_qty,
        cum_qty=cum,
        leaves_qty=leaves,
        avg_px=avg_px,
        fee_total_usd=Fraction(0) if cum == 0 else None,  # rounded fee averages do not establish cash postings
        exchange_ts_ms=ts if isinstance(ts, int) else None,
        channel="post_order",
        instrument_id=instrument_id,
        venue_state="",
    )
    return OrderSubmission(VenueKind.KALSHI, SubmissionOutcome.ACCEPTED, order_id, (observation,))


def decode_kalshi_settlement(s: Any) -> Settlement:
    """One entry of `GET /portfolio/settlements`."""
    if not isinstance(s, Mapping):
        raise SchemaMismatch("settlement: expected an object")
    value = _dec(s.get("value_dollars"), "value_dollars")
    if not (0 <= value <= 1):
        raise SchemaMismatch(f"settlement value {value} outside [0, 1]")
    return Settlement(VenueKind.KALSHI, _req_str(s, "ticker"), value, _iso_ms(s.get("settled_time")))


def decode_kalshi_deposit(d: Any) -> CashEvent:
    """One entry of `GET /portfolio/deposits`."""
    if not isinstance(d, Mapping) or any(type(d.get(k)) is not int or d[k] < 0 for k in ("amount_cents", "fee_cents")):
        raise SchemaMismatch("deposit: expected nonnegative integer amount_cents and fee_cents")
    status = _req_str(d, "status")
    if status not in {"pending", "applied", "failed", "returned"}:
        raise SchemaMismatch(f"unrecognized Kalshi deposit status {status!r}")
    created, final = d.get("created_ts"), d.get("finalized_ts")
    if type(created) is not int or (final is not None and type(final) is not int):
        raise SchemaMismatch("invalid Kalshi deposit timestamp")
    gross, fee = Fraction(d["amount_cents"], 100), Fraction(d["fee_cents"], 100)
    if status == "applied":
        bounds = (gross - fee, gross - fee)
    elif status == "pending":
        # The deposit record omits the amount of any immediate trading credit.
        bounds = (-fee, gross)
    else:
        bounds = (-fee, Fraction(0))
    return CashEvent(VenueKind.KALSHI, _req_str(d, "id"), "deposit", gross, status, bounds, created * 1000,
                     final * 10**9 if final is not None else None, pre_finalization=status == "pending")


@dataclass(frozen=True, slots=True)
class KalshiBalance:
    balance_usd: Fraction
    by_exchange_index: dict[int, Fraction]
    portfolio_value_usd: Fraction


def decode_kalshi_balance(body: Any) -> KalshiBalance:
    """`GET /portfolio/balance`: cash sits per exchange shard, and an order spends only its market's shard."""
    if not isinstance(body, Mapping):
        raise SchemaMismatch("balance: expected an object")
    breakdown = body.get("balance_breakdown")
    if not isinstance(breakdown, Sequence):
        raise SchemaMismatch("balance: no balance_breakdown")
    by_index: dict[int, Fraction] = {}
    for b in breakdown:
        if not isinstance(b, Mapping) or not isinstance(b.get("exchange_index"), int):
            raise SchemaMismatch("balance_breakdown entry without exchange_index")
        by_index[b["exchange_index"]] = _dec(b.get("balance"), "balance")
    total = _dec(body.get("balance_dollars"), "balance_dollars")
    if sum(by_index.values(), Fraction(0)) != total:
        raise SchemaMismatch("balance_breakdown does not sum to balance_dollars")
    return KalshiBalance(total, by_index, _dec(body.get("portfolio_value_dollars"), "portfolio_value_dollars"))


def decode_kalshi_positions(body: Any) -> dict[str, Fraction]:
    """`GET /portfolio/positions`: net YES position per market ticker."""
    mps = body.get("market_positions") if isinstance(body, Mapping) else None
    if not isinstance(mps, Sequence):
        raise SchemaMismatch("positions: no market_positions list")
    out: dict[str, Fraction] = {}
    for mp in mps:
        if not isinstance(mp, Mapping):
            raise SchemaMismatch("market position: expected an object")
        out[_req_str(mp, "ticker")] = _dec(mp.get("position_fp"), "position_fp")
    return out
