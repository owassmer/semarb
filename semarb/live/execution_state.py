"""Execution truth: venue-neutral facts, order knowledge as an interval, and the fill-keyed ledger.

One rule governs this module: a fact about an order or a position enters only as something a venue
said, and what the venue did not say stays unknown. Three consequences are built into the types.

1. A fill is identified by `(venue, order_id, trade_id)`. The ledger's fills are a grow-only set under
   that key, so the same execution arriving again (order response, private stream, activity feed) or
   in a different order leaves positions and cash unchanged.
2. Positions and cash are folds over fills, cash events and settlements. An order response moves that
   order's knowledge and nothing else.
3. What is known about an order's cumulative fill is an interval `[lo, hi]`
   (`SemArb.execution_refinement_monotone`): observations only raise `lo` and lower `hi`. "Unknown" is
   the interval `[known fills, requested]`; it is never the number zero.

Cash law for a binary YES instrument whose short side posts $1 of collateral per contract (checked to
the cent against Kalshi's own fills, settlements and balance in `tests/test_execution_truth.py`):

    cash_excl_collateral = cash events + sum over fills (-yes_qty * yes_price - fee) + sum over settled (N * v)
    short_collateral     = sum over open instruments max(0, -N)

Kalshi reports `balance = cash_excl_collateral - short_collateral`. Polymarket US reports
`currentBalance = cash_excl_collateral` and `marginRequirement = short_collateral` (gross, while
collateral return is off).
"""

from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass, field
import enum
from fractions import Fraction
import json
from pathlib import Path
import sqlite3
import time
from typing import Any, Iterable, Iterator, Mapping, Sequence

from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import FillInterval, PendingOrder, joint_worst_case_pnl

LEDGER_SCHEMA_VERSION = 6


class OrderLifecycleState(enum.Enum):
    """Order states the venues report, on one scale. `UNKNOWN` means no venue statement was read."""

    UNKNOWN = "unknown"
    PENDING = "pending"  # received by the venue, not yet on the book; may still be rejected
    WORKING = "working"
    PARTIALLY_FILLED = "partially_filled"
    REPLACED = "replaced"
    FILLED = "filled"
    EXPIRED = "expired"
    CANCELED = "canceled"
    REJECTED = "rejected"

    @property
    def is_terminal(self) -> bool:
        return self in _TERMINAL_STATES


_TERMINAL_STATES = frozenset(
    {
        OrderLifecycleState.FILLED,
        OrderLifecycleState.EXPIRED,
        OrderLifecycleState.CANCELED,
        OrderLifecycleState.REJECTED,
    }
)


class SubmissionOutcome(enum.Enum):
    NOT_SENT = "not_sent"  # local funding admission declined the instruction
    ACCEPTED = "accepted"  # the venue has the order
    REJECTED = "rejected"  # the venue refused it; no order exists and nothing filled
    UNKNOWN = "unknown"  # the request may or may not have created an order


@dataclass(frozen=True, slots=True)
class FeeAssertion:
    amount_usd: Fraction | None  # None when a reported fee cannot be valued in USD
    revision_ns: int | None = None


def _current_fees(assertions: Iterable[FeeAssertion]) -> frozenset[FeeAssertion]:
    facts = frozenset(assertions)
    latest = max((f.revision_ns for f in facts if f.revision_ns is not None), default=None)
    return frozenset(f for f in facts if f.revision_ns is None or f.revision_ns == latest)


@dataclass(frozen=True, slots=True)
class Fill:
    """One execution of one of our orders, as the venue reported it."""

    venue: VenueKind
    order_id: str
    trade_id: str
    instrument_id: str
    yes_qty: Fraction  # signed: positive bought YES, negative sold YES
    yes_price: Fraction
    fee_assertions: frozenset[FeeAssertion]  # signed, with negative amounts for rebates
    is_taker: bool | None
    exchange_ts_ms: int | None
    exchange_index: int | None = None
    book: str = "exchange"  # "exchange" | "paper" (a paper fill is a simulation and never ties out)

    def __post_init__(self) -> None:
        if not self.order_id or not self.trade_id or not self.instrument_id:
            raise ValueError("a Fill needs the venue's order_id, trade_id and instrument_id")
        if self.yes_qty == 0:
            raise ValueError("a Fill has a non-zero quantity")
        if self.book not in ("exchange", "paper"):
            raise ValueError(f"unknown book {self.book!r}")

    @property
    def fee_amounts(self) -> frozenset[Fraction]:
        current = _current_fees(self.fee_assertions)
        if any(f.amount_usd is None for f in current):
            return frozenset()
        return frozenset(f.amount_usd for f in current)

    @property
    def fee_usd(self) -> Fraction | None:
        amounts = self.fee_amounts
        return next(iter(amounts)) if len(amounts) == 1 else None

    @property
    def key(self) -> tuple[str, str, str]:
        return (self.venue.value, self.order_id, self.trade_id)


@dataclass(frozen=True, slots=True)
class OrderObservation:
    """One venue statement about an order. Any quantity the statement did not carry is None."""

    venue: VenueKind
    order_id: str
    state: OrderLifecycleState
    requested_qty: Fraction | None
    cum_qty: Fraction | None
    leaves_qty: Fraction | None
    avg_px: Fraction | None
    fee_total_usd: Fraction | None
    exchange_ts_ms: int | None
    channel: str
    instrument_id: str | None = None
    venue_state: str = ""
    reason: str = ""


@dataclass(frozen=True, slots=True)
class CashEvent:
    """A balance change that is not a trade: deposit, withdrawal, rebate, reward, transfer."""

    venue: VenueKind
    event_id: str
    kind: str
    amount_usd: Fraction | None  # signed face amount, independent of any advance or refund
    status: str
    posted: tuple[Fraction, Fraction]
    exchange_ts_ms: int | None  # source creation time
    revision_ns: int | None = None  # source update time, when present
    pre_finalization: bool = False  # a Kalshi pending deposit precedes its finalization

    def __post_init__(self) -> None:
        if not self.event_id or self.posted[0] > self.posted[1]:
            raise ValueError("cash evidence requires an identity and ordered posting bounds")


@dataclass(frozen=True, slots=True)
class Settlement:
    """A market's settlement value for one YES contract, in dollars (fractional values allowed)."""

    venue: VenueKind
    instrument_id: str
    yes_value: Fraction
    exchange_ts_ms: int | None


@dataclass(frozen=True, slots=True)
class OrderSubmission:
    """What one order request established."""

    venue: VenueKind
    outcome: SubmissionOutcome
    order_id: str | None
    observations: tuple[OrderObservation, ...] = ()
    fills: tuple[Fill, ...] = ()
    reason: str | None = None
    instruction_id: int | None = None
    recovered: bool = False

    @property
    def observation(self) -> OrderObservation | None:
        return merge_observations(self.observations)

    @property
    def state(self) -> OrderLifecycleState:
        if self.outcome is SubmissionOutcome.REJECTED:
            return OrderLifecycleState.REJECTED
        observation = self.observation
        return observation.state if observation is not None else OrderLifecycleState.UNKNOWN

    @property
    def confirmed_filled_qty(self) -> Fraction | None:
        """Cumulative fill the venue stated; zero for a rejection; None when it stated none."""
        if self.outcome in (SubmissionOutcome.NOT_SENT, SubmissionOutcome.REJECTED):
            return Fraction(0)
        observation = self.observation
        return observation.cum_qty if observation is not None else None

    @property
    def is_final(self) -> bool:
        """True iff no further fill can arrive on this request and the filled quantity is stated."""
        return self.outcome in (SubmissionOutcome.NOT_SENT, SubmissionOutcome.REJECTED) or (
            self.state.is_terminal and self.confirmed_filled_qty is not None
        )

    @property
    def has_complete_trade_detail(self) -> bool:
        """Unique trade quantities cover the same scope as the cumulative order statement."""
        return bool(self.fills) and sum(abs(f.yes_qty) for f in self.fills) == self.confirmed_filled_qty

    def _cumulative_amount(self, *, fee: bool) -> Fraction | None:
        quantity = self.confirmed_filled_qty
        if quantity is None:
            return None
        amounts = {o.fee_total_usd if fee else o.avg_px for o in self.observations if o.cum_qty == quantity}
        amounts.discard(None)
        return amounts.pop() if len(amounts) == 1 else None

    @property
    def avg_fill_price(self) -> Fraction | None:
        if self.has_complete_trade_detail:
            return sum(abs(f.yes_qty) * f.yes_price for f in self.fills) / sum(abs(f.yes_qty) for f in self.fills)
        return self._cumulative_amount(fee=False)

    @property
    def fee_amounts(self) -> frozenset[Fraction]:
        if self.outcome in (SubmissionOutcome.NOT_SENT, SubmissionOutcome.REJECTED):
            return frozenset({Fraction(0)})
        quantity = self.confirmed_filled_qty
        aggregates = [(o.fee_total_usd, o.exchange_ts_ms) for o in self.observations
                      if quantity is not None and o.cum_qty == quantity and o.fee_total_usd is not None]
        return _order_fee_amounts(self.fills if self.has_complete_trade_detail else (), aggregates)

    @property
    def fee_usd(self) -> Fraction | None:
        amounts = self.fee_amounts
        return next(iter(amounts)) if len(amounts) == 1 else None


def _order_fee_amounts(fills: Iterable[Fill], aggregates: Iterable[tuple[Fraction, int | None]]) -> frozenset[Fraction]:
    """Compare itemized fees with whole-order assertions covering exactly the same quantity."""
    trades = tuple(fills)
    amounts = set()
    if trades and all(f.fee_amounts for f in trades):
        amounts = {Fraction(0)}
        for trade in trades:
            amounts = {a + b for a in amounts for b in trade.fee_amounts}
    # The order clock is stored at millisecond precision. Within that tick both assertions survive.
    order_fees = _current_fees(FeeAssertion(a, t * 10**6 if t is not None else None) for a, t in aggregates)
    itemized = frozenset(amounts)
    for fee in order_fees:
        if fee.revision_ns is None or not itemized:
            amounts.add(fee.amount_usd)
            continue
        # A fresh timestamp on unchanged trade economics cannot retire a whole-order assertion.
        # Only supersede a total supported by the pre-correction trade amounts at its clock.
        prior_totals = {Fraction(0)}
        for trade in trades:
            prior = _current_fees(f for f in trade.fee_assertions
                                  if f.revision_ns is None or f.revision_ns < fee.revision_ns + 10**6)
            prior_amounts = {f.amount_usd for f in prior}
            if not prior_amounts or None in prior_amounts:
                prior_totals = set()
                break
            prior_totals = {a + b for a in prior_totals for b in prior_amounts}
        if fee.amount_usd not in prior_totals or prior_totals == itemized:
            amounts.add(fee.amount_usd)
    return frozenset(amounts)


@dataclass(frozen=True, slots=True)
class OrderKnowledge:
    """Everything observed about one order, merged; the cumulative fill as an interval."""

    venue: VenueKind
    order_id: str | None
    requested_qty: Fraction | None
    state: OrderLifecycleState
    stated_cum_qty: Fraction | None
    stated_leaves_qty: Fraction | None
    filled_by_trades: Fraction  # sum of |yes_qty| over this order's fills in the ledger
    observed_fill_floor: Fraction = Fraction(0)  # greatest cumulative count on any source statement

    @property
    def fill_interval(self) -> tuple[Fraction, Fraction | None]:
        """`[lo, hi]` for the cumulative fill; `hi` is None when nothing read so far bounds it."""
        lo = max(self.filled_by_trades, self.observed_fill_floor, self.stated_cum_qty or Fraction(0))
        if self.state.is_terminal and self.stated_cum_qty is not None:
            return (lo, lo)
        if self.state is OrderLifecycleState.REJECTED:
            return (lo, lo)
        if self.stated_cum_qty is not None and self.stated_leaves_qty is not None:
            return (lo, max(lo, self.stated_cum_qty + self.stated_leaves_qty))
        if self.requested_qty is not None:
            return (lo, max(lo, self.requested_qty))
        return (lo, None)

    @property
    def is_settled_knowledge(self) -> bool:
        lo, hi = self.fill_interval
        return hi is not None and lo == hi

    @property
    def unbacked_fill_qty(self) -> Fraction:
        """Quantity the venue says filled for which no trade record has been read yet."""
        return max(Fraction(0), self.fill_interval[0] - self.filled_by_trades)


def merge_observations(observations: Iterable[OrderObservation]) -> OrderObservation | None:
    """Select lifecycle evidence, keeping its cumulative quantity and remaining size together."""
    statements = tuple(observations)
    if not statements:
        return None
    identity = {(o.venue, o.order_id) for o in statements}
    if len(identity) != 1:
        raise ValueError("Order observations refer to different orders")
    # A venue can omit a field on one channel and supply it on another. Use a stable
    # ordering on the original records. Never promote a working count to a final count.
    def rank(o: OrderObservation) -> tuple:
        return (
            o.state.is_terminal, o.cum_qty if o.cum_qty is not None else -1,
            o.exchange_ts_ms if o.exchange_ts_ms is not None else -1,
            o.state is not OrderLifecycleState.UNKNOWN, o.state.value,
            o.leaves_qty is not None, o.channel, o.venue_state, o.reason,
            tuple((x is not None, x) for x in (o.requested_qty, o.leaves_qty, o.avg_px, o.fee_total_usd, o.instrument_id)),
        )
    return max(statements, key=rank)


# --------------------------------------------------------------------------- #
# Risk while an order's fill is an interval
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class UncertainOrderExposure:
    """One order whose fill is known only as an interval."""

    venue: VenueKind
    instrument_id: str
    side: str  # "buy_yes" | "sell_yes"
    limit_price: Fraction
    knowledge: OrderKnowledge
    fee_reserve_usd: Fraction | None = None
    closing: bool = False


@dataclass(frozen=True, slots=True)
class DualOutcomeRiskEnvelope:
    instrument_id: str
    confirmed_net_qty: Fraction
    min_possible_net_qty: Fraction
    max_possible_net_qty: Fraction
    worst_case_max_loss_usd: Fraction
    has_uncertain_orders: bool
    safe_to_unwind_qty: Fraction  # reducible in every outcome without flipping the position's sign


def compute_dual_outcome_risk(
    *,
    instrument_id: str,
    confirmed_net_qty: Number,
    pending_orders: Sequence[UncertainOrderExposure],
    yes_mark_price: Number = Fraction(1, 2),
    include_unapplied_prefixes: bool = False,
) -> DualOutcomeRiskEnvelope:
    """Position and loss bounds over every fill outcome the intervals allow (`jointCashInventory_min_exact`)."""
    base_q = as_fraction(confirmed_net_qty)
    mark = max(Fraction(0), min(Fraction(1), as_fraction(yes_mark_price)))
    min_q = max_q = base_q
    has_uncertain = False
    pending_for_inst: list[PendingOrder] = []
    for uo in pending_orders:
        if uo.instrument_id != instrument_id:
            continue
        lo_f, hi_raw = uo.knowledge.fill_interval
        if hi_raw is None:
            raise ValueError(f"order {uo.knowledge.order_id}: its fill has no known upper bound, so its risk has none")
        # `confirmed_net_qty` already holds the fills backed by trades; only the remainder is open.
        lo_f, hi_f = lo_f - uo.knowledge.filled_by_trades, hi_raw - uo.knowledge.filled_by_trades
        if include_unapplied_prefixes:
            lo_f = Fraction(0)  # funds/delivery may still be awaiting posting, even for a known execution
        if lo_f != hi_f:
            has_uncertain = True
        sign = Fraction(1) if uo.side == "buy_yes" else Fraction(-1)
        pending_for_inst.append(PendingOrder(contract_idx=0, sign=sign, price=uo.limit_price, fills=FillInterval(lo_f, hi_f)))
        if sign > 0:
            min_q += lo_f
            max_q += hi_f
        else:
            min_q -= hi_f
            max_q -= lo_f
    risk_y0 = joint_worst_case_pnl((base_q,), (mark,), (Fraction(0),), pending_for_inst)
    risk_y1 = joint_worst_case_pnl((base_q,), (mark,), (Fraction(1),), pending_for_inst)
    if min_q > 0 and max_q > 0:
        safe_unwind = min_q
    elif min_q < 0 and max_q < 0:
        safe_unwind = -max_q
    else:
        safe_unwind = Fraction(0)
    return DualOutcomeRiskEnvelope(
        instrument_id=instrument_id,
        confirmed_net_qty=base_q,
        min_possible_net_qty=min_q,
        max_possible_net_qty=max_q,
        worst_case_max_loss_usd=max(risk_y0.worst_loss, risk_y1.worst_loss),
        has_uncertain_orders=has_uncertain,
        safe_to_unwind_qty=safe_unwind,
    )


def gross_binary_funding_required(
    venue: VenueKind, positions: Mapping[str, Fraction], orders: Sequence[UncertainOrderExposure],
) -> Fraction:
    """Incremental spendable USD required over all fill prefixes under standalone $1 short collateral."""
    by_instrument: dict[str, list[UncertainOrderExposure]] = {}
    fees = Fraction(0)
    for order in orders:
        if order.venue != venue or order.fee_reserve_usd is None or order.fee_reserve_usd < 0:
            raise ValueError("Funding requires attributable venue and nonnegative commission bounds")
        by_instrument.setdefault(order.instrument_id, []).append(order)
        fees += order.fee_reserve_usd
    required = fees
    for instrument, exposures in by_instrument.items():
        net = positions.get(instrument, Fraction(0))
        risk = compute_dual_outcome_risk(instrument_id=instrument, confirmed_net_qty=net,
                                         pending_orders=exposures, yes_mark_price=0, include_unapplied_prefixes=True)
        # At a zero mark, the minimum of the two endpoint valuations charges max(0,-net)
        # dollars of collateral. The venue's reported buying power already excludes the current margin.
        required += max(Fraction(0), risk.worst_case_max_loss_usd - max(Fraction(0), -net))
    return required


# --------------------------------------------------------------------------- #
# The ledger
# --------------------------------------------------------------------------- #


def _enc(x: Fraction | None) -> str | None:
    return None if x is None else f"{x.numerator}/{x.denominator}"


def _dec(s: str | None) -> Fraction | None:
    return None if s is None else Fraction(s)


def _union_cash_ranges(ranges: Iterable[tuple[Fraction, Fraction]]) -> tuple[tuple[Fraction, Fraction], ...]:
    merged = []
    for low, high in sorted(ranges):
        if merged and low <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], high))
        else:
            merged.append((low, high))
    return tuple(merged)


@dataclass(frozen=True, slots=True)
class CashView:
    venue: VenueKind
    cash_event_ranges: tuple[tuple[Fraction, Fraction], ...]
    trade_cash_usd: Fraction  # sum of -yes_qty * yes_price over fills
    fee_amounts: frozenset[Fraction]  # possible totals across all orders in this book
    fills_with_unknown_fee: int
    settlement_cash_usd: Fraction  # sum of N * v over settled instruments
    short_collateral_usd: Fraction  # $1 per short YES contract on open instruments

    @property
    def cash_events_usd(self) -> Fraction | None:
        low, high = self.cash_event_ranges[0][0], self.cash_event_ranges[-1][1]
        return low if low == high else None

    @property
    def fees_usd(self) -> Fraction | None:
        return next(iter(self.fee_amounts)) if len(self.fee_amounts) == 1 else None

    @property
    def cash_excl_collateral_ranges(self) -> tuple[tuple[Fraction, Fraction], ...]:
        offset = self.trade_cash_usd + self.settlement_cash_usd
        return _union_cash_ranges((low + offset - fee, high + offset - fee)
                                  for fee in self.fee_amounts for low, high in self.cash_event_ranges)

    @property
    def cash_excl_collateral_usd(self) -> Fraction | None:
        ranges = self.cash_excl_collateral_ranges
        return ranges[0][0] if len(ranges) == 1 and ranges[0][0] == ranges[0][1] else None

    @property
    def cash_net_of_collateral_usd(self) -> Fraction | None:
        cash = self.cash_excl_collateral_usd
        return None if cash is None else cash - self.short_collateral_usd


@dataclass(frozen=True, slots=True)
class TieOut:
    """Ledger against the venue's own balance and positions. Differences are reported, never absorbed."""

    venue: VenueKind
    derived_balance_ranges: tuple[tuple[Fraction, Fraction], ...]
    exchange_balance_usd: Fraction
    position_diffs: tuple[tuple[str, Fraction, Fraction], ...]  # (instrument, ledger, exchange)
    fills_with_unknown_fee: int
    unbacked_fill_orders: tuple[str, ...]
    unidentified_instructions: tuple[int, ...]

    @property
    def derived_balance_usd(self) -> Fraction | None:
        ranges = self.derived_balance_ranges
        return ranges[0][0] if len(ranges) == 1 and ranges[0][0] == ranges[0][1] else None

    @property
    def cash_diff_ranges(self) -> tuple[tuple[Fraction, Fraction], ...]:
        return tuple((lo - self.exchange_balance_usd, hi - self.exchange_balance_usd)
                     for lo, hi in self.derived_balance_ranges)

    @property
    def cash_diff_usd(self) -> Fraction | None:
        return None if self.derived_balance_usd is None else self.derived_balance_usd - self.exchange_balance_usd

    @property
    def ok(self) -> bool:
        return (
            self.cash_diff_usd == 0
            and not self.position_diffs
            and self.fills_with_unknown_fee == 0
            and not self.unbacked_fill_orders
            and not self.unidentified_instructions
        )


class ExecutionLedger:
    """Append-only record of what the venues said, and the folds that read positions and cash from it.

    Tables: `instructions` holds authorized requests and their dispatch rights;
    `observations` holds raw venue messages with both clocks; `orders` joins order terms to their instructions as
    sent; `order_events` every statement about an order (so unfilled, cancelled and rejected orders are
    rows); `fills`, `cash_events` and `settlements` are grow-only sets keyed by venue IDs; `decisions`
    holds the action, the raw decision-time state, the alternatives and the assignment probability;
    `market_frames` holds book and print frames for instruments with a working order.
    """

    def __init__(self, db_path: str | Path) -> None:
        self.path = Path(db_path) if str(db_path) != ":memory:" else None
        if self.path is not None:
            self.path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(db_path), isolation_level=None)
        self.conn.execute("PRAGMA foreign_keys=ON")
        self.conn.execute("PRAGMA journal_mode=WAL;")
        self.conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS meta (key TEXT PRIMARY KEY, value TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS observations (
                obs_id INTEGER PRIMARY KEY AUTOINCREMENT,
                venue TEXT NOT NULL, channel TEXT NOT NULL,
                recv_ts_ms INTEGER NOT NULL, exchange_ts_ms INTEGER,
                http_status INTEGER, request_json TEXT, payload_json TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS fills (
                venue TEXT NOT NULL, order_id TEXT NOT NULL, trade_id TEXT NOT NULL,
                instrument_id TEXT NOT NULL, yes_qty TEXT NOT NULL, yes_price TEXT NOT NULL,
                is_taker INTEGER, exchange_ts_ms INTEGER, exchange_index INTEGER,
                book TEXT NOT NULL, obs_id INTEGER,
                PRIMARY KEY (venue, order_id, trade_id)
            );
            CREATE TABLE IF NOT EXISTS settlements (
                venue TEXT NOT NULL, instrument_id TEXT NOT NULL, yes_value TEXT NOT NULL,
                exchange_ts_ms INTEGER, obs_id INTEGER,
                PRIMARY KEY (venue, instrument_id)
            );
            CREATE TABLE IF NOT EXISTS decisions (
                decision_id INTEGER PRIMARY KEY AUTOINCREMENT,
                ts_ms INTEGER NOT NULL, policy TEXT NOT NULL, commit_sha TEXT NOT NULL,
                arm TEXT, assignment_prob TEXT,
                action_json TEXT NOT NULL, state_json TEXT NOT NULL, alternatives_json TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS market_frames (
                frame_id INTEGER PRIMARY KEY AUTOINCREMENT,
                venue TEXT NOT NULL, instrument_id TEXT NOT NULL,
                recv_ts_ms INTEGER NOT NULL, exchange_ts_ms INTEGER, payload_json TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_fills_instrument ON fills(venue, instrument_id);
            CREATE INDEX IF NOT EXISTS idx_frames_instrument ON market_frames(venue, instrument_id, recv_ts_ms);
            """
        )
        with self.transaction():
            version = self.conn.execute("SELECT value FROM meta WHERE key='schema_version'").fetchone()
            if version is not None and int(version[0]) not in (1, 2, 3, 4, 5, LEDGER_SCHEMA_VERSION):
                raise ValueError(f"Unsupported execution ledger schema {version[0]}")
            if version is not None and int(version[0]) == LEDGER_SCHEMA_VERSION:
                return
            self._initialize_fee_evidence()
            self._initialize_cash_events()
            if version and int(version[0]) in (4, 5):
                self.conn.execute("UPDATE meta SET value=? WHERE key='schema_version'", (str(LEDGER_SCHEMA_VERSION),))
                return
            decision_columns = {r[1] for r in self.conn.execute("PRAGMA table_info(decisions)")}
            if "authorization_key" not in decision_columns:
                self.conn.execute("ALTER TABLE decisions ADD COLUMN authorization_key TEXT")
            self.conn.execute("CREATE UNIQUE INDEX IF NOT EXISTS idx_decision_authorization ON decisions(authorization_key)")
            self.conn.execute("""CREATE TABLE instructions (
                instruction_id INTEGER PRIMARY KEY, decision_id INTEGER, instruction_slot TEXT, venue TEXT NOT NULL,
                method TEXT, path TEXT, request_json TEXT, client_key TEXT, target_order_id TEXT,
                dispatch_started INTEGER NOT NULL CHECK(dispatch_started IN (0,1)),
                UNIQUE(decision_id, instruction_slot), UNIQUE(instruction_id,venue))""")
            self.conn.execute("""CREATE TABLE order_terms (
                instruction_id INTEGER PRIMARY KEY, venue TEXT NOT NULL, order_id TEXT, instrument_id TEXT NOT NULL,
                side TEXT NOT NULL, limit_price TEXT NOT NULL, requested_qty TEXT NOT NULL, time_in_force TEXT NOT NULL,
                post_only INTEGER NOT NULL, book TEXT NOT NULL, submitted_recv_ts_ms INTEGER NOT NULL,
                submission_outcome TEXT, response_obs_id INTEGER, fee_reserve_usd TEXT, closing INTEGER NOT NULL,
                UNIQUE(venue,order_id), FOREIGN KEY(instruction_id,venue) REFERENCES instructions(instruction_id,venue))""")
            columns = {r[1] for r in self.conn.execute("PRAGMA table_info(orders)")}
            if columns:
                # Historical records retain their original identity and dispatch rights in the shared relation.
                def old(name: str, fallback: str = "NULL") -> str:
                    return f"o.{name}" if name in columns else fallback

                identity = old("instruction_id", "o.rowid")
                wire = old("request_json")
                self.conn.execute(f"""INSERT INTO instructions
                    (instruction_id,decision_id,instruction_slot,venue,method,path,request_json,client_key,dispatch_started)
                    SELECT {identity},o.decision_id,{old("instruction_slot")},o.venue,
                        CASE WHEN o.venue='pmus' AND {wire} IS NOT NULL THEN 'POST' END,
                        CASE WHEN o.venue='pmus' AND {wire} IS NOT NULL THEN '/v2/orders' END,
                        {wire},o.client_key,{old("dispatch_started","1")} FROM orders o""")
                fee = old("fee_reserve_usd", "json_extract(d.state_json,'$.fee_reserve_usd')")
                closing = old("closing", "coalesce(json_extract(d.state_json,'$.closing'),0)")
                self.conn.execute(f"""INSERT INTO order_terms SELECT {identity},o.venue,o.order_id,o.instrument_id,
                    o.side,o.limit_price,o.requested_qty,o.time_in_force,o.post_only,o.book,o.submitted_recv_ts_ms,
                    {old("submission_outcome")},{old("response_obs_id")},{fee},{closing}
                    FROM orders o LEFT JOIN decisions d ON d.decision_id=o.decision_id""")
                self.conn.execute("DROP TABLE orders")
            self.conn.execute("""CREATE UNIQUE INDEX idx_request_key ON instructions(venue,client_key)
                                 WHERE request_json IS NOT NULL""")
            self.conn.execute("""CREATE VIEW orders AS SELECT o.*, i.decision_id, i.instruction_slot,
                                 i.dispatch_started, i.request_json, i.client_key FROM order_terms o
                                 JOIN instructions i USING(instruction_id, venue)""")
            self.conn.execute("INSERT OR REPLACE INTO meta(key, value) VALUES ('schema_version', ?)",
                              (str(LEDGER_SCHEMA_VERSION),))

    @contextmanager
    def transaction(self, *, read_only: bool = False) -> Iterator[None]:
        """Serialize an evidence batch and commit its economic effects together."""
        if self.conn.in_transaction:
            yield
            return
        self.conn.execute("BEGIN" if read_only else "BEGIN IMMEDIATE")
        try:
            yield
            self.conn.commit()
        except BaseException:
            self.conn.rollback()
            raise

    def close(self) -> None:
        self.conn.close()

    # -- writes ---------------------------------------------------------------- #

    def record_observation(
        self,
        venue: VenueKind,
        channel: str,
        payload: Any,
        *,
        http_status: int | None = None,
        request: Any = None,
        recv_ts_ms: int | None = None,
        exchange_ts_ms: int | None = None,
    ) -> int:
        cur = self.conn.execute(
            "INSERT INTO observations(venue, channel, recv_ts_ms, exchange_ts_ms, http_status, request_json, payload_json)"
            " VALUES (?, ?, ?, ?, ?, ?, ?)",
            (
                venue.value,
                channel,
                int(time.time() * 1000) if recv_ts_ms is None else int(recv_ts_ms),
                exchange_ts_ms,
                http_status,
                None if request is None else json.dumps(request, sort_keys=True, default=str),
                json.dumps(payload, sort_keys=True, default=str),
            ),
        )
        return int(cur.lastrowid or 0)

    def record_order_intent(
        self, *, venue: VenueKind, client_key: str, decision_id: int, path: str, payload: Mapping[str, Any],
        instrument_id: str, side: str, limit_price: Fraction, requested_qty: Fraction,
        time_in_force: str, post_only: bool, book: str = "exchange", instruction_slot: str | None = None,
        dispatch_started: bool = True, fee_reserve_usd: Fraction | None = None, closing: bool = False,
        submitted_at_ms: int | None = None,
    ) -> int:
        if not client_key or side not in ("buy_yes", "sell_yes") or requested_qty <= 0:
            raise ValueError("Invalid order identity, side or quantity")
        with self.transaction():
            instruction = self.record_instruction(venue=venue, decision_id=decision_id, slot=instruction_slot,
                method="POST", path=path,
                payload=payload, client_key=client_key, dispatch_started=dispatch_started)
            self.conn.execute(
                """INSERT INTO order_terms(instruction_id,venue,instrument_id,side,limit_price,requested_qty,
                       time_in_force,post_only,book,submitted_recv_ts_ms,fee_reserve_usd,closing)
                   VALUES (?,?,?,?,?,?,?,?,?,?,?,?)""",
                (instruction, venue.value, instrument_id, side, _enc(limit_price), _enc(requested_qty),
                 time_in_force, int(post_only), book, time.time_ns() // 10**6 if submitted_at_ms is None else submitted_at_ms,
                 _enc(fee_reserve_usd), int(closing)),
            )
            return instruction

    def record_instruction(
        self, *, venue: VenueKind, decision_id: int, slot: str | None, method: str, path: str,
        payload: Mapping[str, Any], client_key: str | None = None, target_order_id: str | None = None,
        dispatch_started: bool = False,
    ) -> int:
        cur = self.conn.execute(
            """INSERT INTO instructions(decision_id,instruction_slot,venue,method,path,request_json,
                   client_key,target_order_id,dispatch_started) VALUES (?,?,?,?,?,?,?,?,?)""",
            (decision_id, slot, venue.value, method, path, json.dumps(dict(payload), sort_keys=True),
             client_key, target_order_id, int(dispatch_started)),
        )
        return int(cur.lastrowid)

    def decision_instruction(self, authorization_key: str, instruction_slot: str) -> sqlite3.Row | None:
        cursor = self.conn.cursor()
        cursor.row_factory = sqlite3.Row
        return cursor.execute(
            """SELECT d.decision_id, d.action_json, o.instruction_id, o.dispatch_started,
                      o.submission_outcome, o.request_json, o.client_key
               FROM decisions d LEFT JOIN orders o ON o.decision_id=d.decision_id AND o.instruction_slot=?
               WHERE d.authorization_key=?""", (instruction_slot, authorization_key),
        ).fetchone()

    def claim_dispatch(self, instruction_id: int) -> bool:
        """Only the transaction making this transition may transmit the instruction."""
        return self.conn.execute(
            """UPDATE instructions SET dispatch_started=1 WHERE instruction_id=? AND dispatch_started=0
               AND NOT EXISTS (SELECT 1 FROM order_terms o WHERE o.instruction_id=instructions.instruction_id
                               AND o.submission_outcome IS NOT NULL)""", (instruction_id,),
        ).rowcount == 1

    def release_unsent_siblings(self, instruction_id: int) -> None:
        self.conn.execute(
            """UPDATE order_terms SET submission_outcome='not_sent' WHERE submission_outcome IS NULL
               AND instruction_id IN (SELECT instruction_id FROM instructions WHERE dispatch_started=0
                   AND decision_id=(SELECT decision_id FROM instructions WHERE instruction_id=?))""", (instruction_id,),
        )

    def record_submission_result(self, instruction_id: int, sub: OrderSubmission, obs_id: int) -> None:
        with self.transaction():
            row = self.conn.execute("SELECT venue, order_id, submission_outcome FROM orders WHERE instruction_id=?",
                                    (instruction_id,)).fetchone()
            if row is None or row[0] != sub.venue.value or (row[1] and sub.order_id and row[1] != sub.order_id):
                raise ValueError(f"Submission does not identify instruction {instruction_id}")
            if row[2] in ("accepted", "rejected") and sub.outcome.value not in (row[2], "unknown"):
                raise ValueError(f"Conflicting submission outcome for instruction {instruction_id}")
            self.conn.execute(
                """UPDATE order_terms SET order_id=COALESCE(order_id, ?), submission_outcome=?, response_obs_id=?
                   WHERE instruction_id=?""",
                (sub.order_id, row[2] if sub.outcome is SubmissionOutcome.UNKNOWN and row[2] else sub.outcome.value,
                 obs_id, instruction_id),
            )
            self.ingest_submission(sub, obs_id=obs_id)

    def record_order_observation(self, obs: OrderObservation, *, obs_id: int | None = None, recv_ts_ms: int | None = None) -> bool:
        cur = self.conn.execute(
            "INSERT OR IGNORE INTO order_events(venue, order_id, channel, state, venue_state, requested_qty, cum_qty,"
            " leaves_qty, avg_px, fee_total_usd, exchange_ts_ms, recv_ts_ms, obs_id, instrument_id, reason)"
            " VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (
                obs.venue.value,
                obs.order_id,
                obs.channel,
                obs.state.value,
                obs.venue_state,
                _enc(obs.requested_qty),
                _enc(obs.cum_qty),
                _enc(obs.leaves_qty),
                _enc(obs.avg_px),
                _enc(obs.fee_total_usd),
                obs.exchange_ts_ms,
                int(time.time() * 1000) if recv_ts_ms is None else int(recv_ts_ms),
                obs_id,
                obs.instrument_id,
                obs.reason,
            ),
        )
        return cur.rowcount > 0

    def ingest_fill(self, fill: Fill, *, obs_id: int | None = None) -> bool:
        with self.transaction():
            return self._ingest_fill(fill, obs_id)

    def _ingest_fill(self, fill: Fill, obs_id: int | None) -> bool:
        row = self.conn.execute(
            "SELECT instrument_id,yes_qty,yes_price,book FROM fills WHERE venue=? AND order_id=? AND trade_id=?", fill.key
        ).fetchone()
        if row is not None:
            if (row[0], Fraction(row[1]), Fraction(row[2]), row[3]) != (fill.instrument_id, fill.yes_qty, fill.yes_price, fill.book):
                raise ValueError(f"venue restated fill {fill.key} with different terms")
        else:
            self.conn.execute("""INSERT INTO fills(venue,order_id,trade_id,instrument_id,yes_qty,yes_price,
                is_taker,exchange_ts_ms,exchange_index,book,obs_id) VALUES(?,?,?,?,?,?,?,?,?,?,?)""",
                (*fill.key, fill.instrument_id, _enc(fill.yes_qty), _enc(fill.yes_price), fill.is_taker,
                 fill.exchange_ts_ms, fill.exchange_index, fill.book, obs_id))
        self.conn.executemany("INSERT OR IGNORE INTO fill_fees VALUES(?,?,?,?,?,?)",
                              [(*fill.key, _enc(f.amount_usd), f.revision_ns, obs_id) for f in fill.fee_assertions])
        return row is None

    def _initialize_fee_evidence(self) -> None:
        old_events = self.conn.execute("SELECT 1 FROM sqlite_master WHERE type='index' AND tbl_name='order_events' AND sql IS NULL").fetchone()
        if old_events:
            self.conn.execute("ALTER TABLE order_events RENAME TO previous_order_events")
        self.conn.execute("""CREATE TABLE IF NOT EXISTS order_events (
                event_id INTEGER PRIMARY KEY AUTOINCREMENT,
                venue TEXT NOT NULL, order_id TEXT NOT NULL, channel TEXT NOT NULL,
                state TEXT NOT NULL, venue_state TEXT NOT NULL, requested_qty TEXT,
                cum_qty TEXT, leaves_qty TEXT, avg_px TEXT, fee_total_usd TEXT,
                exchange_ts_ms INTEGER, recv_ts_ms INTEGER NOT NULL, obs_id INTEGER,
                instrument_id TEXT, reason TEXT NOT NULL
            )""")
        self.conn.execute("""CREATE UNIQUE INDEX IF NOT EXISTS order_assertion ON order_events(
            venue,order_id,channel,state,venue_state,ifnull(requested_qty,''),ifnull(cum_qty,''),
            ifnull(leaves_qty,''),ifnull(avg_px,''),ifnull(fee_total_usd,''),ifnull(exchange_ts_ms,''),
            ifnull(instrument_id,''),reason)""")
        if old_events:
            self.conn.execute("INSERT OR IGNORE INTO order_events SELECT * FROM previous_order_events ORDER BY event_id")
            self.conn.execute("DROP TABLE previous_order_events")
        self.conn.execute("""CREATE TABLE IF NOT EXISTS fill_fees(
            venue TEXT NOT NULL,order_id TEXT NOT NULL,trade_id TEXT NOT NULL,fee_usd TEXT,
            revision_ns INTEGER,obs_id INTEGER,FOREIGN KEY(venue,order_id,trade_id) REFERENCES fills(venue,order_id,trade_id))""")
        self.conn.execute("""CREATE UNIQUE INDEX IF NOT EXISTS fill_fee_assertion ON fill_fees(
            venue,order_id,trade_id,ifnull(revision_ns,''),ifnull(fee_usd,''))""")
        if "fee_usd" not in {r[1] for r in self.conn.execute("PRAGMA table_info(fills)")}:
            return
        from semarb.live.venue_schema import (SchemaMismatch, decode_kalshi_fill, decode_pmus_activity,
                                              decode_pmus_execution, decode_pmus_private_message)
        prior = {tuple(row[:3]): row[3:] for row in self.conn.execute(
            "SELECT venue,order_id,trade_id,instrument_id,yes_qty,yes_price,book,fee_usd FROM fills")}
        restored = set()
        for obs, venue, channel, payload in self.conn.execute("""SELECT obs_id,venue,channel,payload_json FROM observations
                WHERE channel IN ('activities','post_order','ws_order','cancel_read','fills') AND (http_status=200 OR http_status IS NULL)"""):
            body = json.loads(payload)
            if not isinstance(body, dict):
                continue
            if venue == "pmus" and channel == "activities":
                records = body.get("activities", [body])
            elif venue == "pmus" and channel == "post_order":
                records = body.get("executions", [])
            elif venue == "pmus" and channel == "ws_order":
                records = [body]
            elif venue == "kalshi":
                records = body.get("fills", [body] if channel == "fills" else [])
            else:
                continue
            for record in records if isinstance(records, list) else ():
                try:
                    if venue == "kalshi":
                        fill = decode_kalshi_fill(record)
                    elif channel == "activities":
                        if not isinstance(record, dict) or record.get("type") != "ACTIVITY_TYPE_TRADE":
                            continue
                        fill = decode_pmus_activity(record).fill
                    elif channel == "ws_order":
                        execution = decode_pmus_private_message(record).execution
                        fill = execution.fill if execution else None
                    else:
                        fill = decode_pmus_execution(record, channel=channel).fill
                except SchemaMismatch:
                    continue
                if fill is None or fill.key not in prior:
                    continue
                instrument, qty, price, book, _ = prior[fill.key]
                if (instrument, Fraction(qty), Fraction(price), book) != (fill.instrument_id, fill.yes_qty, fill.yes_price, fill.book):
                    continue
                self._ingest_fill(fill, obs)
                restored.update((*fill.key, f.amount_usd) for f in fill.fee_assertions)
        for key, (_, _, _, _, old_fee) in prior.items():
            if old_fee is not None and (*key, Fraction(old_fee)) not in restored:
                self.conn.execute("INSERT OR IGNORE INTO fill_fees VALUES(?,?,?,?,NULL,NULL)", (*key, old_fee))
        self.conn.execute("ALTER TABLE fills DROP COLUMN fee_usd")

    def _initialize_cash_events(self) -> None:
        columns = {r[1] for r in self.conn.execute("PRAGMA table_info(cash_events)")}
        if "posted_low" in columns:
            return
        if columns:
            self.conn.execute("ALTER TABLE cash_events RENAME TO previous_cash_events")
        self.conn.execute("""CREATE TABLE cash_events (
            venue TEXT NOT NULL,event_id TEXT NOT NULL,kind TEXT NOT NULL,amount_usd TEXT,status TEXT NOT NULL,
            posted_low TEXT NOT NULL,posted_high TEXT NOT NULL,exchange_ts_ms INTEGER,revision_ns INTEGER,
            pre_finalization INTEGER NOT NULL,obs_id INTEGER)""")
        self.conn.execute("""CREATE UNIQUE INDEX cash_assertion ON cash_events(
            venue,event_id,kind,status,ifnull(amount_usd,''),posted_low,posted_high,
            revision_ns IS NULL,ifnull(revision_ns,0),pre_finalization)""")
        if not columns:
            return
        # Earlier ledgers overwrote the projection. Re-decode every retained source assertion when available.
        from semarb.live.venue_schema import SchemaMismatch, decode_pmus_activity, decode_kalshi_deposit
        restored = set()
        for obs, venue, channel, raw in self.conn.execute("""SELECT obs_id,venue,channel,payload_json FROM observations
                WHERE channel IN ('activities','deposit','deposits') ORDER BY obs_id"""):
            body = json.loads(raw)
            if isinstance(body, dict):
                records = body.get("deposits" if venue == "kalshi" else "activities", [body])
            else:
                records = body
            if not isinstance(records, list):
                continue
            for record in records:
                try:
                    ev = decode_kalshi_deposit(record) if venue == "kalshi" else decode_pmus_activity(record)
                except SchemaMismatch:
                    continue
                if isinstance(ev, CashEvent):
                    self.ingest_cash_event(ev, obs_id=obs)
                    key = (venue, ev.event_id, ev.kind, ev.status)
                    # v4 stored the face value for an uncredited activity and the
                    # posted value for an advance or a deposit net of its fee.
                    restored.add((*key, ev.amount_usd))
                    if ev.posted[0] == ev.posted[1]:
                        restored.add((*key, ev.posted[0]))
                    if ev.venue is VenueKind.KALSHI:
                        restored.add((*key, Fraction(record["amount_cents"] - record["fee_cents"], 100)))
        for venue, eid, kind, amount, status, credited, ts in self.conn.execute(
                "SELECT venue,event_id,kind,amount_usd,status,credited,exchange_ts_ms FROM previous_cash_events"):
            amount = Fraction(amount)
            paid = amount if credited else Fraction(0)
            bounds = (paid, paid)
            if (venue, eid, kind, status, amount) in restored:
                continue
            # v4 retained only the advanced amount on pending PMUS deposits and only one of Kalshi's two clocks.
            nominal = None if venue == "pmus" and status.endswith("_PENDING") and credited else amount
            if venue == "pmus" and not credited and status.endswith(("_PENDING", "_PARTIALLY_REFUNDED")):
                bounds = (min(amount, 0), max(amount, 0))
            kalshi = venue == "kalshi" and kind == "deposit"
            if kalshi and status == "pending" and amount >= 0:
                bounds = (Fraction(0), amount)
            # v4 kept the first receipt pointer when a later packet overwrote the amount or status.
            self.ingest_cash_event(CashEvent(VenueKind(venue), eid, kind, nominal, status, bounds,
                ts if not kalshi or status == "pending" else None, pre_finalization=kalshi and status == "pending"))
        self.conn.execute("DROP TABLE previous_cash_events")

    def ingest_cash_event(self, ev: CashEvent, *, obs_id: int | None = None) -> bool:
        cur = self.conn.execute("""INSERT INTO cash_events
            (venue,event_id,kind,amount_usd,status,posted_low,posted_high,exchange_ts_ms,revision_ns,pre_finalization,obs_id)
            VALUES (?,?,?,?,?,?,?,?,?,?,?) ON CONFLICT DO NOTHING""",
            (ev.venue.value, ev.event_id, ev.kind, _enc(ev.amount_usd), ev.status, _enc(ev.posted[0]), _enc(ev.posted[1]),
             ev.exchange_ts_ms, ev.revision_ns, int(ev.pre_finalization), obs_id))
        return cur.rowcount == 1

    def cash_postings(self, venue: VenueKind, *, kind: str | None = None, as_of_ns: int | None = None
                      ) -> dict[str, tuple[tuple[Fraction, Fraction], ...]]:
        # Undated assertions are incomparable. Only dated assertions establish a historical source cut.
        rows = self.conn.execute("""WITH eligible AS (
            SELECT e.* FROM cash_events e
            WHERE e.venue=? AND (? IS NULL OR e.kind=?) AND (? IS NULL OR e.revision_ns<=?))
            SELECT e.event_id,e.posted_low,e.posted_high FROM eligible e
            WHERE NOT EXISTS (SELECT 1 FROM eligible n WHERE n.event_id=e.event_id AND n.kind=e.kind
                AND (n.pre_finalization < e.pre_finalization OR
                    (n.pre_finalization=e.pre_finalization AND n.revision_ns > e.revision_ns)))
            ORDER BY e.event_id""", (venue.value, kind, kind, as_of_ns, as_of_ns))
        amounts = {}
        for eid, low, high in rows:
            amounts.setdefault(eid, []).append((Fraction(low), Fraction(high)))
        return {eid: _union_cash_ranges(ranges) for eid, ranges in amounts.items()}

    def cash_change_since(
        self, venue: VenueKind, kind: str, opening_window_ns: tuple[int, int] | None,
        closing_window_ns: tuple[int, int] | None = None, *, opening_amount: Fraction | None = None,
    ) -> tuple[Fraction | None, tuple[tuple[Fraction, Fraction], ...], int]:
        """Compare postings at two balance reads. The same revision has the same value at both reads."""
        zero = ((Fraction(0), Fraction(0)),)
        current = self.cash_postings(venue, kind=kind)
        revisions = {eid: set() for eid in current}
        created = {}
        for eid, born, revision in self.conn.execute(
                "SELECT event_id, exchange_ts_ms, revision_ns FROM cash_events WHERE venue=? AND kind=?", (venue.value, kind)):
            revisions[eid].add(revision)
            created.setdefault(eid, set()).add(born)

        # Every transaction sees the same instant within a balance read.
        changes = {t for times in revisions.values() for t in times if t is not None}
        changes.update(ms * 10**6 for times in created.values() for ms in times if ms is not None)
        def cuts(window):
            if window is None:
                return [None]
            start, end = window
            return [start, *sorted(t for t in changes if start < t <= end)]

        snapshots = {}
        def snapshot(point):
            if point not in snapshots:
                snapshots[point] = current if point is None else self.cash_postings(venue, kind=kind, as_of_ns=point)
            return snapshots[point]

        def posting(eid, point):
            times = revisions[eid]
            if point is None:
                return ("latest" if None in times else max(times)), current[eid]
            if None not in created[eid] and min(created[eid]) * 10**6 > point:
                return "unborn", zero
            levels = snapshot(point).get(eid)
            if levels is None or None in times:
                return None, ()
            return max(t for t in times if t <= point), levels

        fixed = opening_amount is not None or opening_window_ns is None
        fixed_amount = opening_amount or Fraction(0)
        same_read = not fixed and opening_window_ns == closing_window_ns
        opening_totals = []
        changes_in_cash = []
        for before in cuts(None if fixed else opening_window_ns):
            for after in ([before] if same_read else cuts(closing_window_ns)):
                if before is not None and after is not None and after < before:
                    continue
                baseline = fixed_amount
                deltas = ((-fixed_amount, -fixed_amount),)
                for eid in current:
                    old_epoch, prior = ("unborn", zero) if fixed else posting(eid, before)
                    new_epoch, now = posting(eid, after)
                    if baseline is not None and len(prior) == 1 and prior[0][0] == prior[0][1]:
                        baseline += prior[0][0]
                    else:
                        baseline = None
                    if same_read:
                        continue
                    if not prior or not now:
                        return opening_amount, (), len(current)
                    if old_epoch != new_epoch:
                        diff = _union_cash_ranges((a - d, b - c) for a, b in now for c, d in prior)
                        deltas = _union_cash_ranges((a + c, b + d) for a, b in deltas for c, d in diff)
                opening_totals.append(baseline)
                changes_in_cash.extend(deltas)
        opening = opening_totals[0] if opening_totals and len(set(opening_totals)) == 1 else None
        return opening, _union_cash_ranges(changes_in_cash), len(current)

    def ingest_settlement(self, s: Settlement, *, obs_id: int | None = None) -> bool:
        row = self.conn.execute(
            "SELECT yes_value FROM settlements WHERE venue = ? AND instrument_id = ?", (s.venue.value, s.instrument_id)
        ).fetchone()
        if row is not None:
            if _dec(row[0]) != s.yes_value:
                raise ValueError(f"venue restated settlement of {s.instrument_id}: {row[0]} then {s.yes_value}")
            return False
        self.conn.execute(
            "INSERT INTO settlements(venue, instrument_id, yes_value, exchange_ts_ms, obs_id) VALUES (?, ?, ?, ?, ?)",
            (s.venue.value, s.instrument_id, _enc(s.yes_value), s.exchange_ts_ms, obs_id),
        )
        return True

    def ingest_submission(self, sub: OrderSubmission, *, obs_id: int | None = None) -> None:
        row = self.conn.execute("SELECT recv_ts_ms FROM observations WHERE obs_id=?", (obs_id,)).fetchone()
        received = row[0] if row is not None else None
        for observation in sub.observations:
            self.record_order_observation(observation, obs_id=obs_id, recv_ts_ms=received)
        for f in sub.fills:
            self.ingest_fill(f, obs_id=obs_id)

    def record_decision(
        self,
        *,
        policy: str,
        commit_sha: str,
        action: Mapping[str, Any],
        state: Mapping[str, Any],
        alternatives: Sequence[Mapping[str, Any]] = (),
        arm: str | None = None,
        assignment_prob: Fraction | None = None,
        ts_ms: int | None = None,
        authorization_key: str | None = None,
    ) -> int:
        cur = self.conn.execute(
            "INSERT INTO decisions(ts_ms, policy, commit_sha, arm, assignment_prob, action_json, state_json, alternatives_json, authorization_key)"
            " VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
            (
                int(time.time() * 1000) if ts_ms is None else int(ts_ms),
                policy,
                commit_sha,
                arm,
                _enc(assignment_prob),
                json.dumps(dict(action), sort_keys=True, default=str),
                json.dumps(dict(state), sort_keys=True, default=str),
                json.dumps([dict(a) for a in alternatives], sort_keys=True, default=str), authorization_key,
            ),
        )
        return int(cur.lastrowid or 0)

    def record_market_frame(
        self, venue: VenueKind, instrument_id: str, payload: Any, *, recv_ts_ms: int, exchange_ts_ms: int | None = None
    ) -> None:
        self.conn.execute(
            "INSERT INTO market_frames(venue, instrument_id, recv_ts_ms, exchange_ts_ms, payload_json) VALUES (?, ?, ?, ?, ?)",
            (venue.value, instrument_id, int(recv_ts_ms), exchange_ts_ms, json.dumps(payload, sort_keys=True, default=str)),
        )

    # -- reads (pure folds) ---------------------------------------------------- #

    def fills(self, venue: VenueKind, *, book: str = "exchange", order_id: str | None = None) -> list[Fill]:
        rows = self.conn.execute("""
            SELECT f.order_id,f.trade_id,f.instrument_id,f.yes_qty,f.yes_price,f.is_taker,
                   f.exchange_ts_ms,f.exchange_index,f.book,fee.trade_id,fee.fee_usd,fee.revision_ns
            FROM fills f LEFT JOIN fill_fees fee USING(venue,order_id,trade_id)
            WHERE f.venue=? AND f.book=?""" + (" AND f.order_id=?" if order_id is not None else "")
            + " ORDER BY f.exchange_ts_ms,f.order_id,f.trade_id",
            (venue.value, book, order_id) if order_id is not None else (venue.value, book))
        grouped = {}
        for *trade, fee_trade, fee, revision in rows:
            assertions = grouped.setdefault(tuple(trade), set())
            if fee_trade is not None:
                assertions.add(FeeAssertion(_dec(fee), revision))
        return [Fill(venue, oid, tid, instrument, Fraction(qty), Fraction(price), frozenset(assertions),
                     None if taker is None else bool(taker), ts, index, source_book)
                for (oid, tid, instrument, qty, price, taker, ts, index, source_book), assertions in grouped.items()]

    def settlements(self, venue: VenueKind) -> dict[str, Fraction]:
        return {
            r[0]: Fraction(r[1])
            for r in self.conn.execute("SELECT instrument_id, yes_value FROM settlements WHERE venue = ?", (venue.value,))
        }

    def net_positions(self, venue: VenueKind, *, book: str = "exchange", include_settled: bool = False) -> dict[str, Fraction]:
        """Net YES position per instrument from fills alone; settled instruments drop out by default."""
        net: dict[str, Fraction] = {}
        for f in self.fills(venue, book=book):
            net[f.instrument_id] = net.get(f.instrument_id, Fraction(0)) + f.yes_qty
        settled = set() if include_settled else set(self.settlements(venue))
        return {k: v for k, v in net.items() if (include_settled or k not in settled) and (include_settled or v != 0)}

    def cash(self, venue: VenueKind, *, book: str = "exchange") -> CashView:
        with self.transaction(read_only=True):
            return self._cash_snapshot(venue, book)

    def _order_fee_assertions(
        self, venue: VenueKind, order_id: str | None = None,
    ) -> dict[tuple[str, Fraction], list[tuple[Fraction, int | None]]]:
        by_scope = {}
        rows = self.conn.execute(
            """SELECT order_id,cum_qty,fee_total_usd,exchange_ts_ms FROM order_events
               WHERE venue=? AND cum_qty IS NOT NULL AND fee_total_usd IS NOT NULL"""
            + (" AND order_id=?" if order_id is not None else ""),
            (venue.value, order_id) if order_id is not None else (venue.value,),
        )
        for oid, quantity, fee, clock in rows:
            by_scope.setdefault((oid, Fraction(quantity)), []).append((Fraction(fee), clock))
        return by_scope

    def _cash_snapshot(self, venue: VenueKind, book: str) -> CashView:
        fills = self.fills(venue, book=book)
        settled = self.settlements(venue)
        net: dict[str, Fraction] = {}
        trade_cash = Fraction(0)
        by_order = {}
        aggregate_fees = self._order_fee_assertions(venue) if book == "exchange" else {}
        unknown_fee = 0
        for f in fills:
            net[f.instrument_id] = net.get(f.instrument_id, Fraction(0)) + f.yes_qty
            trade_cash -= f.yes_qty * f.yes_price
            unknown_fee += f.fee_usd is None
            by_order.setdefault(f.order_id, []).append(f)
        fees = {Fraction(0)}
        for oid, trades in by_order.items():
            qty = sum(abs(f.yes_qty) for f in trades)
            supported = _order_fee_amounts(trades, aggregate_fees.get((oid, qty), ()))
            fees = {a + b for a in fees for b in supported}

        ranges = ((Fraction(0), Fraction(0)),)
        if book == "exchange":
            for alternatives in self.cash_postings(venue).values():
                ranges = _union_cash_ranges((a + c, b + d) for a, b in ranges for c, d in alternatives)
        return CashView(
            venue=venue,
            cash_event_ranges=ranges,
            trade_cash_usd=trade_cash,
            fee_amounts=frozenset(fees),
            fills_with_unknown_fee=unknown_fee,
            settlement_cash_usd=sum((n * settled[i] for i, n in net.items() if i in settled), Fraction(0)),
            short_collateral_usd=sum((max(Fraction(0), -n) for i, n in net.items() if i not in settled), Fraction(0)),
        )

    def order_observations(self, venue: VenueKind, order_id: str) -> tuple[OrderObservation, ...]:
        rows = self.conn.execute(
            "SELECT channel, state, venue_state, requested_qty, cum_qty, leaves_qty, avg_px, fee_total_usd, exchange_ts_ms,"
            " instrument_id, reason FROM order_events WHERE venue = ? AND order_id = ?",
            (venue.value, order_id),
        ).fetchall()
        return tuple(
            OrderObservation(
                venue=venue,
                order_id=order_id,
                state=OrderLifecycleState(r[1]),
                requested_qty=_dec(r[3]),
                cum_qty=_dec(r[4]),
                leaves_qty=_dec(r[5]),
                avg_px=_dec(r[6]),
                fee_total_usd=_dec(r[7]),
                exchange_ts_ms=r[8],
                channel=r[0],
                instrument_id=r[9],
                venue_state=r[2],
                reason=r[10],
            )
            for r in rows
        )

    def order_knowledge(self, venue: VenueKind, order_id: str) -> OrderKnowledge:
        statements = self.order_observations(venue, order_id)
        merged = merge_observations(statements)
        sent = self.conn.execute(
            "SELECT requested_qty FROM orders WHERE venue = ? AND order_id = ?", (venue.value, order_id)
        ).fetchone()
        by_trades = sum(
            (abs(Fraction(r[0])) for r in self.conn.execute("SELECT yes_qty FROM fills WHERE venue = ? AND order_id = ?", (venue.value, order_id))),
            Fraction(0),
        )
        requested = _dec(sent[0]) if sent is not None else (merged.requested_qty if merged is not None else None)
        return OrderKnowledge(
            venue=venue,
            order_id=order_id,
            requested_qty=requested,
            state=merged.state if merged is not None else OrderLifecycleState.UNKNOWN,
            stated_cum_qty=merged.cum_qty if merged is not None else None,
            stated_leaves_qty=merged.leaves_qty if merged is not None else None,
            filled_by_trades=by_trades,
            observed_fill_floor=max((o.cum_qty for o in statements if o.cum_qty is not None), default=Fraction(0)),
        )

    def recovered_submission(self, instruction_id: int) -> OrderSubmission:
        row = self.conn.execute(
            """SELECT venue, order_id, book, submission_outcome FROM orders WHERE instruction_id=?""",
            (instruction_id,),
        ).fetchone()
        if row is None:
            raise KeyError(instruction_id)
        venue, oid, book, outcome = row
        venue = VenueKind(venue)
        obs = self.order_observations(venue, oid) if oid is not None else ()
        fills = tuple(self.fills(venue, book=book, order_id=oid)) if oid is not None else ()
        return OrderSubmission(venue, SubmissionOutcome(outcome or "unknown"), oid, obs, fills,
                               instruction_id=instruction_id, recovered=True)

    def instruction_knowledge(self, instruction_id: int) -> OrderKnowledge:
        row = self.conn.execute(
            "SELECT venue, order_id, requested_qty, submission_outcome, dispatch_started FROM orders WHERE instruction_id=?",
            (instruction_id,),
        ).fetchone()
        if row is None:
            raise KeyError(instruction_id)
        venue, order_id, requested, outcome, dispatched = row
        if order_id is not None:
            return self.order_knowledge(VenueKind(venue), order_id)
        state = OrderLifecycleState.REJECTED if outcome == SubmissionOutcome.REJECTED.value else OrderLifecycleState.UNKNOWN
        qty = Fraction(0) if not dispatched or state is OrderLifecycleState.REJECTED else None
        return OrderKnowledge(VenueKind(venue), None, Fraction(requested), state, qty, qty, Fraction(0))

    def _itemized_order_fees(self, venue: VenueKind, order_id: str, trades: Sequence[Fill], book: str) -> frozenset[Fraction]:
        qty = sum(abs(f.yes_qty) for f in trades)
        aggregates = self._order_fee_assertions(venue, order_id).get((order_id, qty), ()) if book == "exchange" else ()
        return _order_fee_amounts(trades, aggregates)

    def outstanding_exposures(
        self, venue: VenueKind, *, book: str = "exchange", exclude_instruction: int | None = None,
        subaccount_and_index: tuple[int, int] | None = None,
    ) -> tuple[UncertainOrderExposure, ...]:
        rows = self.conn.execute(
            """SELECT instruction_id, instrument_id, side, limit_price, fee_reserve_usd, closing, dispatch_started
               FROM orders WHERE venue=? AND book=? AND submission_outcome IS NOT 'not_sent'
               AND instruction_id IS NOT ?"""
            + (" AND json_extract(request_json,'$.subaccount')=? AND json_extract(request_json,'$.exchange_index')=?"
               if subaccount_and_index is not None else ""),
            (venue.value, book, exclude_instruction, *(subaccount_and_index or ())),
        )
        pending = []
        for instruction_id, instrument, side, price, fee_cap, closing, dispatched in rows:
            knowledge = self.instruction_knowledge(instruction_id)
            if not dispatched:
                # Reserved instructions can still consume the full commitment at a future prefix.
                knowledge = OrderKnowledge(venue, None, knowledge.requested_qty, OrderLifecycleState.UNKNOWN,
                                           None, None, Fraction(0))
            if not knowledge.is_settled_knowledge or knowledge.unbacked_fill_qty:
                paid = Fraction(0)
                if knowledge.order_id and knowledge.filled_by_trades:
                    trades = self.fills(venue, book=book, order_id=knowledge.order_id)
                    # The cash bound already charges the highest supported posting. At that
                    # same posting the remaining reserve is max(0, cap - paid).
                    paid = max(self._itemized_order_fees(venue, knowledge.order_id, trades, book), default=Fraction(0))
                remaining_fee = max(Fraction(0), Fraction(fee_cap) - paid) if fee_cap is not None else None
                pending.append(UncertainOrderExposure(venue, instrument, side, Fraction(price), knowledge, remaining_fee, bool(closing)))
        return tuple(pending)

    def order_ids(self, venue: VenueKind) -> list[str]:
        rows = self.conn.execute(
            """SELECT order_id FROM orders WHERE venue=? AND order_id IS NOT NULL AND book='exchange'
               UNION SELECT e.order_id FROM order_events e WHERE e.venue=? AND NOT EXISTS (
                   SELECT 1 FROM orders o WHERE o.venue=e.venue AND o.order_id=e.order_id AND o.book='paper')
               UNION SELECT order_id FROM fills WHERE venue=? AND book='exchange'""",
            (venue.value, venue.value, venue.value),
        ).fetchall()
        return sorted(r[0] for r in rows)

    def unapplied_order_responses(
        self, venue: VenueKind, instruction_id: int | None = None,
    ) -> Iterator[tuple[int, int, int, Any, Fraction, str, dict]]:
        """Raw responses survive a crash between capture and decoding."""
        rows = self.conn.execute(
            """SELECT o.instruction_id, r.obs_id, r.http_status, r.payload_json, o.requested_qty, o.instrument_id, o.request_json
               FROM observations r JOIN orders o ON o.instruction_id=json_extract(r.request_json, '$.instruction_id')
               WHERE o.venue=? AND r.venue=o.venue AND r.channel='post_order' AND o.response_obs_id IS NULL
               AND (? IS NULL OR o.instruction_id=?) ORDER BY r.obs_id""", (venue.value, instruction_id, instruction_id),
        )
        for instruction, obs, status, payload, quantity, instrument, request in rows:
            yield instruction, obs, status, json.loads(payload), Fraction(quantity), instrument, json.loads(request)

    def unsettled_order_ids(self, venue: VenueKind, *, order_id: str | None = None) -> list[str]:
        """Known venue IDs still missing terminal execution, itemized fills, or fees."""
        with self.transaction(read_only=True):
            by_order = {}
            for trade in self.fills(venue, order_id=order_id):
                by_order.setdefault(trade.order_id, []).append(trade)
            aggregate_fees = self._order_fee_assertions(venue, order_id)
            unresolved = set()
            for oid, trades in by_order.items():
                qty = sum(abs(trade.yes_qty) for trade in trades)
                fees = _order_fee_amounts(trades, aggregate_fees.get((oid, qty), ()))
                if any(trade.fee_usd is None for trade in trades) or len(fees) != 1:
                    unresolved.add(oid)

            tracked = {oid for (oid,) in self.conn.execute(
                """SELECT order_id FROM orders WHERE venue=? AND order_id IS NOT NULL AND book='exchange'
                   UNION SELECT target_order_id FROM instructions WHERE venue=? AND target_order_id IS NOT NULL
                   UNION SELECT json_extract(payload_json,'$.creatorOrderId') FROM observations
                       WHERE venue=? AND channel='rfq_order'
                         AND json_type(payload_json,'$.creatorOrderId')='text'""",
                (venue.value, venue.value, venue.value),
            )}
            tracked.update(oid for (oid, _), fees in aggregate_fees.items() if len({fee for fee, _ in fees}) > 1)
            if order_id is not None:
                tracked.intersection_update((order_id,))
            for oid in tracked - unresolved:
                knowledge = self.order_knowledge(venue, oid)
                if not knowledge.state.is_terminal or not knowledge.is_settled_knowledge or knowledge.unbacked_fill_qty:
                    unresolved.add(oid)
            return sorted(unresolved)

    def tie_out(
        self,
        venue: VenueKind,
        *,
        exchange_balance_usd: Fraction,
        exchange_positions: Mapping[str, Fraction],
        balance_is_net_of_collateral: bool,
        opening_balance_usd: Fraction = Fraction(0),
    ) -> TieOut:
        """Compare the ledger with the venue's balance and positions.

        `opening_balance_usd` is the venue's balance before the first event in the ledger (zero when the
        ledger holds the account's whole history).
        """
        view = self.cash(venue)
        offset = opening_balance_usd - (view.short_collateral_usd if balance_is_net_of_collateral else 0)
        mine = self.net_positions(venue)
        theirs = {k: v for k, v in exchange_positions.items() if v != 0}
        diffs = tuple(
            (k, mine.get(k, Fraction(0)), theirs.get(k, Fraction(0)))
            for k in sorted(set(mine) | set(theirs))
            if mine.get(k, Fraction(0)) != theirs.get(k, Fraction(0))
        )
        unbacked = tuple(o for o in self.order_ids(venue) if self.order_knowledge(venue, o).unbacked_fill_qty > 0)
        return TieOut(
            venue=venue,
            derived_balance_ranges=tuple((lo + offset, hi + offset) for lo, hi in view.cash_excl_collateral_ranges),
            exchange_balance_usd=exchange_balance_usd,
            position_diffs=diffs,
            fills_with_unknown_fee=view.fills_with_unknown_fee,
            unbacked_fill_orders=unbacked,
            unidentified_instructions=tuple(r[0] for r in self.conn.execute(
                """SELECT instruction_id FROM orders WHERE venue=? AND book='exchange' AND order_id IS NULL AND dispatch_started=1
                   AND submission_outcome IS NOT 'rejected' ORDER BY instruction_id""", (venue.value,),
            )),
        )
