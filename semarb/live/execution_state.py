"""Execution Truth Kernel: Typed Order State Machine, Dual-Outcome Risk Envelope & Decision-Time Ledger.

Replaces brittle ack-only coercion and substring status matching (`"FILLED" in st`) with:
  1. Exact typed exchange order lifecycle parsing (`OrderLifecycleState`, `OrderFillReport`) that
     strictly separates `UNKNOWN`, `WORKING`, `PARTIALLY_FILLED`, and terminal states (`FILLED`,
     `EXPIRED`, `CANCELED`, `REJECTED`).
  2. Dual-outcome worst-case risk calculation (`compute_dual_outcome_risk`) while any order's fill
     state is unknown or partially working — computing risk under BOTH boundary outcomes (`min_filled`
     and `max_filled`) so downstream hedging and recovery never pretend an uncertain fill is known.
  3. Persistent SQLite WAL `ExecutionTruthLedger` keyed by real exchange IDs (`order_id`, `trade_id`,
     `bundle_id`), recording exact `avg_fill_price`, exact `fee_paid_usd`, FIFO lot reconciliation,
     inter-leg exposure duration, and full decision-time books + evaluated action alternatives.
"""

from __future__ import annotations

from dataclasses import dataclass
import enum
from fractions import Fraction
import json
from pathlib import Path
import sqlite3
import time
from typing import Any, Mapping, Sequence

from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.feeds import _frac


class OrderLifecycleState(enum.Enum):
    """Canonical exchange order lifecycle state (strict exact-enum mapping, never substring matching)."""

    UNKNOWN = "unknown"
    WORKING = "working"
    PARTIALLY_FILLED = "partially_filled"
    FILLED = "filled"
    EXPIRED = "expired"
    CANCELED = "canceled"
    REJECTED = "rejected"

    @property
    def is_terminal(self) -> bool:
        return self in (
            OrderLifecycleState.FILLED,
            OrderLifecycleState.EXPIRED,
            OrderLifecycleState.CANCELED,
            OrderLifecycleState.REJECTED,
        )


_PMUS_EXACT_STATE_MAP: dict[str, OrderLifecycleState] = {
    "ORDER_STATE_NEW": OrderLifecycleState.WORKING,
    "ORDER_STATE_OPEN": OrderLifecycleState.WORKING,
    "ORDER_STATE_PENDING": OrderLifecycleState.WORKING,
    "ORDER_STATE_PENDING_NEW": OrderLifecycleState.WORKING,
    "ORDER_STATE_PARTIALLY_FILLED": OrderLifecycleState.PARTIALLY_FILLED,
    "ORDER_STATE_FILLED": OrderLifecycleState.FILLED,
    "ORDER_STATE_EXPIRED": OrderLifecycleState.EXPIRED,
    "ORDER_STATE_CANCELED": OrderLifecycleState.CANCELED,
    "ORDER_STATE_CANCELLED": OrderLifecycleState.CANCELED,
    "ORDER_STATE_REJECTED": OrderLifecycleState.REJECTED,
    "NEW": OrderLifecycleState.WORKING,
    "OPEN": OrderLifecycleState.WORKING,
    "PENDING": OrderLifecycleState.WORKING,
    "PARTIALLY_FILLED": OrderLifecycleState.PARTIALLY_FILLED,
    "FILLED": OrderLifecycleState.FILLED,
    "EXPIRED": OrderLifecycleState.EXPIRED,
    "CANCELED": OrderLifecycleState.CANCELED,
    "CANCELLED": OrderLifecycleState.CANCELED,
    "REJECTED": OrderLifecycleState.REJECTED,
}

_KALSHI_EXACT_STATE_MAP: dict[str, OrderLifecycleState] = {
    "resting": OrderLifecycleState.WORKING,
    "pending": OrderLifecycleState.WORKING,
    "open": OrderLifecycleState.WORKING,
    "partially_filled": OrderLifecycleState.PARTIALLY_FILLED,
    "executed": OrderLifecycleState.FILLED,
    "filled": OrderLifecycleState.FILLED,
    "canceled": OrderLifecycleState.CANCELED,
    "cancelled": OrderLifecycleState.CANCELED,
    "expired": OrderLifecycleState.EXPIRED,
    "rejected": OrderLifecycleState.REJECTED,
}


@dataclass(frozen=True, slots=True)
class OrderFillReport:
    """Exact three-state exchange order reconciliation record."""

    venue: VenueKind
    order_id: str | None
    requested_qty: Fraction
    state: OrderLifecycleState
    filled_qty: Fraction | None  # None iff fill count is genuinely unknown
    leaves_qty: Fraction | None
    avg_fill_price: Fraction | None
    fee_paid_usd: Fraction
    is_terminal: bool
    raw_state: str = ""

    @property
    def confirmed_terminal(self) -> bool:
        """True iff the exchange confirmed a terminal state with an exact fill quantity."""
        return self.is_terminal and self.filled_qty is not None

    @property
    def fill_interval(self) -> tuple[Fraction, Fraction]:
        """Exact `[min_possible_filled, max_possible_filled]` contract count under current knowledge."""
        req = max(Fraction(0), self.requested_qty)
        if self.confirmed_terminal:
            assert self.filled_qty is not None
            q = max(Fraction(0), min(req, self.filled_qty))
            return (q, q)
        lo = max(Fraction(0), min(req, self.filled_qty)) if self.filled_qty is not None else Fraction(0)
        if self.filled_qty is not None and self.leaves_qty is not None:
            hi = max(lo, min(req, self.filled_qty + max(Fraction(0), self.leaves_qty)))
        else:
            hi = req
        return (lo, hi)


def parse_exchange_order_state(
    venue: VenueKind,
    body: Mapping[str, Any] | None,
    requested_qty: Number,
) -> OrderFillReport:
    """Parse a raw PMUS or Kalshi order payload into an exact `OrderFillReport`.

    INVARIANT:
      - NEVER uses substring matching (e.g. `ORDER_STATE_PARTIALLY_FILLED` is NEVER mistaken for `FILLED`).
      - If `leaves_qty > 0`, `is_terminal` is ALWAYS `False` unless the exchange explicitly reported
        a terminal cancellation/expiration state (`CANCELED`/`EXPIRED`/`REJECTED`).
      - Ack-only responses without explicit fill quantities return `state=UNKNOWN`, `filled_qty=None`,
        `is_terminal=False` (NEVER coerced to confirmed zero!).
    """
    req = as_fraction(requested_qty)
    if not isinstance(body, Mapping):
        return OrderFillReport(
            venue=venue,
            order_id=None,
            requested_qty=req,
            state=OrderLifecycleState.UNKNOWN,
            filled_qty=None,
            leaves_qty=None,
            avg_fill_price=None,
            fee_paid_usd=Fraction(0),
            is_terminal=False,
        )

    containers: list[Mapping[str, Any]] = []
    ord_sub = body.get("order")
    if isinstance(ord_sub, Mapping):
        containers.append(ord_sub)
    containers.append(body)

    order_id: str | None = None
    for obj in containers:
        oid = obj.get("order_id") or obj.get("id")
        if oid:
            order_id = str(oid)
            break

    if venue is VenueKind.KALSHI:
        raw_st = ""
        state = OrderLifecycleState.UNKNOWN
        filled_val: Fraction | None = None
        leaves_val: Fraction | None = None
        avg_px: Fraction | None = None
        fee_usd = Fraction(0)

        for obj in containers:
            if not raw_st and obj.get("status"):
                raw_st = str(obj.get("status") or "").strip().lower()
                state = _KALSHI_EXACT_STATE_MAP.get(raw_st, OrderLifecycleState.UNKNOWN)
            if leaves_val is None and obj.get("remaining_count") is not None:
                leaves_val = _frac(obj.get("remaining_count"))
            if leaves_val is None and obj.get("remaining_count_fp") is not None:
                leaves_val = _frac(obj.get("remaining_count_fp"))
            if filled_val is None:
                for k in ("fill_count", "filled_count", "fill_count_fp", "filled_count_fp"):
                    if obj.get(k) is not None:
                        fc = _frac(obj.get(k))
                        if fc is not None:
                            filled_val = max(Fraction(0), min(req, fc))
                            break
            if filled_val is None:
                init_c = _frac(obj.get("initial_count"))
                if init_c is not None and leaves_val is not None:
                    filled_val = max(Fraction(0), min(req, init_c - leaves_val))
            if avg_px is None:
                for k in ("average_fill_price_dollars", "avg_price_dollars", "yes_price_dollars"):
                    if obj.get(k) is not None:
                        avg_px = _frac(obj.get(k))
                        if avg_px is not None:
                            break
            if fee_usd == 0:
                for k in ("taker_fees_dollars", "maker_fees_dollars", "fee_cost"):
                    fv = _frac(obj.get(k))
                    if fv is not None and fv > 0:
                        fee_usd += fv

        if state is OrderLifecycleState.WORKING and filled_val is not None and filled_val > 0 and (leaves_val is None or leaves_val > 0):
            state = OrderLifecycleState.PARTIALLY_FILLED
        if state is OrderLifecycleState.UNKNOWN and filled_val is not None and leaves_val is not None:
            if leaves_val <= 0:
                state = OrderLifecycleState.FILLED if filled_val >= req else OrderLifecycleState.EXPIRED
            elif filled_val > 0:
                state = OrderLifecycleState.PARTIALLY_FILLED
            else:
                state = OrderLifecycleState.WORKING

        is_term = False
        if filled_val is not None:
            if state in (OrderLifecycleState.CANCELED, OrderLifecycleState.EXPIRED, OrderLifecycleState.REJECTED):
                is_term = True
            elif state is OrderLifecycleState.FILLED:
                is_term = (leaves_val is None) or (leaves_val <= 0)
            elif leaves_val is not None and leaves_val <= 0:
                is_term = True

        return OrderFillReport(
            venue=venue,
            order_id=order_id,
            requested_qty=req,
            state=state,
            filled_qty=filled_val,
            leaves_qty=leaves_val,
            avg_fill_price=avg_px,
            fee_paid_usd=fee_usd,
            is_terminal=is_term,
            raw_state=raw_st,
        )

    # Polymarket US (`GET /v1/order/{id}` returns `order.state`, `order.cumQuantity`, `order.leavesQuantity`, `order.avgPx`, `order.commissionNotionalTotalCollected`)
    raw_st = ""
    state = OrderLifecycleState.UNKNOWN
    filled_val = None
    leaves_val = None
    avg_px = None
    fee_usd = Fraction(0)

    for obj in containers:
        if not raw_st:
            cand_st = obj.get("state") or obj.get("status")
            if cand_st:
                raw_st = str(cand_st).strip().upper()
                state = _PMUS_EXACT_STATE_MAP.get(raw_st, OrderLifecycleState.UNKNOWN)
        if leaves_val is None:
            for lk in ("leavesQuantity", "leavesQty", "remainingQty", "remainingQuantity"):
                if obj.get(lk) is not None:
                    leaves_val = _frac(obj.get(lk))
                    if leaves_val is not None:
                        break
        if filled_val is None:
            for fk in ("cumQuantity", "filledQty", "filledQuantity", "executedQuantity", "fillQty"):
                if obj.get(fk) is not None:
                    val = _frac(obj.get(fk))
                    if val is not None:
                        filled_val = max(Fraction(0), min(req, val))
                        break
        if filled_val is None:
            orig_q = _frac(obj.get("quantity") if obj.get("quantity") is not None else obj.get("origQty"))
            if orig_q is not None and leaves_val is not None:
                filled_val = max(Fraction(0), min(req, orig_q - leaves_val))
        if avg_px is None and obj.get("avgPx") is not None:
            px_val = _frac(obj.get("avgPx"))
            if px_val is not None and px_val > 0:
                avg_px = px_val
        if fee_usd == 0 and obj.get("commissionNotionalTotalCollected") is not None:
            cv = _frac(obj.get("commissionNotionalTotalCollected"))
            if cv is not None and cv > 0:
                fee_usd = cv

    # Reconcile state with leavesQuantity strictly (NEVER mark PARTIALLY_FILLED or leaves > 0 as terminal FILLED!)
    if state is OrderLifecycleState.WORKING and filled_val is not None and filled_val > 0 and (leaves_val is None or leaves_val > 0):
        state = OrderLifecycleState.PARTIALLY_FILLED
    if state is OrderLifecycleState.FILLED and leaves_val is not None and leaves_val > 0:
        state = OrderLifecycleState.PARTIALLY_FILLED
    if state is OrderLifecycleState.UNKNOWN and filled_val is not None and leaves_val is not None:
        if leaves_val <= 0:
            state = OrderLifecycleState.FILLED if filled_val >= req else OrderLifecycleState.EXPIRED
        elif filled_val > 0:
            state = OrderLifecycleState.PARTIALLY_FILLED
        else:
            state = OrderLifecycleState.WORKING

    is_term = False
    if filled_val is not None:
        if state in (OrderLifecycleState.CANCELED, OrderLifecycleState.EXPIRED, OrderLifecycleState.REJECTED):
            is_term = True
        elif state is OrderLifecycleState.FILLED:
            is_term = (leaves_val is None) or (leaves_val <= 0)
        elif state is not OrderLifecycleState.PARTIALLY_FILLED and leaves_val is not None and leaves_val <= 0:
            is_term = True

    return OrderFillReport(
        venue=venue,
        order_id=order_id,
        requested_qty=req,
        state=state,
        filled_qty=filled_val,
        leaves_qty=leaves_val,
        avg_fill_price=avg_px,
        fee_paid_usd=fee_usd,
        is_terminal=is_term,
        raw_state=raw_st,
    )


# --------------------------------------------------------------------------- #
# Dual-Outcome Risk Envelope Under Uncertain Execution State
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class UncertainOrderExposure:
    """One in-flight or unconfirmed order with bounded fill interval `[min_fill, max_fill]`."""

    venue: VenueKind
    instrument_id: str
    side: str  # "buy_yes" | "sell_yes"
    limit_price: Fraction
    report: OrderFillReport


@dataclass(frozen=True, slots=True)
class DualOutcomeRiskEnvelope:
    """Exact worst-case position & loss bounds across BOTH min-fill and max-fill outcomes."""

    instrument_id: str
    confirmed_net_qty: Fraction
    min_possible_net_qty: Fraction
    max_possible_net_qty: Fraction
    worst_case_max_loss_usd: Fraction
    has_uncertain_orders: bool
    safe_to_unwind_qty: Fraction  # Strictly guaranteed reducible quantity across BOTH outcomes!


def compute_dual_outcome_risk(
    *,
    instrument_id: str,
    confirmed_net_qty: Number,
    pending_orders: Sequence[UncertainOrderExposure],
    yes_mark_price: Number = Fraction(1, 2),
) -> DualOutcomeRiskEnvelope:
    """Compute exact risk envelope across ALL combinations of uncertain order fill boundaries.

    If `confirmed_net_qty = +10` and a pending `sell_yes 10` is `UNKNOWN`:
      - Outcome A (unfilled): net = `+10`
      - Outcome B (filled): net = `0`
      - `safe_to_unwind_qty` = `0` (cannot submit another sell without risking flipping to `-10`!).
    """
    base_q = as_fraction(confirmed_net_qty)
    mark = max(Fraction(0), min(Fraction(1), as_fraction(yes_mark_price)))

    min_q = base_q
    max_q = base_q
    worst_loss = max(Fraction(0), base_q * mark) if base_q > 0 else max(Fraction(0), (-base_q) * (Fraction(1) - mark))
    has_uncertain = False

    for uo in pending_orders:
        if uo.instrument_id != instrument_id:
            continue
        lo_f, hi_f = uo.report.fill_interval
        if lo_f != hi_f or not uo.report.confirmed_terminal:
            has_uncertain = True
        sign = Fraction(1) if uo.side == "buy_yes" else Fraction(-1)
        if sign > 0:
            min_q += lo_f
            max_q += hi_f
        else:
            min_q -= hi_f
            max_q -= lo_f

    # Exact worst-case liquidation loss at extreme boundary outcome (settle 0 if long YES, settle 1 if short YES):
    # For any final net position q_f, holding to settlement can lose up to q_f * mark (if long) or |q_f| * (1-mark) (if short),
    # plus potential additional notional committed by pending orders filling at limit_price.
    candidate_losses: list[Fraction] = []
    for q_end in (min_q, max_q):
        if q_end > 0:
            candidate_losses.append(q_end * max(mark, Fraction(1, 2)))
        elif q_end < 0:
            candidate_losses.append((-q_end) * max(Fraction(1) - mark, Fraction(1, 2)))
        else:
            candidate_losses.append(Fraction(0))
    # Also include exact worst-case cash at risk for any pending buy/sell filling at limit_price
    extra_notional = Fraction(0)
    for uo in pending_orders:
        if uo.instrument_id != instrument_id:
            continue
        _, hi_f = uo.report.fill_interval
        unit_risk = uo.limit_price if uo.side == "buy_yes" else (Fraction(1) - uo.limit_price)
        extra_notional += hi_f * unit_risk
    worst_loss = max(max(candidate_losses), extra_notional)

    # Strictly safe reducible size across BOTH boundary outcomes (never flips sign in either world!)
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
        worst_case_max_loss_usd=worst_loss,
        has_uncertain_orders=has_uncertain,
        safe_to_unwind_qty=safe_unwind,
    )


# --------------------------------------------------------------------------- #
# Persistent Exchange-ID-Keyed Execution Truth & Decision-Time SQLite Ledger
# --------------------------------------------------------------------------- #


def _enc_frac(x: Fraction | None) -> str | None:
    return None if x is None else f"{x.numerator}/{x.denominator}"


def _dec_frac(s: str | None) -> Fraction | None:
    return None if s is None else Fraction(s)


class ExecutionTruthLedger:
    """Append-safe SQLite WAL ledger reconciling exchange orders, FIFO lots, multi-leg bundles, and decision-time tapes."""

    def __init__(self, db_path: str | Path) -> None:
        self.path = Path(db_path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(self.path)
        self.conn.execute("PRAGMA journal_mode=WAL;")
        self.conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS orders (
                venue TEXT NOT NULL,
                order_id TEXT NOT NULL,
                bundle_id TEXT,
                pillar TEXT NOT NULL,
                instrument_id TEXT NOT NULL,
                side TEXT NOT NULL,
                requested_qty TEXT NOT NULL,
                limit_price TEXT NOT NULL,
                lifecycle_state TEXT NOT NULL,
                filled_qty TEXT,
                leaves_qty TEXT,
                avg_fill_price TEXT,
                fee_paid_usd TEXT NOT NULL,
                is_terminal INTEGER NOT NULL,
                submitted_ts_ms INTEGER NOT NULL,
                reconciled_ts_ms INTEGER,
                PRIMARY KEY (venue, order_id)
            );
            CREATE TABLE IF NOT EXISTS bundles (
                bundle_id TEXT PRIMARY KEY,
                pillar TEXT NOT NULL,
                created_ts_ms INTEGER NOT NULL,
                target_legs INTEGER NOT NULL,
                confirmed_filled_legs INTEGER NOT NULL,
                completed INTEGER NOT NULL,
                inter_leg_exposure_ms INTEGER,
                certified_payoff_floor TEXT,
                notes_json TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS fifo_lots (
                lot_id INTEGER PRIMARY KEY AUTOINCREMENT,
                venue TEXT NOT NULL,
                instrument_id TEXT NOT NULL,
                exchange_trade_id TEXT UNIQUE,
                order_id TEXT,
                bundle_id TEXT,
                pillar TEXT NOT NULL,
                side TEXT NOT NULL,
                qty TEXT NOT NULL,
                remaining_qty TEXT NOT NULL,
                unit_price TEXT NOT NULL,
                fee_usd TEXT NOT NULL,
                opened_ts_ms INTEGER NOT NULL,
                closed_ts_ms INTEGER,
                realized_pnl_usd TEXT
            );
            CREATE TABLE IF NOT EXISTS applied_trades (
                exchange_trade_id TEXT PRIMARY KEY,
                venue TEXT NOT NULL,
                instrument_id TEXT NOT NULL,
                realized_pnl_usd TEXT NOT NULL,
                ts_ms INTEGER NOT NULL
            );
            CREATE TABLE IF NOT EXISTS decision_snapshots (
                decision_id INTEGER PRIMARY KEY AUTOINCREMENT,
                ts_ms INTEGER NOT NULL,
                decision_kind TEXT NOT NULL,
                bundle_id TEXT,
                instrument_id TEXT NOT NULL,
                chosen_action TEXT NOT NULL,
                books_json TEXT NOT NULL,
                alternatives_json TEXT NOT NULL,
                metadata_json TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_orders_bundle ON orders(bundle_id);
            CREATE INDEX IF NOT EXISTS idx_lots_open ON fifo_lots(venue, instrument_id, closed_ts_ms);
            CREATE INDEX IF NOT EXISTS idx_decisions_ts ON decision_snapshots(ts_ms);
            """
        )
        self.conn.commit()

    def close(self) -> None:
        self.conn.commit()
        self.conn.close()

    def upsert_order(
        self,
        *,
        report: OrderFillReport,
        pillar: str,
        instrument_id: str,
        side: str,
        limit_price: Number,
        bundle_id: str | None = None,
        submitted_ts_ms: int | None = None,
        reconciled_ts_ms: int | None = None,
    ) -> None:
        if not report.order_id:
            raise ValueError("upsert_order requires a non-empty exchange order_id")
        now_ms = int(time.time() * 1000)
        sub_ms = now_ms if submitted_ts_ms is None else int(submitted_ts_ms)
        rec_ms = (now_ms if report.confirmed_terminal else None) if reconciled_ts_ms is None else int(reconciled_ts_ms)
        self.conn.execute(
            """
            INSERT INTO orders(
                venue, order_id, bundle_id, pillar, instrument_id, side,
                requested_qty, limit_price, lifecycle_state, filled_qty, leaves_qty,
                avg_fill_price, fee_paid_usd, is_terminal, submitted_ts_ms, reconciled_ts_ms
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(venue, order_id) DO UPDATE SET
                lifecycle_state=excluded.lifecycle_state,
                filled_qty=COALESCE(excluded.filled_qty, orders.filled_qty),
                leaves_qty=COALESCE(excluded.leaves_qty, orders.leaves_qty),
                avg_fill_price=COALESCE(excluded.avg_fill_price, orders.avg_fill_price),
                fee_paid_usd=excluded.fee_paid_usd,
                is_terminal=excluded.is_terminal,
                reconciled_ts_ms=COALESCE(excluded.reconciled_ts_ms, orders.reconciled_ts_ms)
            """,
            (
                report.venue.value,
                report.order_id,
                bundle_id,
                pillar,
                instrument_id,
                side,
                _enc_frac(report.requested_qty),
                _enc_frac(as_fraction(limit_price)),
                report.state.value,
                _enc_frac(report.filled_qty),
                _enc_frac(report.leaves_qty),
                _enc_frac(report.avg_fill_price),
                _enc_frac(report.fee_paid_usd),
                1 if report.is_terminal else 0,
                sub_ms,
                rec_ms,
            ),
        )
        self.conn.commit()

    def record_bundle(
        self,
        *,
        bundle_id: str,
        pillar: str,
        target_legs: int,
        confirmed_filled_legs: int,
        completed: bool,
        inter_leg_exposure_ms: int | None = None,
        certified_payoff_floor: Number | None = None,
        notes: Mapping[str, Any] | None = None,
        created_ts_ms: int | None = None,
    ) -> None:
        now_ms = int(time.time() * 1000) if created_ts_ms is None else int(created_ts_ms)
        pf = _enc_frac(as_fraction(certified_payoff_floor)) if certified_payoff_floor is not None else None
        self.conn.execute(
            """
            INSERT INTO bundles(
                bundle_id, pillar, created_ts_ms, target_legs, confirmed_filled_legs,
                completed, inter_leg_exposure_ms, certified_payoff_floor, notes_json
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(bundle_id) DO UPDATE SET
                confirmed_filled_legs=excluded.confirmed_filled_legs,
                completed=excluded.completed,
                inter_leg_exposure_ms=COALESCE(excluded.inter_leg_exposure_ms, bundles.inter_leg_exposure_ms),
                certified_payoff_floor=COALESCE(excluded.certified_payoff_floor, bundles.certified_payoff_floor),
                notes_json=excluded.notes_json
            """,
            (
                bundle_id,
                pillar,
                now_ms,
                int(target_legs),
                int(confirmed_filled_legs),
                1 if completed else 0,
                inter_leg_exposure_ms,
                pf,
                json.dumps(dict(notes or {}), sort_keys=True),
            ),
        )
        self.conn.commit()

    def apply_exchange_fill(
        self,
        *,
        venue: VenueKind,
        instrument_id: str,
        exchange_trade_id: str,
        order_id: str | None,
        bundle_id: str | None,
        pillar: str,
        side: str,  # "buy_yes" | "sell_yes"
        qty: Number,
        yes_price: Number,
        fee_usd: Number = Fraction(0),
        ts_ms: int | None = None,
    ) -> Fraction:
        """Apply one exchange-confirmed trade print using exact FIFO lot matching; return realized PnL (after fee)."""
        q = as_fraction(qty)
        px = as_fraction(yes_price)
        fee = as_fraction(fee_usd)
        if q <= 0:
            return Fraction(0)
        # Idempotency check on exchange_trade_id (dedicated applied_trades table so fifo_lots strictly holds opening lots!)
        existing = self.conn.execute(
            "SELECT realized_pnl_usd FROM applied_trades WHERE exchange_trade_id = ?",
            (exchange_trade_id,),
        ).fetchone()
        if existing is not None:
            return _dec_frac(existing[0]) or Fraction(0)

        now_ms = int(time.time() * 1000) if ts_ms is None else int(ts_ms)
        opp_side = "sell_yes" if side == "buy_yes" else "buy_yes"
        open_opp = self.conn.execute(
            """
            SELECT lot_id, remaining_qty, unit_price, fee_usd, realized_pnl_usd
            FROM fifo_lots
            WHERE venue = ? AND instrument_id = ? AND side = ? AND closed_ts_ms IS NULL
            ORDER BY opened_ts_ms ASC, lot_id ASC
            """,
            (venue.value, instrument_id, opp_side),
        ).fetchall()

        rem = q
        realized_total = Fraction(0)
        for lot_id, rem_s, upx_s, _lfee_s, prev_real_s in open_opp:
            if rem <= 0:
                break
            lot_rem = Fraction(rem_s)
            lot_px = Fraction(upx_s)
            take = min(rem, lot_rem)
            # Long YES closed by sell_yes: profit = take * (sell_px - buy_px)
            # Short YES closed by buy_yes: profit = take * (sell_px - buy_px) = take * (lot_px - px)
            gross = take * (px - lot_px) if opp_side == "buy_yes" else take * (lot_px - px)
            fee_alloc = fee * (take / q)
            lot_real = (_dec_frac(prev_real_s) or Fraction(0)) + gross - fee_alloc
            realized_total += gross - fee_alloc
            new_rem = lot_rem - take
            closed_ts = now_ms if new_rem <= 0 else None
            self.conn.execute(
                "UPDATE fifo_lots SET remaining_qty = ?, closed_ts_ms = ?, realized_pnl_usd = ? WHERE lot_id = ?",
                (_enc_frac(new_rem), closed_ts, _enc_frac(lot_real), lot_id),
            )
            rem -= take

        if rem > 0:
            # Remaining quantity opens a new FIFO lot with its pro-rata fee
            fee_open = fee * (rem / q)
            self.conn.execute(
                """
                INSERT INTO fifo_lots(
                    venue, instrument_id, exchange_trade_id, order_id, bundle_id, pillar,
                    side, qty, remaining_qty, unit_price, fee_usd, opened_ts_ms, closed_ts_ms, realized_pnl_usd
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, NULL, ?)
                """,
                (
                    venue.value,
                    instrument_id,
                    exchange_trade_id,
                    order_id,
                    bundle_id,
                    pillar,
                    side,
                    _enc_frac(rem),
                    _enc_frac(rem),
                    _enc_frac(px),
                    _enc_frac(fee_open),
                    now_ms,
                    _enc_frac(-fee_open),
                ),
            )
            realized_total -= fee_open
        self.conn.execute(
            "INSERT INTO applied_trades(exchange_trade_id, venue, instrument_id, realized_pnl_usd, ts_ms) VALUES (?, ?, ?, ?, ?)",
            (exchange_trade_id, venue.value, instrument_id, _enc_frac(realized_total), now_ms),
        )
        self.conn.commit()
        return realized_total

    def record_decision(
        self,
        *,
        decision_kind: str,
        instrument_id: str,
        chosen_action: str,
        books: Mapping[str, Any],
        alternatives: Sequence[Mapping[str, Any]],
        bundle_id: str | None = None,
        metadata: Mapping[str, Any] | None = None,
        ts_ms: int | None = None,
    ) -> int:
        now_ms = int(time.time() * 1000) if ts_ms is None else int(ts_ms)
        cur = self.conn.execute(
            """
            INSERT INTO decision_snapshots(
                ts_ms, decision_kind, bundle_id, instrument_id, chosen_action,
                books_json, alternatives_json, metadata_json
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                now_ms,
                decision_kind,
                bundle_id,
                instrument_id,
                chosen_action,
                json.dumps(dict(books), sort_keys=True),
                json.dumps([dict(a) for a in alternatives], sort_keys=True),
                json.dumps(dict(metadata or {}), sort_keys=True),
            ),
        )
        self.conn.commit()
        return int(cur.lastrowid or 0)

    def pillar_reconciled_summary(self) -> dict[str, dict[str, Any]]:
        """Exact exchange-ID-reconciled performance summary grouped by opening pillar."""
        rows = self.conn.execute(
            "SELECT pillar, COUNT(*), SUM(CASE WHEN closed_ts_ms IS NOT NULL THEN 1 ELSE 0 END) "
            "FROM fifo_lots GROUP BY pillar"
        ).fetchall()
        out: dict[str, dict[str, Any]] = {}
        for pillar, total_lots, closed_lots in rows:
            pnl_rows = self.conn.execute(
                "SELECT realized_pnl_usd, fee_usd FROM fifo_lots WHERE pillar = ?",
                (pillar,),
            ).fetchall()
            real_pnl = sum((_dec_frac(r[0]) or Fraction(0) for r in pnl_rows), Fraction(0))
            fees = sum((_dec_frac(r[1]) or Fraction(0) for r in pnl_rows), Fraction(0))
            out[str(pillar)] = {
                "lots": int(total_lots),
                "closed_lots": int(closed_lots),
                "realized_pnl_usd": float(real_pnl),
                "fees_usd": float(fees),
            }
        return out

    def bundle_completion_stats(self) -> dict[str, int]:
        rows = self.conn.execute(
            "SELECT COUNT(*), COALESCE(SUM(completed), 0), "
            "COALESCE(SUM(CASE WHEN confirmed_filled_legs > 0 AND completed = 0 THEN 1 ELSE 0 END), 0) "
            "FROM bundles"
        ).fetchone()
        return {
            "total_bundles": int(rows[0] or 0),
            "completed_bundles": int(rows[1] or 0),
            "one_legged_bundles": int(rows[2] or 0),
        }
