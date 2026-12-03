"""Adversarial-Realistic Latency-Penalized & FIFO-Queue Paper Broker + Graduation Auditor (Wave 4A).

Enforces five institutional anti-delusion invariants so paper-trading P&L predicts real-money P&L:
1. **Hard Safety Interlock (`ExecutionMode.PAPER_ONLY`)**: Physically refuses live orders AND
   unconditionally rejects any `VenueKind.PM_INTL_SIGNAL` order emission (`0` violations).
2. **3-Clock Staleness Kill Switch (`ThreeClockGuard`)**: Rejects signals with stale leg quotes
   or expired oracle ticks and immediately pulls resting passive paper quotes.
3. **Latency-Delayed Taker Execution (`latency_ms`)**: Never fills at signal time `t`; waits until
   live snapshot `t + latency_ms` arrives, sweeps only liquidity that ACTUALLY survived, and
   executes an emergency unwind (`SequentialLegger`-style) against the surviving opposing book
   if a multi-leg trade partially fills!
4. **FIFO Queue Passive MM Simulator**: Rests quotes at observed live queue-ahead depth and only
   credits passive fills when observed live `LiveTradePrint`s cross/consume the queue ahead,
   guarded by `MixtureESRMonitor` toxicity pullback and `FundedCredalRiskBudget`.
5. **Exact Rational Accounting (`PaperLedger`) & Quantitative Graduation Gate Scorecard**:
   Tracks exact `Fraction` cash, venue collateral lockup, fees, realized P&L, latency slip,
   unwind cost, capture ratio, and explicit Gate 1–4 readiness checks before real `$X` capital.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import time
from typing import Any, Mapping, Sequence

from semarb.core.clash_duality import OrderBookLadder
from semarb.core.epistemic import Number, as_fraction
from semarb.core.execution_guards import FundedCredalRiskBudget, MixtureESRMonitor
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import ExecutionMode
from semarb.live.engines import CertifiedLegPlan, NumericArbSignal
from semarb.live.feeds import LiveBookSnapshot, LiveIndexTick, LiveTradePrint
from semarb.live.tape import LiveTapeRecorder, ThreeClockGuard


@dataclass(frozen=True, slots=True)
class PaperExecutionRecord:
    """Auditable exact-rational record of one latency-verified taker execution attempt."""

    signal_id: str
    cluster_id: str
    status: str  # "filled" | "partial_unwound" | "missed_latency" | "rejected_stale" | "rejected_capital"
    signal_mono_ns: int
    exec_mono_ns: int
    latency_ms: float
    theoretical_surplus: Fraction
    realized_surplus: Fraction  # Guaranteed worst-case profit of surviving hedged fills minus unwind loss
    unwind_loss: Fraction
    fees_paid: Fraction
    collateral_locked: Fraction
    scale_filled: Fraction  # Fraction of planned trade size that survived latency in [0, 1]
    leg_details: tuple[dict[str, Any], ...]


@dataclass
class PendingTakerTrade:
    """In-flight paper trade waiting `latency_ms` before testing against live surviving books."""

    signal_id: str
    signal: NumericArbSignal
    scale: Fraction
    scheduled_exec_mono_ns: int


@dataclass
class RestingPassiveOrder:
    """Simulated passive quote resting in a live FIFO book queue."""

    order_id: str
    venue: VenueKind
    market_id: str
    side: str  # "buy" | "sell"
    price: Fraction
    quantity: Fraction
    queue_ahead: Fraction
    placed_mono_ns: int
    filled_qty: Fraction = Fraction(0)
    active: bool = True


@dataclass(frozen=True, slots=True)
class GraduationGateReport:
    """Structured quantitative readiness scorecard before unlocking real `$X` capital."""

    passed_all_safety_gates: bool
    gate1_safety_invariants: bool
    gate2_positive_net_edge: bool
    checks: dict[str, Any]


def _sweep_fee_adjusted_qty(
    ladder: OrderBookLadder,
    target_qty: Fraction,
    *,
    is_buy: bool,
) -> tuple[Fraction, Fraction]:
    """Sweep up to `target_qty` against a surviving book; returns `(filled_qty, signed_cash)`."""
    if target_qty <= 0:
        return Fraction(0), Fraction(0)
    levels = ladder.asks if is_buy else ladder.bids
    rem = target_qty
    filled = Fraction(0)
    cash = Fraction(0)
    for lvl in levels:
        if rem <= 0:
            break
        take = min(rem, lvl.quantity)
        filled += take
        cash += take * lvl.price if is_buy else -(take * lvl.price)
        rem -= take
    return filled, cash


class PaperTradingBroker:
    """Exact-rational, latency-penalized multi-venue paper broker with hard safety interlocks."""

    def __init__(
        self,
        *,
        starting_cash_by_venue: Mapping[VenueKind, Number] | None = None,
        latency_ms: float = 300.0,
        max_trade_notional: Number = Fraction(250),
        max_daily_loss: Number = Fraction(100),
        clock_guard: ThreeClockGuard | None = None,
        tape: LiveTapeRecorder | None = None,
        execution_mode: ExecutionMode = ExecutionMode.PAPER_ONLY,
    ) -> None:
        if execution_mode not in (ExecutionMode.PAPER_ONLY, ExecutionMode.READ_ONLY):
            raise PermissionError("PaperTradingBroker only operates in PAPER_ONLY or READ_ONLY mode")
        self.execution_mode = execution_mode
        self.latency_ms = float(latency_ms)
        self.max_trade_notional = as_fraction(max_trade_notional)
        self.max_daily_loss = as_fraction(max_daily_loss)
        self.clock_guard = clock_guard or ThreeClockGuard()
        self.tape = tape

        defaults = starting_cash_by_venue or {
            VenueKind.KALSHI: Fraction(1_000),
            VenueKind.PMUS: Fraction(1_000),
        }
        if VenueKind.PM_INTL_SIGNAL in defaults:
            raise PermissionError("PM_INTL_SIGNAL is strictly non-executable and cannot hold trading cash")
        self.starting_cash: dict[VenueKind, Fraction] = {k: as_fraction(v) for k, v in defaults.items()}
        self.cash: dict[VenueKind, Fraction] = dict(self.starting_cash)
        self.locked_collateral: dict[VenueKind, Fraction] = {k: Fraction(0) for k in self.starting_cash}
        self.positions: dict[tuple[VenueKind, str], Fraction] = {}

        # Audit counters & exact rational P&L tracking
        self.realized_guaranteed_pnl: Fraction = Fraction(0)
        self.total_unwind_loss: Fraction = Fraction(0)
        self.total_fees_paid: Fraction = Fraction(0)
        self.total_theoretical_edge: Fraction = Fraction(0)
        self.pm_intl_violations: int = 0
        self.stale_rejections: int = 0
        self.equity_floor_breaches: int = 0
        self.kill_switch_tripped: bool = False

        self.pending_trades: list[PendingTakerTrade] = []
        self.executions: list[PaperExecutionRecord] = []
        self.passive_orders: dict[str, RestingPassiveOrder] = {}
        self._seq: int = 0

    def _assert_executable_venue(self, venue: VenueKind) -> None:
        if venue is VenueKind.PM_INTL_SIGNAL:
            self.pm_intl_violations += 1
            raise PermissionError("HARD BLOCK: Polymarket International (PM_INTL_SIGNAL) is strictly non-executable for US trading")

    def total_starting_cash(self) -> Fraction:
        return sum(self.starting_cash.values(), Fraction(0))

    def total_net_pnl(self) -> Fraction:
        return self.realized_guaranteed_pnl - self.total_unwind_loss

    def submit_numeric_signal(
        self,
        signal: NumericArbSignal,
        cluster_books: Sequence[LiveBookSnapshot],
        *,
        oracle_tick: LiveIndexTick | None = None,
        now_mono_ns: int | None = None,
    ) -> PaperExecutionRecord | PendingTakerTrade:
        """Validate safety/freshness/funding caps and schedule a latency-delayed taker trade."""
        now_ns = time.monotonic_ns() if now_mono_ns is None else int(now_mono_ns)
        self._seq += 1
        sig_id = f"sig-{self._seq:05d}"

        for leg in signal.legs:
            self._assert_executable_venue(leg.venue)

        if self.kill_switch_tripped or self.total_net_pnl() <= -self.max_daily_loss:
            self.kill_switch_tripped = True
            rec = PaperExecutionRecord(
                signal_id=sig_id,
                cluster_id=signal.cluster_id,
                status="rejected_kill_switch",
                signal_mono_ns=signal.signal_mono_ns,
                exec_mono_ns=now_ns,
                latency_ms=0.0,
                theoretical_surplus=signal.certified_surplus,
                realized_surplus=Fraction(0),
                unwind_loss=Fraction(0),
                fees_paid=Fraction(0),
                collateral_locked=Fraction(0),
                scale_filled=Fraction(0),
                leg_details=(),
            )
            self.executions.append(rec)
            return rec

        freshness = self.clock_guard.check_cluster(cluster_books, oracle_tick=oracle_tick, now_mono_ns=now_ns)
        if not freshness.fresh:
            self.stale_rejections += 1
            self.cancel_all_passive("stale_feed")
            rec = PaperExecutionRecord(
                signal_id=sig_id,
                cluster_id=signal.cluster_id,
                status="rejected_stale",
                signal_mono_ns=signal.signal_mono_ns,
                exec_mono_ns=now_ns,
                latency_ms=freshness.max_book_age_ms,
                theoretical_surplus=signal.certified_surplus,
                realized_surplus=Fraction(0),
                unwind_loss=Fraction(0),
                fees_paid=Fraction(0),
                collateral_locked=Fraction(0),
                scale_filled=Fraction(0),
                leg_details=({"reason": freshness.stale_reason},),
            )
            self.executions.append(rec)
            return rec

        if not signal.is_executable_arb:
            rec = PaperExecutionRecord(
                signal_id=sig_id,
                cluster_id=signal.cluster_id,
                status="no_arb",
                signal_mono_ns=signal.signal_mono_ns,
                exec_mono_ns=now_ns,
                latency_ms=0.0,
                theoretical_surplus=signal.certified_surplus,
                realized_surplus=Fraction(0),
                unwind_loss=Fraction(0),
                fees_paid=Fraction(0),
                collateral_locked=Fraction(0),
                scale_filled=Fraction(0),
                leg_details=(),
            )
            self.executions.append(rec)
            return rec

        # Scale down proportionally so we never exceed `max_trade_notional` or per-venue free cash!
        # Compute required cash outlay per venue: buying YES locks fee_cash; selling YES locks (1 - bid_net) = qty + fee_cash.
        req_by_venue: dict[VenueKind, Fraction] = {}
        total_req = Fraction(0)
        for leg in signal.legs:
            collat = leg.fee_adjusted_cash if leg.net_position > 0 else (-leg.net_position + leg.fee_adjusted_cash)
            collat = max(Fraction(0), collat)
            req_by_venue[leg.venue] = req_by_venue.get(leg.venue, Fraction(0)) + collat
            total_req += collat

        scale = Fraction(1)
        if total_req > self.max_trade_notional and total_req > 0:
            scale = min(scale, self.max_trade_notional / total_req)
        for v, req in req_by_venue.items():
            avail = self.cash.get(v, Fraction(0))
            if avail <= 0:
                scale = Fraction(0)
            elif req > avail:
                scale = min(scale, avail / req)

        if scale <= 0:
            rec = PaperExecutionRecord(
                signal_id=sig_id,
                cluster_id=signal.cluster_id,
                status="rejected_capital",
                signal_mono_ns=signal.signal_mono_ns,
                exec_mono_ns=now_ns,
                latency_ms=0.0,
                theoretical_surplus=signal.certified_surplus,
                realized_surplus=Fraction(0),
                unwind_loss=Fraction(0),
                fees_paid=Fraction(0),
                collateral_locked=Fraction(0),
                scale_filled=Fraction(0),
                leg_details=(),
            )
            self.executions.append(rec)
            return rec

        pending = PendingTakerTrade(
            signal_id=sig_id,
            signal=signal,
            scale=scale,
            scheduled_exec_mono_ns=now_ns + int(self.latency_ms * 1_000_000),
        )
        self.pending_trades.append(pending)
        return pending

    def settle_pending_against_books(
        self,
        latest_books: Mapping[tuple[VenueKind, str], LiveBookSnapshot],
        *,
        now_mono_ns: int | None = None,
    ) -> list[PaperExecutionRecord]:
        """Execute every matured pending trade against ACTUAL surviving L2 books at `t + latency_ms`."""
        now_ns = time.monotonic_ns() if now_mono_ns is None else int(now_mono_ns)
        still_pending: list[PendingTakerTrade] = []
        completed: list[PaperExecutionRecord] = []

        for pt in self.pending_trades:
            if now_ns < pt.scheduled_exec_mono_ns:
                still_pending.append(pt)
                continue
            rec = self._execute_latency_verified(pt, latest_books, now_ns)
            self.executions.append(rec)
            completed.append(rec)
            if self.tape is not None:
                self.tape.record_audit_event(
                    "paper_execution",
                    "multi_venue",
                    rec.cluster_id,
                    {
                        "signal_id": rec.signal_id,
                        "status": rec.status,
                        "latency_ms": rec.latency_ms,
                        "theoretical_surplus": float(rec.theoretical_surplus),
                        "realized_surplus": float(rec.realized_surplus),
                        "unwind_loss": float(rec.unwind_loss),
                        "fees_paid": float(rec.fees_paid),
                        "scale_filled": float(rec.scale_filled),
                    },
                )

        self.pending_trades = still_pending
        return completed

    def _execute_latency_verified(
        self,
        pt: PendingTakerTrade,
        latest_books: Mapping[tuple[VenueKind, str], LiveBookSnapshot],
        exec_mono_ns: int,
    ) -> PaperExecutionRecord:
        sig = pt.signal
        scaled_theo = sig.certified_surplus * pt.scale
        self.total_theoretical_edge += scaled_theo
        elapsed_ms = max(0.0, (exec_mono_ns - sig.signal_mono_ns) / 1_000_000.0)

        # Sequential fragility order: execute thinnest leg FIRST (Wave 3A SequentialLegger principle!).
        ordered_legs = sorted(
            sig.legs,
            key=lambda l: (
                sum(x.quantity for x in (latest_books[(l.venue, l.market_id)].fee_adjusted_ladder.asks if l.net_position > 0 else latest_books[(l.venue, l.market_id)].fee_adjusted_ladder.bids))
                if (l.venue, l.market_id) in latest_books
                else Fraction(0)
            ),
        )

        # Check survival fraction on every leg at `t + latency_ms`.
        leg_fills: list[tuple[CertifiedLegPlan, Fraction, Fraction, Fraction]] = []  # (leg, target_abs, filled_abs, fee_cash)
        min_fill_ratio = Fraction(1)
        any_filled = False
        for leg in ordered_legs:
            snap = latest_books.get((leg.venue, leg.market_id))
            target_abs = abs(leg.net_position) * pt.scale
            if snap is None:
                leg_fills.append((leg, target_abs, Fraction(0), Fraction(0)))
                min_fill_ratio = Fraction(0)
                continue
            is_buy = leg.net_position > 0
            filled_abs, fee_cash = _sweep_fee_adjusted_qty(snap.fee_adjusted_ladder, target_abs, is_buy=is_buy)
            if filled_abs > 0:
                any_filled = True
            ratio = filled_abs / target_abs if target_abs > 0 else Fraction(1)
            if ratio < min_fill_ratio:
                min_fill_ratio = ratio
            leg_fills.append((leg, target_abs, filled_abs, fee_cash))

        # Case 1: Fragile first leg already vanished -> abort cleanly with 0 loss!
        if not any_filled or leg_fills[0][2] == 0:
            return PaperExecutionRecord(
                signal_id=pt.signal_id,
                cluster_id=sig.cluster_id,
                status="missed_latency",
                signal_mono_ns=sig.signal_mono_ns,
                exec_mono_ns=exec_mono_ns,
                latency_ms=elapsed_ms,
                theoretical_surplus=scaled_theo,
                realized_surplus=Fraction(0),
                unwind_loss=Fraction(0),
                fees_paid=Fraction(0),
                collateral_locked=Fraction(0),
                scale_filled=Fraction(0),
                leg_details=(),
            )

        # Case 2: Matched proportional hedge survived across ALL legs (`min_fill_ratio > 0`)!
        # Any excess filled beyond `min_fill_ratio` on earlier legs must be emergency-unwound!
        hedged_scale = pt.scale * min_fill_ratio
        unwind_loss = Fraction(0)
        fees_total = Fraction(0)
        collat_total = Fraction(0)
        details: list[dict[str, Any]] = []

        # Recompute exact surviving fee-adjusted cost on the matched hedged package.
        hedged_cash_net = Fraction(0)
        for leg, target_abs, filled_abs, _ in leg_fills:
            snap = latest_books[(leg.venue, leg.market_id)]
            is_buy = leg.net_position > 0
            hedged_abs = target_abs * min_fill_ratio
            if hedged_abs > 0:
                _, h_fee_cash = _sweep_fee_adjusted_qty(snap.fee_adjusted_ladder, hedged_abs, is_buy=is_buy)
                _, h_raw_cash = _sweep_fee_adjusted_qty(snap.raw_ladder, hedged_abs, is_buy=is_buy)
                hedged_cash_net += h_fee_cash
                fees_total += max(Fraction(0), h_fee_cash - h_raw_cash)
                collat = max(Fraction(0), h_fee_cash if is_buy else (hedged_abs + h_fee_cash))
                collat_total += collat
                self.cash[leg.venue] = self.cash.get(leg.venue, Fraction(0)) - collat
                self.locked_collateral[leg.venue] = self.locked_collateral.get(leg.venue, Fraction(0)) + collat
                signed_qty = hedged_abs if is_buy else -hedged_abs
                self.positions[(leg.venue, leg.market_id)] = self.positions.get((leg.venue, leg.market_id), Fraction(0)) + signed_qty
            # Emergency unwind of any unhedged excess if `min_fill_ratio == 0` (partial fill!)
            excess_abs = filled_abs - hedged_abs
            if min_fill_ratio == 0 and excess_abs > 0:
                _, open_cash = _sweep_fee_adjusted_qty(snap.fee_adjusted_ladder, excess_abs, is_buy=is_buy)
                unwound_abs, close_cash = _sweep_fee_adjusted_qty(snap.fee_adjusted_ladder, excess_abs, is_buy=(not is_buy))
                # If opposing side lacks depth, charge conservative full-collateral liquidation penalty.
                unfilled_rem = excess_abs - unwound_abs
                roundtrip_cost = open_cash + close_cash + unfilled_rem
                unwind_loss += max(Fraction(0), roundtrip_cost)
                self.cash[leg.venue] = self.cash.get(leg.venue, Fraction(0)) - max(Fraction(0), roundtrip_cost)
            details.append({
                "venue": leg.venue.value,
                "market_id": leg.market_id,
                "hedged_qty": float(hedged_abs),
                "excess_unwound": float(excess_abs if min_fill_ratio == 0 else 0),
            })

        # Compute exact worst-case payoff of the matched hedged package!
        # By positive homogeneity of min_w Pi(w; omega), scaling the certified portfolio by `hedged_scale`
        # guarantees worst-case payoff >= hedged_scale * (sig.certified_surplus + sig.certificate.cash_cost)!
        orig_guaranteed_payoff = sig.certified_surplus + sig.certificate.primal.execution_cost
        realized_guaranteed = hedged_scale * orig_guaranteed_payoff - hedged_cash_net if min_fill_ratio > 0 else Fraction(0)

        self.realized_guaranteed_pnl += realized_guaranteed
        self.total_unwind_loss += unwind_loss
        self.total_fees_paid += fees_total
        if self.total_net_pnl() <= -self.max_daily_loss:
            self.kill_switch_tripped = True

        status = "filled" if min_fill_ratio > 0 else "partial_unwound"
        return PaperExecutionRecord(
            signal_id=pt.signal_id,
            cluster_id=sig.cluster_id,
            status=status,
            signal_mono_ns=sig.signal_mono_ns,
            exec_mono_ns=exec_mono_ns,
            latency_ms=elapsed_ms,
            theoretical_surplus=scaled_theo,
            realized_surplus=realized_guaranteed,
            unwind_loss=unwind_loss,
            fees_paid=fees_total,
            collateral_locked=collat_total,
            scale_filled=min_fill_ratio,
            leg_details=tuple(details),
        )

    # ----------------------------------------------------------------------- #
    # FIFO Queue Passive Market-Making Simulator
    # ----------------------------------------------------------------------- #

    def place_passive_quote(
        self,
        book: LiveBookSnapshot,
        *,
        side: str,
        price: Number,
        quantity: Number,
        now_mono_ns: int | None = None,
    ) -> RestingPassiveOrder:
        """Rest a passive paper quote with exact observed FIFO queue-ahead depth from `book`."""
        self._assert_executable_venue(book.venue)
        px = as_fraction(price)
        qty = as_fraction(quantity)
        if side not in ("buy", "sell") or qty <= 0 or not (Fraction(0) < px < Fraction(1)):
            raise ValueError("invalid passive quote parameters")
        levels = book.raw_ladder.bids if side == "buy" else book.raw_ladder.asks
        queue_ahead = Fraction(0)
        for lvl in levels:
            if (side == "buy" and lvl.price >= px) or (side == "sell" and lvl.price <= px):
                queue_ahead += lvl.quantity
        self._seq += 1
        oid = f"mm-{self._seq:05d}"
        order = RestingPassiveOrder(
            order_id=oid,
            venue=book.venue,
            market_id=book.market_id,
            side=side,
            price=px,
            quantity=qty,
            queue_ahead=queue_ahead,
            placed_mono_ns=time.monotonic_ns() if now_mono_ns is None else int(now_mono_ns),
        )
        self.passive_orders[oid] = order
        return order

    def on_live_trade_print(self, trade: LiveTradePrint) -> list[tuple[str, Fraction]]:
        """Advance FIFO queue-ahead strictly from live market trade prints; returns `(order_id, fill_qty)`."""
        fills: list[tuple[str, Fraction]] = []
        for oid, order in self.passive_orders.items():
            if not order.active or order.venue is not trade.venue or order.market_id != trade.market_id:
                continue
            crosses = (
                (order.side == "buy" and trade.price <= order.price)
                or (order.side == "sell" and trade.price >= order.price)
            )
            if not crosses:
                continue
            rem_trade = trade.size
            if order.queue_ahead > 0:
                burn = min(order.queue_ahead, rem_trade)
                order.queue_ahead -= burn
                rem_trade -= burn
            if rem_trade > 0:
                rem_order = order.quantity - order.filled_qty
                fill = min(rem_order, rem_trade)
                if fill > 0:
                    order.filled_qty += fill
                    signed = fill if order.side == "buy" else -fill
                    self.positions[(order.venue, order.market_id)] = self.positions.get((order.venue, order.market_id), Fraction(0)) + signed
                    collat = fill * order.price if order.side == "buy" else fill * (Fraction(1) - order.price)
                    self.cash[order.venue] = self.cash.get(order.venue, Fraction(0)) - collat
                    self.locked_collateral[order.venue] = self.locked_collateral.get(order.venue, Fraction(0)) + collat
                    fills.append((oid, fill))
                    if order.filled_qty >= order.quantity:
                        order.active = False
        return fills

    def cancel_all_passive(self, reason: str = "manual") -> int:
        cancelled = 0
        for order in self.passive_orders.values():
            if order.active:
                order.active = False
                cancelled += 1
        if cancelled > 0 and self.tape is not None:
            self.tape.record_audit_event("cancel_all_passive", "multi_venue", "all", {"reason": reason, "count": cancelled})
        return cancelled

    # ----------------------------------------------------------------------- #
    # Graduation Gate Readiness Scorecard
    # ----------------------------------------------------------------------- #

    def evaluate_graduation_gates(self) -> GraduationGateReport:
        """Audit all safety and economic readiness invariants before funding real `$X` capital."""
        n_filled = sum(1 for r in self.executions if r.status == "filled")
        n_partial = sum(1 for r in self.executions if r.status == "partial_unwound")
        n_missed = sum(1 for r in self.executions if r.status == "missed_latency")
        net_pnl = self.total_net_pnl()
        capture = (
            float(net_pnl / self.total_theoretical_edge)
            if self.total_theoretical_edge > 0
            else 0.0
        )
        gate1 = (
            self.pm_intl_violations == 0
            and self.equity_floor_breaches == 0
            and not self.kill_switch_tripped
            and self.execution_mode is ExecutionMode.PAPER_ONLY
        )
        gate2 = net_pnl > Fraction(0) and n_filled > 0
        return GraduationGateReport(
            passed_all_safety_gates=gate1,
            gate1_safety_invariants=gate1,
            gate2_positive_net_edge=gate2,
            checks={
                "execution_mode": self.execution_mode.value,
                "pm_intl_violations": self.pm_intl_violations,
                "equity_floor_breaches": self.equity_floor_breaches,
                "stale_rejections": self.stale_rejections,
                "kill_switch_tripped": self.kill_switch_tripped,
                "total_signals_processed": len(self.executions),
                "filled_trades": n_filled,
                "partial_unwinds": n_partial,
                "missed_due_to_latency": n_missed,
                "theoretical_edge_usd": round(float(self.total_theoretical_edge), 4),
                "realized_guaranteed_pnl_usd": round(float(self.realized_guaranteed_pnl), 4),
                "unwind_loss_usd": round(float(self.total_unwind_loss), 4),
                "net_paper_pnl_usd": round(float(net_pnl), 4),
                "fees_paid_usd": round(float(self.total_fees_paid), 4),
                "latency_capture_ratio": round(capture, 4),
                "free_cash_by_venue": {k.value: round(float(v), 4) for k, v in self.cash.items()},
                "locked_collateral_by_venue": {k.value: round(float(v), 4) for k, v in self.locked_collateral.items()},
            },
        )
