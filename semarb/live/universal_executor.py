"""Stage 3 Unified Execution Engine, CFTC Rule 5.3(n) Compliance Machine & Cash-Reconciled Scoreboard.

Consumes STRICTLY Single-Policy Reconstructed `FundedPolicy` decisions from Pillar 7
(`semarb.growth.coverable_policy` & `semarb.latent.controller`) — making profit/order
policy mismatches, uncalibrated live firing, and Rule 5.3(n)(vii) pre-hedging structurally
unrepresentable.

ARCHITECTURE & VERIFIED PRODUCTION INTERFACES:
1. **Triple-Interlocked Default Safe (`ExecutionMode.PAPER_ONLY`):**
   Live HTTP writes (`POST`/`PUT`) execute ONLY when `execution_mode is ExecutionMode.LIVE_ARMED`
   AND `arm_token == "CONFIRM_LIVE_CAPITAL"` AND `dry_run=False`. `VenueKind.PM_INTL_SIGNAL`
   raises `PermissionError` unconditionally.
2. **Exact Verified Venue Schemas:**
   - **Polymarket US Orders V2 (`POST https://api.polymarket.us/v2/orders`):**
     `marketSlug`, `side` (`"BID"` | `"ASK"`), `price: {value, currency: "USD"}`, decimal
     `quantity` string quantized to `min_trade_qty` (`0.01`), `time_in_force`, `post_only`,
     `Idempotency-Key` header, synchronous `executions` parsing + `ORDER_OUTCOME_UNKNOWN` guard.
   - **Polymarket US RFQ Quotes (`POST /v1/rfqs/quotes` + `PUT /v1/rfqs/{rfqId}/quotes/{quoteId}/confirm`):**
     Mandatory Rule 5.3(n)(ii) two-sided requester-perspective quotes (`buyPrice` = our ask to a
     requester BUY; `sellPrice` = our bid to a requester SELL; `buyPrice > sellPrice`;
     `restRemainder=False`; `postOnly=True`) + last-look cover verification before `confirm`.
   - **Kalshi V2 (`POST /trade-api/v2/portfolio/events/orders`):** `post_only`, `count`, `price`.
3. **Hard CFTC PMUS Rule 5.3(n)(vii) Compliance State Machine (`Rule53nComplianceGuard`):**
   Physically blocks entering, modifying, or canceling ANY constituent-leg order triggered by or
   overlapping with an active RFQ/Quote/last-look/crossing-timer. Permits ONLY pre-existing owned
   inventory cover (`lot.acquired_at_ms < rfq_seen_at_ms`) and post-execution portfolio management
   after the RFQ trade executes or expires.
4. **Two Focused Priority Execution Tracks:**
   - **Track 1 — Covered-Liability RFQ Quoting + Residual Carry-Forward** (`2..50` legs)
   - **Track 2 — Unified Lot-State Continuation & Variable-Quantity Fractional L2 Sub-Baskets**
5. **Cash-Reconciled Monetary Scoreboard (`MonetaryScoreboard` + Pillar 6 `ActionConditionalEProcess`):**
   Deduplicates recurring snapshots of the same resting bid/ask, separates completed-position P&L
   from incomplete/partial-fill losses, reconciles upfront fees and `ACTIVITY_TYPE_TAKER_FEE_REBATE`
   credits 1-to-1 to exchange cash, tracks realized capital-recovery hours, and auto-halts any
   strategy family whose realized edge fails Ville's sequential e-process test.
"""

from __future__ import annotations

from concurrent.futures import Future, ThreadPoolExecutor
from dataclasses import asdict, dataclass, field, replace
from datetime import datetime, timezone
import enum
from fractions import Fraction
from itertools import product
import json
import math
import os
from pathlib import Path
import random
from secrets import randbelow
import sys
from tempfile import NamedTemporaryFile
from threading import Thread
import time
from typing import Any, Callable, Iterable, Mapping, Sequence, TypeVar
from urllib.parse import quote
import uuid

import httpx

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import PrefixUnwindOrder, minimax_prefix_unwind_order
from semarb.growth.capacity_combo_voi import ActionConditionalEProcess
from semarb.growth.coverable_policy import (
    CalibrationKind,
    CommittedComboObligation,
    ConcreteOrderLeg,
    CoveredRFQQuotePlan,
    FundedPolicy,
    InventoryLot,
    LotActionKind,
    LotContinuationOption,
    QuoteExploration,
    can_portfolio_support_joint_actions,
    compute_exact_residual_cover_capacity,
    compute_lot_encumbrance_and_proceeds,
    compute_pooled_portfolio_cover_capacity,
    compute_post_action_cover_capacity_bounds,
    evaluate_lot_continuation_actions,
)
from semarb.growth.endogenous_growth import AnytimeFillTiltLearner
from semarb.growth.sequence_financing import EntailmentCoverGraph
from semarb.latent.controller import (
    BothSidesDecision,
    ControllerCycleSummary,
    DecisionActionKind,
    PublicCoverDemandEvidence,
    UniversalBothSidesController,
)
from semarb.latent.world_model import SemanticSearchPublication, UniversalLatentWorldModel
from semarb.growth.combinatorial_dealership import (
    DealershipClaimSpec,
    OnlineDealershipDualTracker,
    evaluate_parent_multiwave_state_price_demand,
    internalization_dominates_externalization,
    optimal_mirror_descent_step_size,
)
from semarb.growth.s1_seam_consumer import (
    S1PublicationStore,
    S1SettlementInquiryConsumer,
    load_s1_settlement_certificates,
)
from semarb.live.auth import CredentialBundle, ExecutionMode
from semarb.live.execution_state import (
    CashEvent, ExecutionLedger, FeeAssertion, Fill, OrderKnowledge, OrderLifecycleState, OrderObservation,
    OrderSubmission, Settlement, SubmissionOutcome,
    UncertainOrderExposure, compute_dual_outcome_risk, gross_binary_funding_required,
)
from semarb.live.venue_schema import (
    PmusQuoteObservation, PmusTradeActivity, SchemaMismatch, decode_kalshi_create_order_response,
    decode_kalshi_order, decode_kalshi_fill, decode_pmus_quote,
    decode_pmus_activity, decode_pmus_create_order_response,
    PmusBalance, PmusOrder, decode_pmus_balance, decode_pmus_get_order_response, decode_pmus_order, decode_pmus_positions,
)
from semarb.live.feeds import KALSHI_BASE, PMUS_API, USER_AGENT, _frac
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    PMUS_EMPIRICAL_FEES,
    UniversalSnapshot,
    VenueFeeSchedule,
    sha256_canonical,
)


LIVE_ARM_TOKEN = "CONFIRM_LIVE_CAPITAL"
DEFAULT_EXECUTION_LEDGER_PATH = Path("data/execution_ledger.sqlite")
_WorkResult = TypeVar("_WorkResult")


@dataclass(frozen=True, slots=True)
class RestingPassiveOrder:
    """Canonical tracked `0%`-maker resting passive order inside `UniversalExecutionEngine`.

    Realizes `passive_maker_strictly_dominates_taker_cover_acquisition` and
    `shared_bp_fill_auto_cancel_preserves_bankroll_solvency`:
    - On PMUS, rests using per-instrument shared buying power (`$0` aggregate free-BP deduction
      at rest time; `per_instrument_resting_bp <= free_bp[PMUS]`).
    - Upon fill (`fill_resting_passive_order`), pays `$0.00` maker fee, creates a real
      `InventoryLot`, debits `fill_bp` from `free_bp[PMUS]`, and triggers PMUS's automatic
      cross-instrument cancel cascade for any remaining resting orders exceeding post-fill `free_bp`.
    - On Kalshi, locks `buying_power_usd` at rest time and refunds unused BP on cancel or price improvement.
    """

    order_id: str
    venue: VenueKind
    instrument_id: str
    side: str  # "buy_yes" | "sell_yes"
    quantity: Fraction
    limit_price: Fraction
    buying_power_usd: float
    rested_at_ms: int
    policy_id: str
    strategy_family: str
    is_combo: bool = False
    is_exit: bool = False
    target_lot_id: str = ""


@dataclass
class LiveRiskController:
    """Hard pre-trade risk controller enforcing equity reserve floors, caps, and US compliance."""

    starting_equity_by_venue: dict[VenueKind, Fraction]
    reserve_floor_fraction: Fraction = Fraction(25, 100)
    max_single_trade_fraction: Fraction = Fraction(35, 100)
    min_order_notional_usd: Fraction = Fraction(1, 100)
    kill_switch_tripped: bool = False
    kill_reason: str | None = None
    pm_intl_blocked_count: int = 0
    orders_submitted: int = 0

    def __post_init__(self) -> None:
        if VenueKind.PM_INTL_SIGNAL in self.starting_equity_by_venue:
            raise PermissionError("PM_INTL_SIGNAL cannot hold live trading capital")
        self.current_equity_by_venue: dict[VenueKind, Fraction] = dict(self.starting_equity_by_venue)

    @property
    def total_starting_equity(self) -> Fraction:
        return sum(self.starting_equity_by_venue.values(), Fraction(0))

    @property
    def total_current_equity(self) -> Fraction:
        return sum(self.current_equity_by_venue.values(), Fraction(0))

    @property
    def hard_equity_floor(self) -> Fraction:
        return self.total_starting_equity * self.reserve_floor_fraction

    def update_venue_equity(self, venue: VenueKind, equity_usd: Number) -> None:
        self.current_equity_by_venue[venue] = as_fraction(equity_usd)
        if self.total_current_equity <= self.hard_equity_floor:
            self.kill_switch_tripped = True
            self.kill_reason = (
                f"equity_floor_breached: {float(self.total_current_equity):.2f} <= {float(self.hard_equity_floor):.2f}"
            )


def build_kalshi_v2_order_payload(
    *,
    ticker: str,
    side: str,  # "buy_yes" | "sell_yes" | "buy_no" | "sell_no"
    limit_price: Fraction,
    quantity: Fraction,
    client_order_id: str,
    time_in_force: str = "gtc",  # "gtc" | "ioc"
    post_only: bool = True,
    reduce_only: bool = False,
    exchange_index: int = 0,
) -> dict[str, Any]:
    """Build exact Kalshi V2 `POST /trade-api/v2/portfolio/events/orders` JSON payload."""
    tif_map = {"gtc": "good_till_canceled", "ioc": "immediate_or_cancel"}
    if time_in_force not in tif_map:
        raise ValueError(f"Unsupported Kalshi tif {time_in_force!r}")
    if post_only and time_in_force != "gtc":
        raise ValueError("Kalshi post_only=True requires time_in_force='gtc'")
    if quantity <= 0:
        raise ValueError("Kalshi order quantity must be positive")
    if side == "buy_yes":
        k_side, px = "bid", limit_price
    elif side == "sell_yes":
        k_side, px = "ask", limit_price
    elif side == "buy_no":
        k_side, px = "ask", Fraction(1) - limit_price
    elif side == "sell_no":
        k_side, px = "bid", Fraction(1) - limit_price
    else:
        raise ValueError(f"Unsupported Kalshi side {side!r}")
    return {
        "ticker": ticker,
        "client_order_id": client_order_id,
        "side": k_side,
        "count": _fixed_decimal(quantity, 2),
        "price": _format_price_decimal(px, keep_trailing_zeroes=True),
        "time_in_force": tif_map[time_in_force],
        "self_trade_prevention_type": "taker_at_cross",
        "post_only": bool(post_only),
        "cancel_order_on_pause": True,
        "reduce_only": bool(reduce_only and time_in_force == "ioc"),
        "subaccount": 0,
        "exchange_index": int(exchange_index),
    }


# --------------------------------------------------------------------------- #
# 1. Hard CFTC PMUS Rule 5.3(n)(ii)-(viii) Compliance State Machine
# --------------------------------------------------------------------------- #


class Rule53nComplianceViolation(PermissionError):
    """Raised whenever an execution action violates Polymarket US Rule 5.3(n)(ii)-(viii)."""


class RFQQuoteLifecycleState(str, enum.Enum):
    QUOTED = "quoted"
    ACCEPTED_LAST_LOOK = "accepted_last_look"
    CONFIRMED_CROSSING_TIMER = "confirmed_crossing_timer"
    ORDER_SUBMITTED = "order_submitted"
    ORDER_RECONCILED = "order_reconciled"
    EXECUTED = "executed"
    EXPIRED = "expired"
    DECLINED = "declined"


@dataclass
class ActiveRFQQuoteState:
    """Tracks one live RFQ quote lifecycle through last-look and crossing timer."""

    rfq_id: str
    quote_id: str
    combo_symbol: str
    constituent_leg_ids: frozenset[str]
    cover_lot_ids: frozenset[str]
    rfq_seen_at_ms: int
    quoted_at_ms: int
    buy_price_requester: float   # PMUS `buyPrice`: requester BUYs, we SELL
    sell_price_requester: float  # PMUS `sellPrice`: requester SELLs, we BUY
    quantity_contracts: float
    is_accelerated: bool = False
    state: RFQQuoteLifecycleState = RFQQuoteLifecycleState.QUOTED
    quote_expiry_ms: int | None = None
    last_look_deadline_ms: int | None = None
    crossing_timer_deadline_ms: int | None = None
    combo_signed_legs: tuple[tuple[str, str], ...] = ()
    retained_payout_strip: tuple[tuple[tuple[str, str], ...], float] | None = None
    wire_instruction_id: int | None = None
    maker_order_id: str | None = None

    def __post_init__(self) -> None:
        if self.quote_expiry_ms is None:
            # Default 5-minute quote expiry so stale RFQs NEVER lock legs/cover lots forever!
            self.quote_expiry_ms = int(self.quoted_at_ms) + 300_000

    @property
    def is_information_barrier_active(self) -> bool:
        return self.state in (
            RFQQuoteLifecycleState.QUOTED,
            RFQQuoteLifecycleState.ACCEPTED_LAST_LOOK,
            RFQQuoteLifecycleState.CONFIRMED_CROSSING_TIMER,
        )

    @property
    def reserves_cover(self) -> bool:
        return self.is_information_barrier_active or self.state is RFQQuoteLifecycleState.ORDER_SUBMITTED


class Rule53nComplianceGuard:
    """Enforces Polymarket US Rulebook Rule 5.3(n)(ii)-(viii) physically in code.

    Key verbatim rules enforced:
    - **Rule 5.3(n)(ii):** Mandatory bona fide two-sided quotes (`buyPrice` + `sellPrice`),
      exact RFQ size, full collateralization, strictly private visibility.
    - **Rule 5.3(n)(iii)-(iv):** Last-look confirmation (`30s` / `1s` Accelerated) ONLY when
      pre-existing covering inventory remains intact, followed by irrevocable crossing timer
      (`15s` / `1s` Accelerated).
    - **Rule 5.3(n)(vii):** Hard information barrier prohibiting entering, modifying, or
      canceling ANY constituent-leg order based on private RFQ/Quote/acceptance info while
      the RFQ/Quote/timer is active.
    """

    def __init__(self) -> None:
        self.quotes: dict[str, ActiveRFQQuoteState] = {}  # keyed by quote_id
        self.blocked_violations: list[dict[str, Any]] = []

    def expire_stale_quotes(self, now_ms: int) -> list[str]:
        """Auto-expire quotes past their quote/last-look/crossing-timer deadlines so legs never deadlock."""
        expired_ids: list[str] = []
        for qid, q in self.quotes.items():
            if q.wire_instruction_id is not None or not q.is_information_barrier_active:
                continue
            if q.state is RFQQuoteLifecycleState.QUOTED and q.quote_expiry_ms is not None and now_ms > q.quote_expiry_ms:
                q.state = RFQQuoteLifecycleState.EXPIRED
                expired_ids.append(qid)
            elif (
                q.state is RFQQuoteLifecycleState.ACCEPTED_LAST_LOOK
                and q.last_look_deadline_ms is not None
                and now_ms > q.last_look_deadline_ms
            ):
                q.state = RFQQuoteLifecycleState.EXPIRED
                expired_ids.append(qid)
            elif (
                q.state is RFQQuoteLifecycleState.CONFIRMED_CROSSING_TIMER
                and q.crossing_timer_deadline_ms is not None
                and now_ms > q.crossing_timer_deadline_ms + 15_000
            ):
                q.state = RFQQuoteLifecycleState.EXPIRED
                expired_ids.append(qid)
        return expired_ids

    def active_committed_obligations(self, *, exclude_quote_id: str | None = None) -> tuple[CommittedComboObligation, ...]:
        """Return each outstanding payout reservation once, independent of accounting-lot splits.

        Grounded in Lean `single_commitment_lot_split_invariance`, `unresolved_combo_fail_closed_preserves_coverage`,
        and `retained_parent_payoff_iff_joint_delivery`:
        - A quoted sale `q · H` with retained `a`-unit strip `a · (P - H)` reserves `a · P + (q - a) · H`.
        - Unknown signed legs (`()`) stay unresolved so the pooled solver fails closed conservatively.
        """
        out: list[CommittedComboObligation] = []
        for qid, q in self.quotes.items():
            if not q.reserves_cover or qid == exclude_quote_id:
                continue
            primary_cid = sorted(q.cover_lot_ids)[0] if q.cover_lot_ids else ""
            qty_rem = float(q.quantity_contracts)
            if q.retained_payout_strip is not None:
                parent_legs, retained_qty = q.retained_payout_strip
                ret_f = float(retained_qty)
                if ret_f > 1e-12:
                    out.append(
                        CommittedComboObligation(
                            obligation_id=f"retained:{qid}",
                            cover_lot_id=primary_cid,
                            combo_symbol=q.combo_symbol,
                            combo_legs=tuple(parent_legs),
                            quantity_contracts=ret_f,
                            status="active_quote",
                        )
                    )
                    qty_rem -= ret_f
            if qty_rem > 1e-12:
                out.append(
                    CommittedComboObligation(
                        obligation_id=f"active_quote:{qid}",
                        cover_lot_id=primary_cid,
                        combo_symbol=q.combo_symbol,
                        combo_legs=tuple(q.combo_signed_legs),
                        quantity_contracts=qty_rem,
                        status="active_quote",
                    )
                )
        return tuple(out)

    def encumbered_qty_for_lot(
        self,
        lot_id: str,
        *,
        exclude_quote_id: str | None = None,
        owned_inventory: Sequence[InventoryLot] = (),
        target_combo_legs: Sequence[tuple[str, str]] = (),
    ) -> float:
        """Exact contracts of `lot_id` encumbered by BOTH active quotes AND open executed short combos!"""
        if target_combo_legs and owned_inventory:
            for l in owned_inventory:
                lk = l.lot_id or f"{l.venue.value}:{l.instrument_id}"
                if lk == lot_id:
                    rem = compute_exact_residual_cover_capacity(
                        l,
                        target_combo_legs,
                        owned_inventory=owned_inventory,
                        committed_obligations=self.active_committed_obligations(exclude_quote_id=exclude_quote_id),
                    )
                    return max(0.0, float(abs(l.net_qty)) - rem)
        return sum(
            q.quantity_contracts
            for qid, q in self.quotes.items()
            if q.reserves_cover and qid != exclude_quote_id and lot_id in q.cover_lot_ids
        )

    @property
    def restricted_constituent_instruments(self) -> dict[str, list[str]]:
        """Map restricted constituent `market_id` -> active `rfq_id`s under Rule 5.3(n)(vii)."""
        restricted: dict[str, list[str]] = {}
        for q in self.quotes.values():
            if not q.is_information_barrier_active:
                continue
            for mid in q.constituent_leg_ids:
                restricted.setdefault(mid, []).append(q.rfq_id)
        return restricted

    def validate_two_sided_rfq_quote(
        self,
        *,
        rfq_id: str,
        rfq_seen_at_ms: int,
        buy_price_requester: float,
        sell_price_requester: float,
        quantity_contracts: float,
        cover_lots: Sequence[InventoryLot],
        free_buying_power_usd: float,
        required_buying_power_usd: float,
        owned_inventory: Sequence[InventoryLot] = (),
        target_combo_legs: Sequence[tuple[str, str]] = (),
        entailment_graph: EntailmentCoverGraph | None = None,
        extra_committed_obligations: Sequence[CommittedComboObligation] = (),
    ) -> None:
        """Validate Rule 5.3(n)(ii) two-sided quote, collateralization, pre-existing cover & exact residual capacity."""
        if not rfq_id:
            raise Rule53nComplianceViolation("Rule 5.3(n)(ii): rfq_id is required")
        if quantity_contracts <= 0.0:
            raise Rule53nComplianceViolation("Rule 5.3(n)(ii): RFQ quote quantity must be positive")
        if not (0.0 < sell_price_requester < buy_price_requester < 1.0):
            raise Rule53nComplianceViolation(
                f"Rule 5.3(n)(ii): invalid two-sided quote prices (sellPrice={sell_price_requester}, buyPrice={buy_price_requester}); "
                "must satisfy 0 < sellPrice (our bid) < buyPrice (our ask) < 1"
            )
        if required_buying_power_usd > free_buying_power_usd + 1e-6:
            raise Rule53nComplianceViolation(
                f"Rule 5.3(n)(ii): insufficient collateral (${free_buying_power_usd:.4f} < ${required_buying_power_usd:.4f})"
            )
        if not cover_lots:
            raise Rule53nComplianceViolation(
                "Rule 5.3(n)(vii): covered RFQ quoting requires pre-existing owned inventory (zero pre-hedging allowed)"
            )
        active_obs = self.active_committed_obligations() + tuple(extra_committed_obligations)
        for lot in cover_lots:
            if lot.acquired_at_ms > 0 and rfq_seen_at_ms > 0 and lot.acquired_at_ms >= rfq_seen_at_ms:
                msg = (
                    f"Rule 5.3(n)(vii): cover lot {lot.lot_id or lot.instrument_id} acquired_at_ms={lot.acquired_at_ms} "
                    f">= rfq_seen_at_ms={rfq_seen_at_ms} (looks like prohibited pre-hedging!)"
                )
                self.blocked_violations.append({"rule": "5.3(n)(vii)", "rfq_id": rfq_id, "reason": msg})
                raise Rule53nComplianceViolation(msg)
        if target_combo_legs:
            # Canonical pooled portfolio residual check (`pooled_portfolio_residual_floor_exact`):
            # allows pooled fungible lots (e.g. 6A + 6A covering 10AB) while failing closed on
            # unresolved short combos and preventing double-promising!
            inv_for_check = list(owned_inventory) if owned_inventory else list(cover_lots)
            for l in cover_lots:
                if not any((x is l) or (l.lot_id and x.lot_id == l.lot_id) for x in inv_for_check):
                    inv_for_check.append(l)
            unencumbered = compute_pooled_portfolio_cover_capacity(
                target_combo_legs,
                venue=VenueKind.PMUS,
                owned_inventory=inv_for_check,
                committed_obligations=active_obs,
                entailment_graph=entailment_graph,
            )
            if unencumbered + 1e-9 < quantity_contracts:
                msg = (
                    f"Rule 5.3(n)(ii): pooled portfolio cover double-encumbrance blocked "
                    f"(unencumbered={unencumbered:.2f} < required={quantity_contracts:.2f})"
                )
                self.blocked_violations.append({"rule": "5.3(n)(ii)_double_encumbrance", "rfq_id": rfq_id, "reason": msg})
                raise Rule53nComplianceViolation(msg)
        else:
            for lot in cover_lots:
                lot_key = lot.lot_id or f"{lot.venue.value}:{lot.instrument_id}"
                already_encumbered = self.encumbered_qty_for_lot(lot_key)
                unencumbered = float(abs(lot.net_qty)) - already_encumbered
                if unencumbered + 1e-9 < quantity_contracts:
                    msg = (
                        f"Rule 5.3(n)(ii): cover lot {lot_key!r} double-encumbrance blocked "
                        f"(unencumbered={unencumbered:.2f} < required={quantity_contracts:.2f}, encumbered={already_encumbered:.2f})"
                    )
                    self.blocked_violations.append({"rule": "5.3(n)(ii)_double_encumbrance", "rfq_id": rfq_id, "reason": msg})
                    raise Rule53nComplianceViolation(msg)

    def register_quoted_rfq(self, state: ActiveRFQQuoteState) -> None:
        self.quotes[state.quote_id] = state

    def on_requester_acceptance(self, quote_id: str, *, accepted_at_ms: int,
                               confirm_by_ms: int | None = None) -> ActiveRFQQuoteState:
        st = self.quotes[quote_id]
        st.state = RFQQuoteLifecycleState.ACCEPTED_LAST_LOOK
        window_ms = 1_000 if st.is_accelerated else 30_000
        st.last_look_deadline_ms = confirm_by_ms if confirm_by_ms is not None else accepted_at_ms + window_ms
        return st

    def can_confirm_last_look(
        self,
        quote_id: str,
        *,
        now_ms: int,
        current_owned_lots: Sequence[InventoryLot],
        entailment_graph: EntailmentCoverGraph | None = None,
        extra_committed_obligations: Sequence[CommittedComboObligation] = (),
    ) -> tuple[bool, str]:
        """Verify last-look deadline AND that pre-existing covering inventory is still intact."""
        st = self.quotes.get(quote_id)
        if st is None:
            return False, "unknown_quote_id"
        if st.state is not RFQQuoteLifecycleState.ACCEPTED_LAST_LOOK:
            return False, f"invalid_state:{st.state.value}"
        if st.last_look_deadline_ms is not None and now_ms > st.last_look_deadline_ms:
            if st.wire_instruction_id is None:
                st.state = RFQQuoteLifecycleState.EXPIRED
            return False, "last_look_window_expired"
        owned_by_id = {
            (l.lot_id or f"{l.venue.value}:{l.instrument_id}"): l
            for l in current_owned_lots
            if abs(l.net_qty) > 0
        }
        other_obs = self.active_committed_obligations(exclude_quote_id=quote_id) + tuple(extra_committed_obligations)
        if st.retained_payout_strip is not None:
            parent_legs, retained_qty = st.retained_payout_strip
            add_shorts: list[tuple[Sequence[tuple[str, str]], float]] = [(parent_legs, float(retained_qty))]
            rem_q = float(st.quantity_contracts) - float(retained_qty)
            if rem_q > 1e-12:
                add_shorts.append((st.combo_signed_legs, rem_q))
            if not can_portfolio_support_joint_actions(
                owned_inventory=current_owned_lots,
                committed_obligations=other_obs,
                entailment_graph=entailment_graph,
                additional_short_combos=add_shorts,
            ):
                if st.wire_instruction_id is None:
                    st.state = RFQQuoteLifecycleState.DECLINED
                return False, "retained_payout_strip_unfunded"
        if st.combo_signed_legs:
            unencumbered = compute_pooled_portfolio_cover_capacity(
                st.combo_signed_legs,
                venue=VenueKind.PMUS,
                owned_inventory=current_owned_lots,
                committed_obligations=other_obs,
                entailment_graph=entailment_graph,
            )
            if unencumbered + 1e-9 < st.quantity_contracts:
                if st.wire_instruction_id is None:
                    st.state = RFQQuoteLifecycleState.DECLINED
                return False, f"cover_lot_missing_or_double_encumbered:pooled({unencumbered:.2f}<{st.quantity_contracts:.2f})"
            return True, "ok"
        for cid in st.cover_lot_ids:
            lot = owned_by_id.get(cid)
            if lot is None:
                if st.wire_instruction_id is None:
                    st.state = RFQQuoteLifecycleState.DECLINED
                return False, f"cover_lot_missing_or_double_encumbered:{cid}"
            other_enc = self.encumbered_qty_for_lot(cid, exclude_quote_id=quote_id)
            unencumbered = float(abs(lot.net_qty)) - other_enc
            if unencumbered + 1e-9 < st.quantity_contracts:
                if st.wire_instruction_id is None:
                    st.state = RFQQuoteLifecycleState.DECLINED
                return False, f"cover_lot_missing_or_double_encumbered:{cid}"
        return True, "ok"

    def mark_confirmed_crossing_timer(self, quote_id: str, *, confirmed_at_ms: int) -> ActiveRFQQuoteState:
        st = self.quotes[quote_id]
        st.state = RFQQuoteLifecycleState.CONFIRMED_CROSSING_TIMER
        timer_ms = 1_000 if st.is_accelerated else 15_000
        st.crossing_timer_deadline_ms = confirmed_at_ms + timer_ms
        return st

    def mark_terminal(self, quote_id: str, state: RFQQuoteLifecycleState) -> ActiveRFQQuoteState:
        if state not in (
            RFQQuoteLifecycleState.EXECUTED,
            RFQQuoteLifecycleState.ORDER_RECONCILED,
            RFQQuoteLifecycleState.EXPIRED,
            RFQQuoteLifecycleState.DECLINED,
        ):
            raise ValueError(f"Expected terminal RFQ state, got {state}")
        st = self.quotes[quote_id]
        st.state = state
        return st

    def check_order_action_allowed(
        self,
        *,
        action: str,  # "create" | "modify" | "cancel"
        instrument_id: str,
        triggered_by_rfq_id: str | None = None,
    ) -> None:
        """HARD Rule 5.3(n)(vii) gate before ANY straight-leg order create/modify/cancel."""
        if triggered_by_rfq_id is not None:
            # Any non-RFQ-quote action triggered by an active RFQ/acceptance is strictly forbidden!
            active_match = [
                q for q in self.quotes.values()
                if q.rfq_id == triggered_by_rfq_id and q.is_information_barrier_active
            ]
            if active_match or action in ("create", "modify", "cancel"):
                msg = (
                    f"Rule 5.3(n)(vii) HARD BLOCK: cannot {action} constituent order on {instrument_id!r} "
                    f"triggered by RFQ {triggered_by_rfq_id!r}"
                )
                self.blocked_violations.append({"rule": "5.3(n)(vii)", "instrument_id": instrument_id, "action": action, "reason": msg})
                raise Rule53nComplianceViolation(msg)

        restricted = self.restricted_constituent_instruments.get(instrument_id)
        if restricted:
            msg = (
                f"Rule 5.3(n)(vii) HARD BLOCK: cannot {action} order on constituent leg {instrument_id!r} "
                f"while RFQ(s) {restricted} remain in active quote/last-look/crossing-timer state"
            )
            self.blocked_violations.append(
                {"rule": "5.3(n)(vii)", "instrument_id": instrument_id, "action": action, "rfqs": restricted, "reason": msg}
            )
            raise Rule53nComplianceViolation(msg)


# --------------------------------------------------------------------------- #
# 2. Exact Verified Payload Builders (PMUS /v2/orders, /v1/rfqs/quotes, Kalshi V2)
# --------------------------------------------------------------------------- #


def _fixed_decimal(amount: Fraction, places: int) -> str:
    """Serialize a wire amount whose decimal digits reproduce the funded amount."""
    if type(places) is not int or places < 0:
        raise ValueError("decimal precision must be a nonnegative integer")
    scale = 10 ** places
    ticks = as_fraction(amount) * scale
    if ticks.denominator != 1:
        raise ValueError(f"{amount} is not representable with {places} decimal places")
    whole, tail = divmod(abs(ticks.numerator), scale)
    sign = "-" if ticks < 0 else ""
    return f"{sign}{whole}.{tail:0{places}d}" if places else f"{sign}{whole}"


def _format_qty_decimal(qty: Fraction, min_step: Fraction = Fraction(1, 100)) -> str:
    """Serialize the exact PMUS order quantity on the listing's quantity grid."""
    if qty <= 0 or min_step <= 0:
        raise ValueError(f"Invalid qty={qty} or min_step={min_step}")
    if qty % min_step:
        raise ValueError(f"Quantity {qty} must be a multiple of listing step {min_step}")
    return _fixed_decimal(qty, 6).rstrip("0").rstrip(".")


def _format_price_decimal(px: Fraction, decimals: int = 4, *, keep_trailing_zeroes: bool = False) -> str:
    """Format a native PMUS or Kalshi event-market price in dollars."""
    if not (Fraction(0) < px < Fraction(1)):
        raise ValueError(f"Contract price must lie strictly in (0, 1), got {px}")
    wire = _fixed_decimal(px, decimals)
    return wire if keep_trailing_zeroes else wire.rstrip("0").rstrip(".")


def build_pmus_v2_order_payload(
    *,
    market_slug: str,
    side: str,  # "buy_yes" | "sell_yes" | "BID" | "ASK"
    limit_price: Fraction,
    quantity: Fraction,
    min_trade_qty: Fraction = Fraction(1, 100),
    time_in_force: str = "gtc",  # "gtc" | "ioc"
    post_only: bool = True,
    price_decimals: int = 4,
) -> dict[str, Any]:
    """Build exact verbatim `POST https://api.polymarket.us/v2/orders` JSON request body."""
    side_map = {
        "buy_yes": "BID",
        "BID": "BID",
        "sell_yes": "ASK",
        "ASK": "ASK",
    }
    tif_map = {
        "gtc": "TIME_IN_FORCE_GOOD_TILL_CANCEL",
        "ioc": "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
    }
    if side not in side_map:
        raise ValueError(f"Unsupported PMUS v2 side {side!r}; expected buy_yes/sell_yes/BID/ASK")
    if time_in_force not in tif_map:
        raise ValueError(f"Unsupported PMUS v2 time_in_force {time_in_force!r}; expected gtc/ioc")
    if post_only and time_in_force != "gtc":
        raise ValueError("PMUS v2 post_only=True requires time_in_force='gtc'")
    return {
        "marketSlug": market_slug,
        "side": side_map[side],
        "price": {
            "value": _format_price_decimal(limit_price, price_decimals),
            "currency": "USD",
        },
        "quantity": _format_qty_decimal(quantity, min_trade_qty),
        "time_in_force": tif_map[time_in_force],
        "post_only": bool(post_only),
    }


def _order_authorization_key(venue: VenueKind, policy_id: str, authorization_id: str | None) -> str:
    if authorization_id is None:
        return json.dumps([f"{venue.value}_order", "direct", policy_id])
    return json.dumps([f"{venue.value}_order", "authorized", authorization_id])


def _pmus_order_terms(leg: ConcreteOrderLeg, tif: str, closing: bool) -> tuple[dict[str, Any], UncertainOrderExposure]:
    payload = build_pmus_v2_order_payload(
        market_slug=leg.instrument_id, side=leg.side, limit_price=leg.limit_price, quantity=leg.quantity,
        min_trade_qty=leg.min_trade_qty, time_in_force=tif, post_only=leg.post_only,
    )
    price = Fraction(payload["price"]["value"])
    quantity = Fraction(payload["quantity"])
    cap = PMUS_EMPIRICAL_FEES.fee_reserve(quantity, price, leg.side, leg.post_only, leg.is_combo)
    knowledge = OrderKnowledge(leg.venue, None, quantity, OrderLifecycleState.UNKNOWN, None, None, Fraction(0))
    return payload, UncertainOrderExposure(leg.venue, leg.instrument_id, leg.side, price, knowledge, cap, closing)


def build_pmus_rfq_quote_payload(
    *,
    rfq_id: str,
    our_ask_for_requester_buy: Fraction,
    our_bid_for_requester_sell: Fraction,
    rest_remainder: bool = False,
    post_only: bool = True,
) -> dict[str, Any]:
    """Build exact verbatim `POST https://api.polymarket.us/v1/rfqs/quotes` request body.

    EXACT POLARITY VERIFIED AGAINST OPENAPI SCHEMA (`create-quote.md`):
    - `buyPrice`: Price offered for a requester BUY order; **the quote creator takes SELL** (our ASK!).
    - `sellPrice`: Price offered for a requester SELL order; **the quote creator takes BUY** (our BID!).
    Therefore `buyPrice > sellPrice` strictly!
    """
    if not rfq_id:
        raise ValueError("rfq_id must be non-empty")
    if not (Fraction(0) < our_bid_for_requester_sell < our_ask_for_requester_buy < Fraction(1)):
        raise ValueError(
            f"Invalid two-sided RFQ prices: our_bid={our_bid_for_requester_sell}, "
            f"our_ask={our_ask_for_requester_buy}; require 0 < our_bid < our_ask < 1"
        )
    return {
        "rfqId": rfq_id,
        "buyPrice": _format_price_decimal(our_ask_for_requester_buy, 4),
        "sellPrice": _format_price_decimal(our_bid_for_requester_sell, 4),
        "restRemainder": bool(rest_remainder),
        "postOnly": bool(post_only),
    }


@dataclass(frozen=True, slots=True)
class ParsedV2OrderResponse:
    """Execution amounts for simulated submissions and the Kalshi transport."""

    order_id: str | None
    lifecycle_state: OrderLifecycleState
    filled_qty: Fraction
    leaves_qty: Fraction | None
    avg_fill_price: Fraction | None
    upfront_fee_usd: Fraction
    error_reason: str | None = None


def _accepted_for_resting(submission: OrderSubmission | ParsedV2OrderResponse) -> bool:
    if isinstance(submission, OrderSubmission):
        if submission.confirmed_filled_qty == 0:
            if submission.state is OrderLifecycleState.WORKING:
                return True
            if submission.is_final:
                return False
        raise RuntimeError(f"Order {submission.order_id} requires reconciliation before recording resting size")
    return submission.lifecycle_state not in (OrderLifecycleState.REJECTED, OrderLifecycleState.UNKNOWN)


def _booking_amounts(
    submission: OrderSubmission | ParsedV2OrderResponse,
    leg: ConcreteOrderLeg,
) -> tuple[Fraction, Fraction, Fraction]:
    if isinstance(submission, OrderSubmission):
        quantity = submission.confirmed_filled_qty
        price = submission.avg_fill_price
        fee = submission.fee_usd
        if quantity == 0:
            return Fraction(0), leg.limit_price, Fraction(0)
        if quantity is None or price is None or fee is None:
            raise RuntimeError(f"Order {submission.order_id} requires reconciliation before booking")
        return quantity, price, fee

    quantity = submission.filled_qty
    price = submission.avg_fill_price if submission.avg_fill_price is not None else leg.limit_price
    fee = submission.upfront_fee_usd
    if fee == 0:
        fee = leg.upfront_fee_usd * quantity / leg.quantity
    return quantity, price, fee


# --------------------------------------------------------------------------- #
# 3. Cash-Reconciled Monetary Scoreboard + Pillar 6 ActionConditionalEProcess
# --------------------------------------------------------------------------- #


@dataclass
class _BookCapacityTracker:
    """Deduplicates recurring snapshots of the exact same resting level until replenished."""

    last_qty: float
    credited_distinct_qty: float
    credited_distinct_dollars: float
    replenishment_events: int = 0


@dataclass(frozen=True, slots=True)
class ExchangeReconciliationSnapshot:
    """1-to-1 balance reconciliation against live exchange accounts & activity feeds."""

    reconciled_at_utc: str
    starting_cash_usd: float
    expected_cash_usd: float | None
    observed_exchange_cash_usd: float | None
    unattributed_cash_drift_usd: float | None
    unattributed_cash_drift_ranges_usd: tuple[tuple[float, float], ...]
    locked_open_buying_power_usd: float
    rebate_activities_count: int | None
    rebates_credited_usd: float | None


class MonetaryScoreboard:
    """Reviewer-grade cash-reconciled monetary scoreboard (ZERO vanity metrics!).

    Tracks:
    1. **Distinct executable dollars by size bucket** — deduplicating recurring snapshots of
       the same bid/ask until replenishment is observed!
    2. **Completed-position realized P&L** vs. **incomplete / partial-fill losses** (explicitly
       separated so unfinished trades are never hidden!).
    3. **Upfront fees paid** vs. **exchange rebates credited** (`ACTIVITY_TYPE_TAKER_FEE_REBATE`
       reconciled strictly separately from strategy trading P&L!).
    4. **Realized hours to cash recovery** (capital velocity on a `$178` account!).
    5. **Pillar 6 `ActionConditionalEProcess` per strategy family** — Ville's sequential test
       auto-halting any drifting strategy without fabricating evidence on untried actions!
    """

    SIZE_BUCKETS: tuple[tuple[str, float, float], ...] = (
        ("$0-$5", 0.0, 5.0),
        ("$5-$25", 5.0, 25.0),
        ("$25-$100", 25.0, 100.0),
        ("$100+", 100.0, float("inf")),
    )

    def __init__(
        self,
        *,
        starting_cash_usd: float = 0.0,
        eprocess_alpha: float = 0.05,
    ) -> None:
        self.starting_cash_usd = float(starting_cash_usd)
        self.eprocess_alpha = float(eprocess_alpha)
        self._book_trackers: dict[tuple[str, str, str, float], _BookCapacityTracker] = {}
        self.distinct_dollars_by_bucket: dict[str, float] = {name: 0.0 for name, _, _ in self.SIZE_BUCKETS}

        # Realized cash ledger (strictly separating LIVE vs PAPER so paper fills NEVER pollute live cash reconciliation!)
        self.completed_trades_count: int = 0
        self.completed_position_realized_pnl_usd: float = 0.0
        self.live_completed_realized_pnl_usd: float = 0.0
        self.paper_completed_realized_pnl_usd: float = 0.0
        self.open_locked_positions_count: int = 0
        self.open_locked_floor_pnl_usd: float = 0.0
        self.open_locked_bp_usd: float = 0.0
        self._open_positions: dict[str, dict[str, Any]] = {}
        self.incomplete_trades_count: int = 0
        self.incomplete_partial_fill_loss_usd: float = 0.0
        self.live_incomplete_partial_fill_loss_usd: float = 0.0
        self.paper_incomplete_partial_fill_loss_usd: float = 0.0
        self.upfront_fees_paid_usd: float = 0.0
        self.rebate_credit_ranges = ((Fraction(0), Fraction(0)),)
        self.rebate_activity_count: int | None = 0
        self.opening_rebate_amount: Fraction | None = None
        self.capital_recovery_hours: list[float] = []
        self.paper_simulated_fills_count: int = 0
        self.real_exchange_fills_count: int = 0
        self.trade_journal: list[dict[str, Any]] = []

        # Pillar 6 Action-Conditional E-Process per strategy family
        self._eprocess_by_strategy: dict[str, ActionConditionalEProcess] = {}
        self._halted_strategies: dict[str, str] = {}

    def _bucket_for(self, dollars: float) -> str:
        for name, lo, hi in self.SIZE_BUCKETS:
            if lo <= dollars < hi:
                return name
        return "$100+"

    def record_executable_level_observation(
        self,
        *,
        venue: VenueKind,
        instrument_id: str,
        side: str,
        price: float,
        available_qty: float,
        explicit_trade_print_replenished: bool = False,
    ) -> float:
        """Credit ONLY genuinely new / replenished executable capacity (returns newly credited USD)."""
        if available_qty <= 0.0 or not (0.0 < price < 1.0):
            return 0.0
        key = (venue.value, instrument_id, side, round(price, 4))
        unit_val = price if side in ("buy_yes", "ask", "ASK") else (1.0 - price)
        tracker = self._book_trackers.get(key)
        if tracker is None:
            new_dollars = available_qty * unit_val
            self._book_trackers[key] = _BookCapacityTracker(
                last_qty=available_qty,
                credited_distinct_qty=available_qty,
                credited_distinct_dollars=new_dollars,
            )
            self.distinct_dollars_by_bucket[self._bucket_for(new_dollars)] += new_dollars
            return new_dollars

        # Recurring snapshot of the exact same (or smaller) resting level -> ZERO double counting!
        if explicit_trade_print_replenished:
            added_qty = available_qty
            tracker.replenishment_events += 1
        elif available_qty > tracker.last_qty + 1e-6:
            added_qty = available_qty - tracker.last_qty
            tracker.replenishment_events += 1
        else:
            tracker.last_qty = available_qty
            return 0.0

        added_dollars = added_qty * unit_val
        tracker.last_qty = available_qty
        tracker.credited_distinct_qty += added_qty
        tracker.credited_distinct_dollars += added_dollars
        self.distinct_dollars_by_bucket[self._bucket_for(added_dollars)] += added_dollars
        return added_dollars

    def _eprocess(self, strategy_family: str) -> ActionConditionalEProcess:
        ep = self._eprocess_by_strategy.get(strategy_family)
        if ep is None:
            # Pillar 6 ActionConditionalEProcess testing H0: "edge_holds" (win/expected outcome prob >= 0.75)
            # Against repeated losses (outcome_idx=1), KT q_t concentrates on 1 and rejects H0 via Ville's inequality!
            ep = ActionConditionalEProcess(
                num_outcomes=2,
                candidate_models={"edge_holds": {strategy_family: (0.75, 0.25)}},
                alpha=self.eprocess_alpha,
            )
            self._eprocess_by_strategy[strategy_family] = ep
        return ep

    def is_strategy_halted(self, strategy_family: str) -> tuple[bool, str | None]:
        reason = self._halted_strategies.get(strategy_family)
        return (reason is not None), reason

    def record_completed_trade(
        self,
        *,
        policy_id: str,
        strategy_family: str,
        gross_pnl_usd: float,
        upfront_fee_usd: float,
        predicted_edge_usd: float,
        buying_power_usd: float,
        hours_to_cash_recovery: float,
        is_paper_simulation: bool,
        fill_assumption_note: str = "",
        exchange_trade_ids: Sequence[str] = (),
    ) -> None:
        """Record a completed position (both entry & completion/settlement reconciled)."""
        net_pnl = float(gross_pnl_usd) - float(upfront_fee_usd)
        self.completed_trades_count += 1
        self.completed_position_realized_pnl_usd += net_pnl
        self.upfront_fees_paid_usd += float(upfront_fee_usd)
        self.capital_recovery_hours.append(max(0.0, float(hours_to_cash_recovery)))
        if is_paper_simulation:
            self.paper_simulated_fills_count += 1
            self.paper_completed_realized_pnl_usd += net_pnl
        else:
            self.real_exchange_fills_count += 1
            self.live_completed_realized_pnl_usd += net_pnl

        # Update Pillar 6 ActionConditionalEProcess ONLY on real/settled executions (outcome 0 = positive/expected edge, 1 = shortfall/loss)
        if not is_paper_simulation and buying_power_usd > 0.0:
            ep = self._eprocess(strategy_family)
            outcome_idx = 0 if net_pnl >= min(0.0, predicted_edge_usd) and net_pnl > 0.0 else 1
            ep.observe(action=strategy_family, outcome_idx=outcome_idx)
            if "edge_holds" not in ep.surviving_models():
                self._halted_strategies[strategy_family] = (
                    f"ville_eprocess_halted: E={ep.e_value('edge_holds'):.2f} >= {1.0/self.eprocess_alpha:.1f} (alpha={self.eprocess_alpha})"
                )

        self.trade_journal.append(
            {
                "kind": "completed",
                "policy_id": policy_id,
                "strategy_family": strategy_family,
                "gross_pnl_usd": round(gross_pnl_usd, 6),
                "upfront_fee_usd": round(upfront_fee_usd, 6),
                "net_pnl_usd": round(net_pnl, 6),
                "predicted_edge_usd": round(predicted_edge_usd, 6),
                "buying_power_usd": round(buying_power_usd, 6),
                "hours_to_cash_recovery": round(hours_to_cash_recovery, 4),
                "is_paper_simulation": is_paper_simulation,
                "fill_assumption_note": fill_assumption_note,
                "exchange_trade_ids": list(exchange_trade_ids),
            }
        )

    def record_incomplete_partial_fill(
        self,
        *,
        policy_id: str,
        strategy_family: str,
        realized_loss_usd: float,  # positive number for a dollar loss (negative if accidental profit)
        upfront_fee_usd: float,
        buying_power_usd: float,
        hours_exposed: float,
        is_paper_simulation: bool,
        reason: str,
    ) -> None:
        """Explicitly count every incomplete/partial-fill loss (NEVER hidden!)."""
        total_loss = float(realized_loss_usd) + float(upfront_fee_usd)
        self.incomplete_trades_count += 1
        self.incomplete_partial_fill_loss_usd += total_loss
        self.upfront_fees_paid_usd += float(upfront_fee_usd)
        self.capital_recovery_hours.append(max(0.0, float(hours_exposed)))
        if is_paper_simulation:
            self.paper_simulated_fills_count += 1
            self.paper_incomplete_partial_fill_loss_usd += total_loss
        else:
            self.real_exchange_fills_count += 1
            self.live_incomplete_partial_fill_loss_usd += total_loss
            ep = self._eprocess(strategy_family)
            ep.observe(action=strategy_family, outcome_idx=1)
            if "edge_holds" not in ep.surviving_models():
                self._halted_strategies[strategy_family] = (
                    f"ville_eprocess_halted_incomplete: E={ep.e_value('edge_holds'):.2f} >= {1.0/self.eprocess_alpha:.1f}"
                )

        self.trade_journal.append(
            {
                "kind": "incomplete_partial_fill",
                "policy_id": policy_id,
                "strategy_family": strategy_family,
                "realized_loss_usd": round(realized_loss_usd, 6),
                "upfront_fee_usd": round(upfront_fee_usd, 6),
                "total_loss_usd": round(total_loss, 6),
                "hours_exposed": round(hours_exposed, 4),
                "is_paper_simulation": is_paper_simulation,
                "reason": reason,
            }
        )

    @property
    def rebates_credited_usd(self) -> float | None:
        ranges = self.rebate_credit_ranges
        if len(ranges) == 1 and ranges[0][0] == ranges[0][1]:
            return float(ranges[0][0])
        return None

    @property
    def historical_baseline_rebates_usd(self) -> float | None:
        return float(self.opening_rebate_amount) if self.opening_rebate_amount is not None else None

    def project_rebates(self, ledger: ExecutionLedger, *, complete: bool, opening_window_ns: tuple[int, int] | None,
                        closing_window_ns: tuple[int, int] | None = None) -> None:
        if complete:
            with ledger.transaction():
                baseline, self.rebate_credit_ranges, self.rebate_activity_count = ledger.cash_change_since(
                    VenueKind.PMUS, "taker_fee_rebate", opening_window_ns, closing_window_ns,
                    opening_amount=self.opening_rebate_amount)
            if baseline is not None:
                self.opening_rebate_amount = baseline
        else:
            self.rebate_credit_ranges = ()
            self.rebate_activity_count = None

    def record_open_locked_position(
        self,
        *,
        position_id: str,
        policy_id: str,
        strategy_family: str,
        guaranteed_floor_pnl_usd: float,
        upfront_fee_usd: float,
        buying_power_locked_usd: float,
        opened_at_ms: int,
        is_paper_simulation: bool,
        note: str = "",
    ) -> None:
        """Record an open filled position whose collateral stays locked until settlement or exit.

        NEVER books terminal settlement profit as realized cash at entry — keeping 1-to-1 cash
        reconciliation (`reconcile_cash`) exact to `$0.00` drift while open!
        """
        self.open_locked_positions_count += 1
        self.open_locked_floor_pnl_usd += float(guaranteed_floor_pnl_usd)
        self.open_locked_bp_usd += float(buying_power_locked_usd)
        self.upfront_fees_paid_usd += float(upfront_fee_usd)
        if is_paper_simulation:
            self.paper_simulated_fills_count += 1
        else:
            self.real_exchange_fills_count += 1
        self._open_positions[position_id] = {
            "policy_id": policy_id,
            "strategy_family": strategy_family,
            "guaranteed_floor_pnl_usd": float(guaranteed_floor_pnl_usd),
            "upfront_fee_usd": float(upfront_fee_usd),
            "buying_power_locked_usd": float(buying_power_locked_usd),
            "opened_at_ms": int(opened_at_ms),
            "is_paper_simulation": bool(is_paper_simulation),
        }
        self.trade_journal.append(
            {
                "kind": "open_locked_position",
                "position_id": position_id,
                "policy_id": policy_id,
                "strategy_family": strategy_family,
                "guaranteed_floor_pnl_usd": round(guaranteed_floor_pnl_usd, 6),
                "upfront_fee_usd": round(upfront_fee_usd, 6),
                "buying_power_locked_usd": round(buying_power_locked_usd, 6),
                "is_paper_simulation": is_paper_simulation,
                "note": note,
            }
        )

    def settle_open_position(
        self,
        *,
        position_id: str,
        realized_net_pnl_usd: float,
        settled_at_ms: int,
        exchange_trade_ids: Sequence[str] = (),
    ) -> None:
        """Move an open locked position into realized cash & record true capital recovery hours."""
        pos = self._open_positions.pop(position_id, None)
        if pos is None:
            raise KeyError(f"Unknown open position_id {position_id!r}")
        self.open_locked_positions_count = max(0, self.open_locked_positions_count - 1)
        self.open_locked_floor_pnl_usd -= float(pos["guaranteed_floor_pnl_usd"])
        self.open_locked_bp_usd = max(0.0, self.open_locked_bp_usd - float(pos["buying_power_locked_usd"]))
        hrs = max(0.0, (int(settled_at_ms) - int(pos["opened_at_ms"])) / 3_600_000.0)
        self.completed_trades_count += 1
        self.completed_position_realized_pnl_usd += float(realized_net_pnl_usd)
        if pos["is_paper_simulation"]:
            self.paper_completed_realized_pnl_usd += float(realized_net_pnl_usd)
        else:
            self.live_completed_realized_pnl_usd += float(realized_net_pnl_usd)
        self.capital_recovery_hours.append(hrs)
        if not pos["is_paper_simulation"] and float(pos["buying_power_locked_usd"]) > 0.0:
            ep = self._eprocess(pos["strategy_family"])
            outcome_idx = 0 if realized_net_pnl_usd >= min(0.0, float(pos["guaranteed_floor_pnl_usd"])) and realized_net_pnl_usd > 0.0 else 1
            ep.observe(action=pos["strategy_family"], outcome_idx=outcome_idx)
            if "edge_holds" not in ep.surviving_models():
                self._halted_strategies[pos["strategy_family"]] = (
                    f"ville_eprocess_halted: E={ep.e_value('edge_holds'):.2f} >= {1.0/self.eprocess_alpha:.1f}"
                )
        self.trade_journal.append(
            {
                "kind": "settled_position",
                "position_id": position_id,
                "policy_id": pos["policy_id"],
                "strategy_family": pos["strategy_family"],
                "realized_net_pnl_usd": round(realized_net_pnl_usd, 6),
                "hours_to_cash_recovery": round(hrs, 4),
                "exchange_trade_ids": list(exchange_trade_ids),
            }
        )

    def reconcile_cash(
        self,
        *,
        observed_exchange_cash_usd: float | None,
        locked_open_buying_power_usd: float = 0.0,
    ) -> ExchangeReconciliationSnapshot:
        """Check 1-to-1 cash conservation strictly against LIVE exchange fills & rebates (never polluted by paper sims!)."""
        rebate = self.rebates_credited_usd
        base = (Fraction(str(self.starting_cash_usd)) + Fraction(str(self.live_completed_realized_pnl_usd))
                - Fraction(str(self.live_incomplete_partial_fill_loss_usd)) - Fraction(str(locked_open_buying_power_usd)))
        expected_cash = float(base + self.rebate_credit_ranges[0][0]) if rebate is not None else None
        drift_ranges = ()
        if observed_exchange_cash_usd is not None:
            difference = Fraction(str(observed_exchange_cash_usd)) - base
            drift_ranges = tuple((float(difference - high), float(difference - low))
                                for low, high in reversed(self.rebate_credit_ranges))
        drift = drift_ranges[0][0] if drift_ranges and rebate is not None else None
        return ExchangeReconciliationSnapshot(
            reconciled_at_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            starting_cash_usd=round(self.starting_cash_usd, 6),
            expected_cash_usd=round(expected_cash, 6) if expected_cash is not None else None,
            observed_exchange_cash_usd=round(observed_exchange_cash_usd, 6) if observed_exchange_cash_usd is not None else None,
            unattributed_cash_drift_usd=round(drift, 6) if drift is not None else None,
            unattributed_cash_drift_ranges_usd=drift_ranges,
            locked_open_buying_power_usd=round(float(locked_open_buying_power_usd), 6),
            rebate_activities_count=self.rebate_activity_count,
            rebates_credited_usd=rebate,
        )

    def summary_dict(self) -> dict[str, Any]:
        total_distinct = sum(self.distinct_dollars_by_bucket.values())
        hrs = sorted(self.capital_recovery_hours)
        mean_hrs = (sum(hrs) / len(hrs)) if hrs else None
        p90_hrs = hrs[min(len(hrs) - 1, int(0.9 * len(hrs)))] if hrs else None
        net_strategy_pnl = self.completed_position_realized_pnl_usd - self.incomplete_partial_fill_loss_usd
        return {
            "distinct_executable_dollars_total": round(total_distinct, 4),
            "distinct_executable_dollars_by_size": {k: round(v, 4) for k, v in self.distinct_dollars_by_bucket.items()},
            "completed_trades_count": self.completed_trades_count,
            "completed_position_realized_pnl_usd": round(self.completed_position_realized_pnl_usd, 4),
            "open_locked_positions_count": self.open_locked_positions_count,
            "open_locked_floor_pnl_usd": round(self.open_locked_floor_pnl_usd, 4),
            "open_locked_bp_usd": round(self.open_locked_bp_usd, 4),
            "incomplete_trades_count": self.incomplete_trades_count,
            "incomplete_partial_fill_loss_usd": round(self.incomplete_partial_fill_loss_usd, 4),
            "net_strategy_pnl_usd": round(net_strategy_pnl, 4),
            "live_net_strategy_pnl_usd": round(
                self.live_completed_realized_pnl_usd - self.live_incomplete_partial_fill_loss_usd, 4
            ),
            "paper_net_strategy_pnl_usd": round(
                self.paper_completed_realized_pnl_usd - self.paper_incomplete_partial_fill_loss_usd, 4
            ),
            "upfront_fees_paid_usd": round(self.upfront_fees_paid_usd, 4),
            "rebates_credited_usd": self.rebates_credited_usd,
            "rebate_tx_count": self.rebate_activity_count,
            "historical_baseline_rebates_usd": self.historical_baseline_rebates_usd,
            "rebate_credit_ranges_usd": [[float(a), float(b)] for a, b in self.rebate_credit_ranges],
            "mean_hours_to_cash_recovery": round(mean_hrs, 3) if mean_hrs is not None else None,
            "p90_hours_to_cash_recovery": round(p90_hrs, 3) if p90_hrs is not None else None,
            "paper_simulated_fills_count": self.paper_simulated_fills_count,
            "real_exchange_fills_count": self.real_exchange_fills_count,
            "eprocess_values": {k: round(ep.e_value("edge_holds"), 4) for k, ep in self._eprocess_by_strategy.items()},
            "halted_strategies": dict(self._halted_strategies),
        }


# --------------------------------------------------------------------------- #
# 4. Stage 3 Unified Execution Engine (`UniversalExecutionEngine`)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class PolicyExecutionReceipt:
    """Reconstructed single-policy execution receipt linking orders, fills, and carried lots."""

    policy_id: str
    strategy_family: str
    accepted: bool | None
    dry_run: bool
    status: str
    order_ids: tuple[str, ...]
    submitted_payloads: tuple[dict[str, Any], ...]
    expected_settlement_floor_usd: float
    realized_or_simulated_pnl_usd: float | None
    upfront_fees_usd: float | None
    buying_power_used_usd: float | None
    carried_residual_note: str = ""
    block_reason: str | None = None
    resting_order_notional_usd: float = 0.0
    pending_instruction_id: int | None = None
    disputed_fee_amounts_usd: tuple[float, ...] = ()


class UniversalExecutionEngine:
    """Stage 3 Unified Execution Engine consuming Pillar 7 Single-Policy `FundedPolicy` decisions.

    Strictly `ExecutionMode.PAPER_ONLY` by default! Zero live HTTP writes unless BOTH
    `execution_mode is ExecutionMode.LIVE_ARMED` AND `arm_token == LIVE_ARM_TOKEN`
    AND `dry_run=False`.
    """

    def __init__(
        self,
        *,
        creds: CredentialBundle | None = None,
        execution_mode: ExecutionMode = ExecutionMode.PAPER_ONLY,
        arm_token: str = "",
        starting_pmus_cash_usd: float | None = None,
        starting_kalshi_cash_usd: float | None = None,
        reserve_floor_fraction: Fraction = Fraction(25, 100),
        max_single_trade_fraction: Fraction = Fraction(35, 100),
        http_client: httpx.Client | None = None,
        timeout: float = 10.0,
        ledger_path: str | Path | None = None,
        quote_exploration: QuoteExploration | None = None,
    ) -> None:
        self.creds = creds
        self.execution_mode = execution_mode
        self._armed = (execution_mode is ExecutionMode.LIVE_ARMED and arm_token == LIVE_ARM_TOKEN)
        self.quote_exploration = quote_exploration
        self._ledger_path = ledger_path if ledger_path is not None else DEFAULT_EXECUTION_LEDGER_PATH
        self._execution_ledger: ExecutionLedger | None = None
        self._owns_client = http_client is None
        self.http = http_client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json", "Content-Type": "application/json"},
        )
        # When starting cash is omitted (`None`), auto-anchor on the first live read-only sync so
        # historical pre-session rebates never trigger bogus negative cash drift!
        self._auto_anchor_baseline = (starting_pmus_cash_usd is None and starting_kalshi_cash_usd is None)
        self._baseline_anchored = not self._auto_anchor_baseline
        self._rebate_opening_window_ns: tuple[int, int] | None = None
        self._initial_hydration_done = False
        self.session_started_at_ms = int(time.time() * 1000)

        init_pmus = float(starting_pmus_cash_usd) if starting_pmus_cash_usd is not None else 155.4499
        init_kalshi = float(starting_kalshi_cash_usd) if starting_kalshi_cash_usd is not None else 22.6900

        self.risk = LiveRiskController(
            starting_equity_by_venue={
                VenueKind.PMUS: Fraction(init_pmus).limit_denominator(10_000),
                VenueKind.KALSHI: Fraction(init_kalshi).limit_denominator(10_000),
            },
            reserve_floor_fraction=reserve_floor_fraction,
            max_single_trade_fraction=max_single_trade_fraction,
            min_order_notional_usd=Fraction(1, 100),  # Supports PMUS /v2/orders fractional 0.01 sizing!
        )
        self.compliance = Rule53nComplianceGuard()
        self.scoreboard = MonetaryScoreboard(
            starting_cash_usd=init_pmus + init_kalshi,
        )
        if creds is not None and creds.pmus is not None:
            self.scoreboard.rebate_credit_ranges = ()
            self.scoreboard.rebate_activity_count = None
            self.scoreboard.opening_rebate_amount = None if self._auto_anchor_baseline else Fraction(0)
        self.owned_inventory: list[InventoryLot] = []
        self.receipts: list[PolicyExecutionReceipt] = []
        self.free_bp_by_venue: dict[VenueKind, float] = {
            VenueKind.PMUS: init_pmus,
            VenueKind.KALSHI: init_kalshi,
        }
        # Exact resting-order notional tracker per `(venue, instrument_id)`:
        # PMUS enforces per-instrument shared resting BP (`$0` deducted from aggregate free BP until fill,
        # capped per instrument at `free_bp[PMUS]`); Kalshi deducts resting BP from `free_bp[KALSHI]`.
        self.resting_bp_by_venue_instrument: dict[tuple[VenueKind, str], float] = {}
        self.resting_passive_orders: dict[str, RestingPassiveOrder] = {}
        # Pillar 9 Theorem 9.3 (`online_dealership_dual_mirror_descent_regret`) live online dual tracker:
        # Normalized in dimensionless bankroll fraction (`bp_usd / starting_cash_usd`) over horizon `T = 100`
        # (`target_rate = 1 / T = 0.01` per fill, `step_size = R / (G * sqrt(T)) = 0.10`) so shadow price `λ_t`
        # is 100% scale-invariant across any bankroll size and activates Theorem 9.1(b)'s penny-collateral tax
        # smoothly as locked collateral rises!
        self.online_dealership_dual = OnlineDealershipDualTracker(
            target_rates={"capital": 0.01},
            step_size=optimal_mirror_descent_step_size(dual_radius_r=1.0, subgrad_norm_g=1.0, horizon_t=100),
            initial_dual={"capital": 0.0},
        )
        self.last_reconciliation: ExchangeReconciliationSnapshot | None = None
        self.cycle_index: int = 0
        self.last_cycle_telemetry: dict[str, Any] = {}
        # Persistent Pillar 5 AnytimeFillTiltLearner registry (updated STRICTLY by realized fills, NEVER polling drift!)
        self.fill_tilt_learners: dict[str, AnytimeFillTiltLearner] = {}
        self._last_observed_mid_by_market: dict[str, float] = {}
        # Persistent registry mapping PMUS combo symbols (`crossd-...`) -> signed constituent legs so
        # exchange reconciliation & checkpoint restarts NEVER lose combo_legs (and unknown combos fail closed!).
        self.known_combo_legs_by_symbol: dict[str, tuple[tuple[str, str], ...]] = {}

    def register_known_combo_legs(self, rfqs: Sequence[Any]) -> None:
        """Record signed `(market_id, side)` legs for observed combo symbols so reconciliation preserves them."""
        for r in rfqs:
            sym = str(getattr(r, "combo_symbol", "") or "")
            legs = getattr(r, "legs", ())
            signed = tuple(
                (str(getattr(l, "market_id", "")), str(getattr(l, "side", "SIDE_BUY") or "SIDE_BUY"))
                for l in legs
                if getattr(l, "market_id", "")
            )
            if sym and signed:
                self.known_combo_legs_by_symbol[sym] = signed

    @property
    def is_live_armed(self) -> bool:
        return self._armed

    @property
    def execution_ledger(self) -> ExecutionLedger:
        if self._execution_ledger is None:
            self._execution_ledger = ExecutionLedger(self._ledger_path)
        return self._execution_ledger

    def close(self) -> None:
        if self._execution_ledger is not None:
            self._execution_ledger.close()
            self._execution_ledger = None
        if self._owns_client:
            self.http.close()

    # ------------------------------------------------------------------ #
    # Read-Only Exchange Balance & Activity Reconciliation
    # ------------------------------------------------------------------ #

    def _apply_captured_order_responses(self, venue: VenueKind, instruction_id: int | None = None) -> str | None:
        ledger = self.execution_ledger
        reason = None
        with ledger.transaction():
            for instruction, obs, status, body, qty, instrument, wire in list(ledger.unapplied_order_responses(venue, instruction_id)):
                if venue is VenueKind.PMUS:
                    sub = decode_pmus_create_order_response(status, body, requested_qty=qty, instrument_id=instrument)
                else:
                    sub = decode_kalshi_create_order_response(
                        status, body, requested_qty=qty, instrument_id=instrument,
                        immediate_or_cancel=wire["time_in_force"] == "immediate_or_cancel",
                        client_order_id=wire["client_order_id"],
                    )
                ledger.record_submission_result(instruction, sub, obs)
                reason = sub.reason
        return reason

    def _read_account_evidence(self, venue: VenueKind, path: str, channel: str,
                               params: Mapping[str, str] | None = None) -> Mapping | None:
        base, signer = {VenueKind.PMUS: (PMUS_API, self.creds.pmus),
                        VenueKind.KALSHI: (KALSHI_BASE, self.creds.kalshi)}[venue]
        headers = {**signer.sign_headers("GET", path), "User-Agent": USER_AGENT}
        request = {"path": path, "params": params}
        try:
            resp = self.http.get(f"{base}{path}", headers=headers, params=params)
        except httpx.TransportError as exc:
            self.execution_ledger.record_observation(venue, channel, {"error": type(exc).__name__}, request=request)
            return None
        try:
            body = resp.json()
        except ValueError:
            body = resp.text
        if resp.status_code == 200 and isinstance(body, Mapping):
            return body
        self.execution_ledger.record_observation(venue, channel, body, http_status=resp.status_code, request=request)
        return None

    def recover_pmus_orders(self, *, full_account: bool = False, order_id: str | None = None) -> bool:
        """Recover execution evidence. A full-account read succeeds only at explicit, decodable EOF."""
        ledger = self.execution_ledger
        venue = VenueKind.PMUS
        self._apply_captured_order_responses(venue)
        if self.creds is None or self.creds.pmus is None:
            return False

        for oid in ledger.unsettled_order_ids(venue, order_id=order_id):
            path = f"/v2/order/{quote(oid, safe='')}"
            body = self._read_account_evidence(VenueKind.PMUS, path, "get_order")
            if body is None:
                continue
            obs = ledger.record_observation(venue, "get_order", body, request={"path": path}, http_status=200)
            try:
                order = decode_pmus_get_order_response(200, body)
            except SchemaMismatch:
                continue  # the activity feed can independently establish what traded
            if order is not None and order.observation.order_id == oid:
                ledger.record_order_observation(order.observation, obs_id=obs)

        wanted = set(ledger.unsettled_order_ids(venue, order_id=order_id))
        if not wanted and not full_account:
            return True
        return self._recover_pmus_activities(order_ids=None if full_account else wanted)

    def _recover_pmus_activities(self, *, order_ids: set[str] | None = None, activity_type: str | None = None) -> bool:
        ledger = self.execution_ledger
        venue = VenueKind.PMUS
        cursor = None
        seen_cursors = set()
        understood = True
        while True:
            params = {"limit": "100"}
            if activity_type:
                params["types"] = activity_type
            if cursor:
                params["cursor"] = cursor
            page = self._read_account_evidence(VenueKind.PMUS, "/v1/portfolio/activities", "activities", params)
            if page is None:
                return False
            obs = ledger.record_observation(venue, "activities", page, http_status=200, request=params)
            activities = page.get("activities")
            if not isinstance(activities, list):
                return False
            for activity in activities:
                try:
                    fact = decode_pmus_activity(activity)
                except SchemaMismatch:
                    understood = False
                    continue
                if activity_type and activity.get("type") != activity_type:
                    understood = False
                    continue
                if order_ids is not None and not (isinstance(fact, PmusTradeActivity) and fact.fill.order_id in order_ids):
                    continue
                with ledger.transaction():
                    if isinstance(fact, PmusTradeActivity):
                        ledger.record_order_observation(fact.order.observation, obs_id=obs)
                        ledger.ingest_fill(fact.fill, obs_id=obs)
                    elif isinstance(fact, Settlement):
                        ledger.ingest_settlement(fact, obs_id=obs)
                    elif isinstance(fact, CashEvent):
                        ledger.ingest_cash_event(fact, obs_id=obs)
                    else:
                        understood = False
            cursor = page.get("nextCursor")
            if page.get("eof") is True:
                return understood
            if not isinstance(cursor, str) or not cursor or cursor in seen_cursors:
                return False
            seen_cursors.add(cursor)

    def _read_pmus_funding(self) -> tuple[PmusBalance, dict[str, Fraction], list[PmusOrder], list[int]]:
        """Read spendable cash, signed inventory and every visible resting order outside the write lock."""
        venue = VenueKind.PMUS
        evidence = []

        def get(path: str, params: Mapping[str, str] | None = None) -> Mapping:
            headers = {**self.creds.pmus.sign_headers("GET", path), "User-Agent": USER_AGENT}
            response = self.http.get(f"{PMUS_API}{path}", headers=headers, params=params)
            response.raise_for_status()
            body = response.json()
            evidence.append(self.execution_ledger.record_observation(
                venue, "funding", body, http_status=response.status_code, request={"path": path, "params": params},
            ))
            if not isinstance(body, Mapping):
                raise SchemaMismatch(f"{path}: expected object")
            return body

        positions: dict[str, Fraction] = {}
        cursor = None
        cursors = set()
        while True:
            page = get("/v1/portfolio/positions", {"cursor": cursor} if cursor else None)
            added = decode_pmus_positions(page)
            if positions.keys() & added.keys():
                raise SchemaMismatch("position appears on multiple pages")
            positions.update(added)
            if page.get("eof") is True:
                break
            cursor = page.get("nextCursor")
            if not isinstance(cursor, str) or not cursor or cursor in cursors:
                raise SchemaMismatch("position snapshot incomplete")
            cursors.add(cursor)
        raw_orders = get("/v2/orders/open").get("orders")
        if not isinstance(raw_orders, list):
            raise SchemaMismatch("open orders: expected orders array")
        open_orders = [decode_pmus_order(o, channel="open_orders") for o in raw_orders]
        balance = decode_pmus_balance(get("/v1/account/balances"))
        return balance, positions, open_orders, evidence

    def reconcile_live_accounts_read_only(self) -> ExchangeReconciliationSnapshot:
        """Strictly read-only sync of live PMUS/Kalshi balances, open positions & rebate activities.

        - Preserves existing session `acquired_at_ms` timestamps on mid-session re-hydration (NEVER
          clobbering session fills with `acquired_at_ms=1`!).
        - Auto-anchors `starting_cash_usd` on initial startup sync when constructed without explicit
          pre-rebate starting balances, preventing historical rebates from creating false cash drift!
        """
        if self._execution_ledger is not None or Path(self._ledger_path).is_file():
            self.recover_pmus_orders()
            if self.creds and self.creds.kalshi:
                ledger = self.execution_ledger
                self._apply_captured_order_responses(VenueKind.KALSHI)
                pending = set(ledger.unsettled_order_ids(VenueKind.KALSHI))
                for iid, oid in ledger.conn.execute(
                    """SELECT instruction_id,order_id FROM orders WHERE venue=? AND book='exchange' AND dispatch_started=1
                       AND (submission_outcome IS NULL OR submission_outcome NOT IN ('rejected','not_sent'))""",
                    (VenueKind.KALSHI.value,),
                ).fetchall():
                    if oid is None or oid in pending:
                        self._recover_kalshi_instruction(iid)
                for oid in ledger.unsettled_order_ids(VenueKind.KALSHI):
                    row = ledger.conn.execute("""SELECT request_json FROM instructions
                        WHERE venue=? AND target_order_id=? AND dispatch_started=1 LIMIT 1""",
                        (VenueKind.KALSHI.value, oid)).fetchone()
                    if row:
                        wire = json.loads(row[0])
                        try:
                            self._recover_kalshi_order(oid, wire["market_ticker"], wire)
                        except (httpx.HTTPError, SchemaMismatch):
                            continue  # The next account read resumes this order.
            if self._armed:
                self._retire_terminal_resting_orders()
        pmus_cash = self.free_bp_by_venue.get(VenueKind.PMUS, 0.0)
        kalshi_cash = self.free_bp_by_venue.get(VenueKind.KALSHI, 0.0)
        locked_bp = 0.0
        now_ms = int(time.time() * 1000)
        existing_acq_ms: dict[tuple[VenueKind, str], int] = {
            (l.venue, l.instrument_id): l.acquired_at_ms
            for l in self.owned_inventory
            if l.acquired_at_ms > 0
        }
        is_first_sync = not self._initial_hydration_done
        rebate_history_complete = False
        pmus_balance_window = None
        kalshi_balance_read = False

        has_paper_pmus_state = (not self._armed) and (
            any(l.venue is VenueKind.PMUS and not l.lot_id.startswith("live_") for l in self.owned_inventory)
            or any(q.is_information_barrier_active for q in self.compliance.quotes.values())
            or self.scoreboard.open_locked_bp_usd > 1e-6
        )
        has_paper_kalshi_state = (not self._armed) and (
            any(l.venue is VenueKind.KALSHI and not l.lot_id.startswith("live_") for l in self.owned_inventory)
            or self.scoreboard.open_locked_bp_usd > 1e-6
        )

        if self.creds is not None and self.creds.pmus is not None:
            p_bal = "/v1/account/balances"
            requested_ns = time.time_ns()
            balance_body = self._read_account_evidence(VenueKind.PMUS, p_bal, "account_balance")
            received_ns = time.time_ns()
            if balance_body is not None:
                self.execution_ledger.record_observation(VenueKind.PMUS, "account_balance", balance_body,
                    http_status=200, request={"path": p_bal, "requested_ns": requested_ns, "received_ns": received_ns})
                balances = balance_body.get("balances")
                bals = [b for b in balances if isinstance(b, Mapping) and b.get("currency", "USD") == "USD"] if isinstance(balances, list) else []
                if len(bals) == 1:
                    bp = _frac(bals[0].get("buyingPower"))
                    margin = _frac(bals[0].get("marginRequirement"))
                    if bp is not None and margin is not None:
                        pmus_balance_window = (requested_ns, received_ns)
                        pmus_cash = float(bp)
                        # In PAPER_ONLY mode with active simulated commitments, preserve exact paper bankroll
                        # trajectory (`free_bp_by_venue`) so Cycle 2 ONLY spends free or genuinely released cash!
                        if self._armed or is_first_sync or not has_paper_pmus_state:
                            self.free_bp_by_venue[VenueKind.PMUS] = pmus_cash
                        self.risk.update_venue_equity(VenueKind.PMUS, bp + margin)
                        locked_bp += float(margin)

            p_pos = "/v1/portfolio/positions"
            position_body = self._read_account_evidence(VenueKind.PMUS, p_pos, "account_positions")
            if position_body is not None:
                raw_pos = position_body.get("positions") or {}
                if isinstance(raw_pos, Mapping):
                    # Preserve known `combo_legs` across exchange refreshes from memory, active quotes & checkpoint;
                    # any genuinely unknown live short combo stays `combo_legs=()` and FAILS CLOSED!
                    known_combo_lookup: dict[str, tuple[tuple[str, str], ...]] = dict(self.known_combo_legs_by_symbol)
                    for prev_l in self.owned_inventory:
                        if prev_l.is_combo and prev_l.combo_legs and prev_l.instrument_id not in known_combo_lookup:
                            known_combo_lookup[prev_l.instrument_id] = prev_l.combo_legs
                    for q_st in self.compliance.quotes.values():
                        if q_st.combo_signed_legs and q_st.combo_symbol not in known_combo_lookup:
                            known_combo_lookup[q_st.combo_symbol] = q_st.combo_signed_legs

                    hydrated_pmus: list[InventoryLot] = []
                    for slug, entry in raw_pos.items():
                        if not isinstance(entry, Mapping) or entry.get("expired"):
                            continue
                        nq = _frac(entry.get("netPosition") or entry.get("quantity"))
                        if nq is None or nq == 0:
                            continue
                        # Explicit precedence: avgPx -> avgPrice -> (total cost.value / |netPosition|)!
                        avg_px = _frac(entry.get("avgPx")) or _frac(entry.get("avgPrice"))
                        if avg_px is None and isinstance(entry.get("cost"), Mapping):
                            tot_cost = _frac(entry["cost"].get("value"))
                            if tot_cost is not None:
                                avg_px = abs(tot_cost) / abs(nq)
                        if avg_px is None or not (Fraction(0) < avg_px < Fraction(1)):
                            avg_px = Fraction(1, 2)
                        else:
                            avg_px = max(Fraction(1, 10_000), min(Fraction(9_999, 10_000), avg_px))
                        prev_acq = existing_acq_ms.get((VenueKind.PMUS, str(slug)))
                        acq_ms = prev_acq if prev_acq is not None else (1 if is_first_sync else now_ms)
                        is_c = str(slug).startswith("crossd-")
                        c_legs: tuple[tuple[str, str], ...] = ()
                        if is_c:
                            c_legs = known_combo_lookup.get(str(slug), ())
                            if not c_legs and isinstance(entry.get("comboLegs"), Sequence):
                                parsed_cl = tuple(
                                    (str(cl.get("symbol") or ""), str(cl.get("side") or "SIDE_BUY"))
                                    for cl in entry["comboLegs"]
                                    if isinstance(cl, Mapping) and cl.get("symbol")
                                )
                                if parsed_cl:
                                    c_legs = parsed_cl
                                    self.known_combo_legs_by_symbol[str(slug)] = parsed_cl
                        hydrated_pmus.append(
                            InventoryLot(
                                venue=VenueKind.PMUS,
                                instrument_id=str(slug),
                                net_qty=nq,
                                avg_entry_price=avg_px,
                                is_combo=is_c,
                                combo_legs=c_legs,
                                lot_id=f"live_pmus:{slug}",
                                acquired_at_ms=acq_ms,
                            )
                        )
                    # In PAPER_ONLY mode, preserve paper-simulated lots across cycles instead of wiping them with flat exchange `[]`!
                    if self._armed:
                        self.owned_inventory = [l for l in self.owned_inventory if l.venue is not VenueKind.PMUS] + hydrated_pmus
                        if pmus_balance_window is not None:
                            try:
                                reported = decode_pmus_positions(position_body)
                            except SchemaMismatch:
                                pass
                            else:
                                self._retire_reconciled_rfq_orders(reported)
                    else:
                        paper_pmus = [l for l in self.owned_inventory if l.venue is VenueKind.PMUS and not l.lot_id.startswith("live_")]
                        self.owned_inventory = [l for l in self.owned_inventory if l.venue is not VenueKind.PMUS] + paper_pmus + hydrated_pmus

            rebate_history_complete = self._recover_pmus_activities(activity_type="ACTIVITY_TYPE_TAKER_FEE_REBATE")

        if self.creds is not None and self.creds.kalshi is not None:
            p_kbal = "/trade-api/v2/portfolio/balance"
            data = self._read_account_evidence(VenueKind.KALSHI, p_kbal, "account_balance")
            if data is not None:
                self.execution_ledger.record_observation(VenueKind.KALSHI, "account_balance", data,
                                                       http_status=200, request={"path": p_kbal})
                balance_usd = _frac(data.get("balance_dollars"))
                if balance_usd is None and data.get("balance") is not None:
                    balance_usd = Fraction(data["balance"], 100)
                if balance_usd is not None:
                    kalshi_balance_read = True
                    kalshi_cash = float(balance_usd)
                    if self._armed or is_first_sync or not has_paper_kalshi_state:
                        self.free_bp_by_venue[VenueKind.KALSHI] = kalshi_cash
                    self.risk.update_venue_equity(VenueKind.KALSHI, balance_usd)

            p_kpos = "/trade-api/v2/portfolio/positions"
            position_body = self._read_account_evidence(VenueKind.KALSHI, p_kpos, "account_positions")
            if position_body is not None:
                hydrated_ka: list[InventoryLot] = []
                for entry in position_body.get("market_positions") or []:
                    if not isinstance(entry, Mapping):
                        continue
                    nq = _frac(entry.get("position"))
                    ticker = str(entry.get("ticker") or "")
                    if not ticker or nq is None or nq == 0:
                        continue
                    exp_cents = _frac(entry.get("market_exposure")) or Fraction(0)
                    avg_px = (abs(exp_cents) / (Fraction(100) * abs(nq))) if nq != 0 else Fraction(1, 2)
                    avg_px = max(Fraction(1, 100), min(Fraction(99, 100), avg_px))
                    prev_acq = existing_acq_ms.get((VenueKind.KALSHI, ticker))
                    acq_ms = prev_acq if prev_acq is not None else (1 if is_first_sync else now_ms)
                    hydrated_ka.append(
                        InventoryLot(
                            venue=VenueKind.KALSHI,
                            instrument_id=ticker,
                            net_qty=nq,
                            avg_entry_price=avg_px,
                            is_combo=False,
                            lot_id=f"live_kalshi:{ticker}",
                            acquired_at_ms=acq_ms,
                        )
                    )
                if self._armed:
                    self.owned_inventory = [l for l in self.owned_inventory if l.venue is not VenueKind.KALSHI] + hydrated_ka
                else:
                    paper_ka = [l for l in self.owned_inventory if l.venue is VenueKind.KALSHI and not l.lot_id.startswith("live_")]
                    self.owned_inventory = [l for l in self.owned_inventory if l.venue is not VenueKind.KALSHI] + paper_ka + hydrated_ka

        has_pmus = self.creds is not None and self.creds.pmus is not None
        has_kalshi = self.creds is not None and self.creds.kalshi is not None
        balances_read = (not has_pmus or pmus_balance_window is not None) and (not has_kalshi or kalshi_balance_read)
        observed_cash = (pmus_cash if has_pmus else 0.0) + (kalshi_cash if has_kalshi else 0.0)
        if not self._baseline_anchored and balances_read and (has_pmus or has_kalshi):
            self._rebate_opening_window_ns = pmus_balance_window
            self.scoreboard.starting_cash_usd = observed_cash + locked_bp
            self.risk.starting_equity_by_venue = {
                VenueKind.PMUS: Fraction(pmus_cash).limit_denominator(10_000),
                VenueKind.KALSHI: Fraction(kalshi_cash).limit_denominator(10_000),
            }
            self._baseline_anchored = True
        if has_pmus:
            has_opening = not self._auto_anchor_baseline or self._rebate_opening_window_ns is not None
            self.scoreboard.project_rebates(self.execution_ledger, complete=rebate_history_complete and has_opening and pmus_balance_window is not None,
                                           opening_window_ns=self._rebate_opening_window_ns, closing_window_ns=pmus_balance_window)

        self._initial_hydration_done = True
        rec = self.scoreboard.reconcile_cash(
            observed_exchange_cash_usd=observed_cash if balances_read and (has_pmus or has_kalshi) else None,
            locked_open_buying_power_usd=locked_bp,
        )
        self.last_reconciliation = rec
        return rec

    # ------------------------------------------------------------------ #
    # Hard Single-Policy Validation Gate
    # ------------------------------------------------------------------ #

    def _quote_probe_loss(self, policy: FundedPolicy) -> Fraction:
        """Exact standalone loss bound of the selected quote, across acceptances and settlement."""
        leg, = policy.order_legs
        price, quantity = leg.limit_price, leg.quantity
        if leg.side == "rfq_two_sided_quote":
            bid, ask = leg.maker_bid_price, leg.maker_ask_price
            if bid is None or ask is None or leg.venue is not VenueKind.PMUS:
                raise ValueError("a native quote probe needs both maker prices")
            return max(
                quantity * bid + PMUS_EMPIRICAL_FEES.fee_reserve(quantity, bid, "buy_yes", True, True),
                quantity * (1 - ask) + PMUS_EMPIRICAL_FEES.fee_reserve(quantity, ask, "sell_yes", True, True),
            )
        if leg.side not in ("buy_yes", "sell_yes"):
            raise ValueError("unsupported quote direction")
        reserve = (PMUS_EMPIRICAL_FEES.fee_reserve(quantity, price, leg.side, True, leg.is_combo) if leg.venue is VenueKind.PMUS
                   else KALSHI_EMPIRICAL_FEES.fee_reserve(quantity, price, leg.side, post_only=True))
        return quantity * (price if leg.side == "buy_yes" else 1 - price) + reserve

    def _quote_probe_assignment(
        self, policy: FundedPolicy, authorization_id: str | None, *, paper: bool, now_ms: int | None,
    ) -> PolicyExecutionReceipt | None:
        """Persist the randomized choice before a maker instruction may leave the desk."""
        probe = policy.quote_exploration
        if probe is None:
            return None
        scope = json.dumps(["quote_exploration", "paper" if paper else "exchange",
                            authorization_id or policy.policy_id])
        quote_action = {"action": "quote", "legs": [asdict(leg) for leg in policy.order_legs]}
        abstain_action = {"action": "abstain"}
        loss = self._quote_probe_loss(policy)
        state = {"book": "paper" if paper else "exchange", "loss_limit_usd": str(probe.loss_limit_usd),
                 "worst_case_loss_usd": str(loss), "quote_probability": str(probe.quote_probability),
                 "buying_power": {venue.value: cash for venue, cash in self.free_bp_by_venue.items()}}
        alternatives = (quote_action, abstain_action)
        ledger = self.execution_ledger
        with ledger.transaction():
            row = ledger.conn.execute(
                "SELECT policy,arm,state_json,alternatives_json FROM decisions WHERE authorization_key=?", (scope,),
            ).fetchone()
            if row is not None:
                chosen = row[1]
                if (row[0] != policy.policy_id or json.loads(row[2])["loss_limit_usd"] != str(probe.loss_limit_usd)
                        or json.loads(row[2])["quote_probability"] != str(probe.quote_probability)
                        or json.loads(row[3]) != json.loads(json.dumps(alternatives, default=str))):
                    raise ValueError("exploration authorization already binds different terms")
            else:
                p = probe.quote_probability
                draw = random.Random(scope).randrange(p.denominator) if paper else randbelow(p.denominator)
                chosen = "quote" if draw < p.numerator else "abstain"
                ledger.record_decision(
                    policy=policy.policy_id, commit_sha="", arm=chosen, ts_ms=now_ms,
                    assignment_prob=p if chosen == "quote" else 1 - p,
                    action=quote_action if chosen == "quote" else abstain_action, state=state,
                    alternatives=alternatives, authorization_key=scope,
                )
        if chosen == "quote":
            return None
        receipt = PolicyExecutionReceipt(
            policy_id=policy.policy_id, strategy_family=policy.strategy_family, accepted=False, dry_run=paper,
            status="exploration_abstain", order_ids=(), submitted_payloads=(), expected_settlement_floor_usd=0.0,
            realized_or_simulated_pnl_usd=0.0, upfront_fees_usd=0.0, buying_power_used_usd=0.0,
        )
        self.receipts.append(receipt)
        return receipt

    def validate_funded_policy(
        self,
        policy: FundedPolicy,
        *,
        now_ms: int | None = None,
    ) -> tuple[bool, str | None]:
        """Verify EVERY Single-Policy Reconstruction, calibration, compliance & risk invariant."""
        if not policy.order_legs:
            return False, "empty_order_legs"
        for leg in policy.order_legs:
            if leg.venue is VenueKind.PM_INTL_SIGNAL:
                raise PermissionError("HARD BLOCK: PM_INTL_SIGNAL is strictly non-executable")
            if leg.venue not in (VenueKind.PMUS, VenueKind.KALSHI):
                return False, f"venue_adapter_unavailable:{leg.venue.value}"
            try:
                if leg.side == "rfq_two_sided_quote" and leg.venue is VenueKind.PMUS:
                    if leg.maker_bid_price is None or leg.maker_ask_price is None:
                        raise ValueError("native RFQ requires two prices")
                    _format_price_decimal(leg.maker_bid_price)
                    _format_price_decimal(leg.maker_ask_price)
                elif leg.side in ("buy_yes", "sell_yes"):
                    _format_price_decimal(leg.limit_price)
                    if leg.venue is VenueKind.PMUS:
                        _format_qty_decimal(leg.quantity, leg.min_trade_qty)
                    else:
                        _fixed_decimal(leg.quantity, 2)
                        if leg.quantity % leg.min_trade_qty:
                            raise ValueError("quantity is off the listing grid")
                else:
                    raise ValueError("order side is absent from the venue rail")
            except ValueError as invalid:
                return False, f"invalid_wire_terms:{leg.instrument_id}:{invalid}"

        halted, halt_reason = self.scoreboard.is_strategy_halted(policy.strategy_family)
        if halted:
            return False, f"strategy_halted:{halt_reason}"

        if not policy.executable_ready:
            return False, policy.block_reason or "policy_not_executable_ready"

        if any(leg.post_only for leg in policy.order_legs):
            if policy.calibration_kind is CalibrationKind.EMPIRICAL_CALIBRATED:
                # Until a scoped Stream-4 calibration is published, an enum cannot authorize a quote.
                return False, "own_quote_calibration_required"
            if (policy.calibration_kind is CalibrationKind.COVERED_ASK_BOUNDED_BID
                    and (len(policy.order_legs) != 1 or policy.order_legs[0].side != "rfq_two_sided_quote"
                         or policy.diagnostics.get("standalone_ask_floor_usd", 0) <= 0)):
                return False, "standalone_covered_ask_required"
        probe = policy.quote_exploration
        if probe is not None:
            if (probe != self.quote_exploration or len(policy.order_legs) != 1 or not policy.order_legs[0].post_only
                    or (self._armed and probe.quote_probability == 1)):
                return False, "quote_exploration_authorization_required"
            loss = self._quote_probe_loss(policy)
            if loss > probe.loss_limit_usd or self.risk.total_current_equity - loss <= self.risk.hard_equity_floor:
                return False, "quote_exploration_loss_exceeds_budget"
        if (
            policy.calibration_kind is CalibrationKind.UNCALIBRATED_PRIOR
            and policy.settlement_floor_usd <= 0.0
            and probe is None
        ):
            return False, "uncalibrated_prior_without_positive_settlement_floor"

        if self.risk.kill_switch_tripped:
            return False, f"kill_switch_active:{self.risk.kill_reason}"

        # Pre-flight Rule 5.3(n)(vii) check across ALL legs BEFORE leg 1 is ever submitted!
        # Zero wall-clock heuristic guessing: only expire quotes when caller provides an explicit `now_ms`!
        if now_ms is not None:
            self.compliance.expire_stale_quotes(now_ms)
        if policy.strategy_family != "covered_liability_rfq":
            restricted = self.compliance.restricted_constituent_instruments
            for leg in policy.order_legs:
                if leg.instrument_id in restricted:
                    return False, f"rule_5_3_n_vii_restricted_leg:{leg.instrument_id}"

        # Per-venue buying power (including worst-case limit-price slippage bound!), hard equity reserve
        # floor headroom & single-trade cap check!
        bp_by_venue: dict[VenueKind, float] = {}
        slippage_bound = Fraction(0)
        for leg in policy.order_legs:
            required = leg.buying_power_usd
            if leg.planned_average_price is not None:
                direction = 1 if leg.side == "buy_yes" else -1
                schedule = PMUS_EMPIRICAL_FEES if leg.venue is VenueKind.PMUS else KALSHI_EMPIRICAL_FEES
                limit_fee = schedule.taker_fee_upfront(leg.limit_price, leg.quantity)
                adverse = max(
                    Fraction(0),
                    direction * leg.quantity * (leg.limit_price - leg.planned_average_price)
                    + max(limit_fee - leg.upfront_fee_usd, Fraction(0)),
                )
                required += adverse
                slippage_bound += adverse
            bp_by_venue[leg.venue] = bp_by_venue.get(leg.venue, 0.0) + float(required)
        if (
            policy.calibration_kind is CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED
            and policy.settlement_floor_usd > 0.0
            and float(slippage_bound) >= policy.settlement_floor_usd
        ):
            return False, "settlement_floor_exhausted_at_order_limits"
        total_req_bp = sum(bp_by_venue.values())
        is_risk_reducing = (total_req_bp <= 1e-9)
        if not is_risk_reducing:
            # 1) Hard reserve equity floor headroom check (worst-case unhedged loss MUST NOT breach 25% reserve floor!)
            worst_loss = max(0.0, -policy.settlement_floor_usd, policy.partial_fill_plan.max_unhedged_loss_usd)
            eq_tot = float(self.risk.total_current_equity)
            floor_usd = float(self.risk.hard_equity_floor)
            if eq_tot - worst_loss <= floor_usd:
                return False, f"breaches_equity_floor_headroom:{eq_tot - worst_loss:.2f}<={floor_usd:.2f}"
            # 2) Per-venue free BP & max_single_trade_fraction check (certified positive-floor covered/arb policies
            #    may use up to full free venue BP; statistical/unhedged policies strictly capped at max_single_trade_fraction!)
            for v, req_bp in bp_by_venue.items():
                avail = self.free_bp_by_venue.get(v, 0.0)
                if req_bp > avail + 1e-6:
                    return False, f"insufficient_buying_power:{v.value}:{req_bp:.2f}>{avail:.2f}"
                if policy.calibration_kind not in (
                    CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
                    CalibrationKind.COVERED_ASK_BOUNDED_BID,
                ):
                    v_cap = float(self.risk.current_equity_by_venue.get(v, Fraction(0)) * self.risk.max_single_trade_fraction)
                    if req_bp > v_cap + 1e-6:
                        return False, f"exceeds_single_trade_cap:{v.value}:{req_bp:.2f}>{v_cap:.2f}"

        return True, None

    # ------------------------------------------------------------------ #
    # Low-Level Transport Helpers (Paper vs. Triple-Interlocked Live)
    # ------------------------------------------------------------------ #

    def _pmus_funding_requirement(
        self, positions: Mapping[str, Fraction], visible: Sequence[PmusOrder],
        candidates: Sequence[UncertainOrderExposure] = (), *, exclude_instruction: int | None = None,
    ) -> Fraction:
        venue = VenueKind.PMUS
        ledger = self.execution_ledger
        pending = list(ledger.outstanding_exposures(venue, exclude_instruction=exclude_instruction))
        # Externally originated orders can disappear from the open list while cancellation is still unresolved.
        held = ledger.conn.execute("""SELECT DISTINCT i.target_order_id, item.value
            FROM instructions i JOIN order_events e ON e.venue=i.venue AND e.order_id=i.target_order_id
            JOIN observations r ON r.obs_id=e.obs_id JOIN json_each(r.payload_json,'$.orders') item
            WHERE i.venue=? AND r.channel='cancel_read' AND json_extract(item.value,'$.id')=i.target_order_id
            AND NOT EXISTS (SELECT 1 FROM orders o WHERE o.venue=i.venue AND o.order_id=i.target_order_id)
            ORDER BY e.exchange_ts_ms DESC,e.event_id DESC""", (venue.value,))
        retained = set()
        for oid, raw in held:
            if oid in retained:
                continue
            retained.add(oid)
            k = ledger.order_knowledge(venue, oid)
            if k.is_settled_knowledge and not k.unbacked_fill_qty:
                continue
            order = decode_pmus_order(json.loads(raw), channel="open_orders")
            if order.limit_price is None or not order.observation.instrument_id or k.fill_interval[1] is None:
                raise SchemaMismatch(f"unresolved cancellation lacks bounded terms for {oid}")
            side = "buy_yes" if order.side_sign > 0 else "sell_yes"
            remaining = k.fill_interval[1] - k.filled_by_trades
            fee = PMUS_EMPIRICAL_FEES.fee_reserve(remaining, order.limit_price, side, False, True, taker_coefficient=Fraction(11, 100))
            pending.append(UncertainOrderExposure(venue, order.observation.instrument_id, side, order.limit_price, k, fee))
        known = {item.knowledge.order_id: item for item in pending}
        for order in visible:
            obs = order.observation
            if not obs.instrument_id or order.limit_price is None or obs.leaves_qty is None or obs.leaves_qty < 0:
                raise SchemaMismatch(f"open order {obs.order_id} lacks bounded terms")
            qty = obs.leaves_qty
            side = "buy_yes" if order.side_sign > 0 else "sell_yes"
            local = known.get(obs.order_id)
            if local is not None:
                upper = local.knowledge.fill_interval[1]
                if (local.instrument_id == obs.instrument_id and local.side == side and local.limit_price == order.limit_price
                        and upper is not None and qty <= upper - local.knowledge.filled_by_trades):
                    continue
            # Include every visible commitment not already covered by the durable instructions.
            # A changed price/size can require both exposures until the replacement is attributed.
            knowledge = OrderKnowledge(venue, obs.order_id, qty, obs.state, None, None, Fraction(0))
            fee = PMUS_EMPIRICAL_FEES.fee_reserve(qty, order.limit_price, side, False, True, taker_coefficient=Fraction(11, 100))
            pending.append(UncertainOrderExposure(venue, obs.instrument_id, side, order.limit_price, knowledge, fee))
        # An earlier instruction can predate capture of its fee terms. Use the maximum
        # supported ordinary-order curve over its original quantity in that case.
        for index, item in enumerate(pending):
            if item.fee_reserve_usd is None:
                qty = item.knowledge.requested_qty
                if qty is None:
                    raise SchemaMismatch("outstanding order lacks requested quantity")
                pending[index] = replace(item, fee_reserve_usd=PMUS_EMPIRICAL_FEES.fee_reserve(qty, item.limit_price, item.side, False, True))
        for candidate in candidates:
            protects_existing_exit = any(item.closing and item.side == candidate.side
                                         and item.instrument_id == candidate.instrument_id for item in pending)
            if candidate.closing or protects_existing_exit:
                risk = compute_dual_outcome_risk(instrument_id=candidate.instrument_id,
                    confirmed_net_qty=positions.get(candidate.instrument_id, Fraction(0)), pending_orders=pending,
                    include_unapplied_prefixes=True)
                capacity = risk.min_possible_net_qty if candidate.side == "sell_yes" else -risk.max_possible_net_qty
                if candidate.knowledge.requested_qty > capacity:
                    raise ValueError(f"order exceeds inventory available after exit commitments at {candidate.instrument_id}: {capacity}")
            pending.append(candidate)
        return gross_binary_funding_required(venue, positions, pending)

    def _pmus_supported_buying_power(self, balance: PmusBalance, positions: Mapping[str, Fraction]) -> Fraction | None:
        ledger = self.execution_ledger
        cash = ledger.cash(VenueKind.PMUS)
        if (cash.short_collateral_usd != balance.margin_requirement_usd
                or ledger.net_positions(VenueKind.PMUS) != {i: q for i, q in positions.items() if q}):
            return None
        observed = balance.current_balance_usd
        ranges = cash.cash_excl_collateral_ranges
        if not any(low <= observed <= high for low, high in ranges):
            return None
        return balance.buying_power_usd - (observed - ranges[0][0])

    def _reconciled_pmus_funding(self) -> tuple[PmusBalance, dict[str, Fraction], list[PmusOrder], list[int]]:
        snapshot = self._read_pmus_funding()
        if (self.execution_ledger.cash(VenueKind.PMUS).cash_excl_collateral_usd is None
                or self._pmus_supported_buying_power(snapshot[0], snapshot[1]) is None):
            if not self.recover_pmus_orders(full_account=True):
                raise SchemaMismatch("PMUS activity history did not reach a fully decoded end page")
            snapshot = self._read_pmus_funding()
        return snapshot

    def pmus_sizing_budget(self) -> Fraction:
        """Venue buying power available for additional commitments after outstanding order exposure."""
        if not self.is_live_armed:
            return as_fraction(self.free_bp_by_venue.get(VenueKind.PMUS, 0.0))
        balance, positions, visible, _ = self._reconciled_pmus_funding()
        with self.execution_ledger.transaction():
            available = self._pmus_supported_buying_power(balance, positions)
            if available is None:
                raise ValueError("PMUS funding sources do not reconcile")
            reserve = self._pmus_funding_requirement(positions, visible)
            return max(Fraction(0), available - reserve)

    def _blocked_order_policy(
        self, policy: FundedPolicy, authorization_id: str | None, is_sim: bool, reason: str | None,
    ) -> PolicyExecutionReceipt:
        """A gate on new effects cannot erase instructions previously dispatched by this decision."""
        recorded = []
        payloads = []
        if not is_sim and policy.order_legs:
            ledger = self.execution_ledger
            legs = json.loads(json.dumps([asdict(leg) for leg in policy.order_legs], default=str))
            for venue in dict.fromkeys(leg.venue for leg in policy.order_legs):
                key = _order_authorization_key(venue, policy.policy_id, authorization_id)
                with ledger.transaction():
                    row = ledger.decision_instruction(key, "leg:0")
                    if row is None:
                        continue
                    plan = json.loads(row["action_json"])
                    if plan["policy_id"] == policy.policy_id and plan["legs"] == legs:
                        for instruction, wire, tif in ledger.conn.execute(
                            """SELECT instruction_id,request_json,time_in_force FROM orders WHERE decision_id=? AND dispatch_started=1
                               ORDER BY instruction_id""", (row["decision_id"],),
                        ):
                            self._apply_captured_order_responses(venue, instruction)
                            recorded.append((ledger.recovered_submission(instruction), tif))
                            payloads.append(json.loads(wire))
        attempts = [self._recover_kalshi_instruction(sub.instruction_id) if sub.venue is VenueKind.KALSHI
                    else self._refresh_recovered_order(sub, tif) for sub, tif in recorded]
        pending = next((sub for sub in attempts if not sub.is_final or (
            sub.confirmed_filled_qty and (not sub.has_complete_trade_detail or sub.fee_usd is None))), None)
        status = "blocked"
        if attempts:
            status = "awaiting_order_evidence" if pending else "order_evidence_recovered"
        fees = {Fraction(0)}
        for sub in attempts:
            fees = {a + b for a in fees for b in sub.fee_amounts}
        receipt = PolicyExecutionReceipt(
            policy_id=policy.policy_id, strategy_family=policy.strategy_family, dry_run=is_sim,
            accepted=None if attempts else False, status=status,
            order_ids=tuple(sub.order_id for sub in attempts if sub.order_id), submitted_payloads=tuple(payloads),
            expected_settlement_floor_usd=policy.settlement_floor_usd,
            realized_or_simulated_pnl_usd=None if attempts else 0.0,
            upfront_fees_usd=float(next(iter(fees))) if len(fees) == 1 else None,
            disputed_fee_amounts_usd=tuple(map(float, sorted(fees))) if len(fees) > 1 else (),
            buying_power_used_usd=None if attempts else 0.0, block_reason=reason,
            pending_instruction_id=pending.instruction_id if pending else None,
        )
        self.receipts.append(receipt)
        return receipt

    def _refresh_recovered_order(self, sub: OrderSubmission, time_in_force: str) -> OrderSubmission:
        if not sub.recovered or not sub.order_id:
            return sub
        quantity = sub.confirmed_filled_qty
        missing_detail = quantity is None or (quantity > 0 and (not sub.has_complete_trade_detail or sub.fee_usd is None))
        if missing_detail or (not sub.is_final and time_in_force == "ioc"):
            if sub.venue is VenueKind.PMUS:
                self.recover_pmus_orders(order_id=sub.order_id)
            else:
                self._recover_kalshi_instruction(sub.instruction_id)
            return self.execution_ledger.recovered_submission(sub.instruction_id)
        return sub

    def _order_receipt_if_deferred(
        self, submission: OrderSubmission | ParsedV2OrderResponse, payload: dict[str, Any], *,
        policy_id: str, family: str, floor: float, resting: bool = False,
        continue_recovered_prefix: bool = False, previous_ids: Sequence[str] = (), previous_payloads: Sequence[dict[str, Any]] = (),
    ) -> PolicyExecutionReceipt | None:
        """Leave the instruction in the funding fold until recovery establishes the policy's disposition."""
        if not isinstance(submission, OrderSubmission):
            return None
        sent = submission.outcome is not SubmissionOutcome.NOT_SENT
        quantity = submission.confirmed_filled_qty
        recovery_receipt = submission.recovered and not continue_recovered_prefix
        if sent and not recovery_receipt:
            if submission.outcome is SubmissionOutcome.REJECTED:
                return None
            if resting:
                if quantity == 0 and (submission.state is OrderLifecycleState.WORKING or submission.is_final):
                    return None
            elif submission.is_final and (quantity == 0 or (
                submission.has_complete_trade_detail and submission.avg_fill_price is not None and submission.fee_usd is not None
            )):
                return None
        payloads = tuple(previous_payloads) + ((payload,) if sent else ())
        ids = tuple(previous_ids) + ((submission.order_id,) if submission.order_id else ())
        known_zero = not payloads
        filled_before_resting = (resting and submission.is_final and submission.has_complete_trade_detail
                                 and submission.fee_usd is not None)
        established = submission.is_final and (quantity == 0 or (
            submission.has_complete_trade_detail and submission.fee_usd is not None))
        if recovery_receipt and established and sent:
            status = "order_evidence_recovered"
        elif recovery_receipt and resting and quantity == 0 and submission.state is OrderLifecycleState.WORKING:
            status = "resting_order_recovered"
        elif filled_before_resting:
            status = "order_executed_before_resting"
        else:
            status = "awaiting_order_evidence" if sent else "funding_declined"
        if submission.instruction_id is not None and not submission.recovered:
            self.execution_ledger.release_unsent_siblings(submission.instruction_id)
        receipt = PolicyExecutionReceipt(
            policy_id=policy_id, strategy_family=family, dry_run=False,
            accepted=False if known_zero else None,
            status=status,
            order_ids=ids, submitted_payloads=payloads, expected_settlement_floor_usd=floor,
            realized_or_simulated_pnl_usd=0.0 if known_zero else None,
            upfront_fees_usd=(float(submission.fee_usd) if established and submission.fee_usd is not None and not previous_payloads
                              else (0.0 if known_zero else None)),
            buying_power_used_usd=0.0 if known_zero else None, block_reason=submission.reason,
            pending_instruction_id=None if established or not sent else submission.instruction_id,
            disputed_fee_amounts_usd=(tuple(map(float, sorted(submission.fee_amounts)))
                                      if not previous_payloads and len(submission.fee_amounts) > 1 else ()),
        )
        self.receipts.append(receipt)
        return receipt

    def _submit_pmus_v2_order(
        self,
        leg: ConcreteOrderLeg,
        *,
        time_in_force: str,
        dry_run: bool,
        policy_id: str,
        authorization_id: str | None = None,
        policy: FundedPolicy | None = None,
        leg_index: int = 0,
        unwind_of: int | None = None,
        sequence: Sequence[int] | None = None,
        max_unwind_slippage_usd_per_contract: float | None = None,
        closing: bool = False,
        triggered_by_rfq_id: str | None = None,
    ) -> tuple[dict[str, Any], OrderSubmission | ParsedV2OrderResponse]:
        if leg.venue is VenueKind.PM_INTL_SIGNAL:
            raise PermissionError("HARD BLOCK: PM_INTL_SIGNAL is non-executable")
        if leg.venue is not VenueKind.PMUS:
            raise ValueError("PMUS transport requires a PMUS instruction")
        payload, candidate = _pmus_order_terms(leg, time_in_force, closing)
        if dry_run or not self._armed:
            # HARD Rule 5.3(n)(vii) information barrier check BEFORE any order leaves!
            self.compliance.check_order_action_allowed(
                action="create",
                instrument_id=leg.instrument_id,
                triggered_by_rfq_id=triggered_by_rfq_id,
            )
            # Strict PAPER_ONLY / dry-run deterministic receipt (zero HTTP POST!)
            return payload, ParsedV2OrderResponse(
                order_id=f"paper-v2-{uuid.uuid4().hex[:10]}",
                lifecycle_state=OrderLifecycleState.FILLED if time_in_force == "ioc" else OrderLifecycleState.WORKING,
                filled_qty=leg.quantity if time_in_force == "ioc" else Fraction(0),
                leaves_qty=Fraction(0) if time_in_force == "ioc" else leg.quantity,
                avg_fill_price=leg.limit_price if time_in_force == "ioc" else None,
                upfront_fee_usd=leg.upfront_fee_usd if time_in_force == "ioc" else Fraction(0),
            )

        if self.creds is None or self.creds.pmus is None:
            raise RuntimeError("PMUS credentials required for LIVE_ARMED order submission")
        path = "/v2/orders"
        ledger = self.execution_ledger
        key = _order_authorization_key(leg.venue, policy_id, authorization_id)
        slot = f"unwind:{unwind_of}" if unwind_of is not None else f"leg:{leg_index}"
        legs = policy.order_legs if policy is not None else (leg,)
        plan = {
            "policy_id": policy_id, "legs": [asdict(l) for l in legs],
            "sequence": list(sequence if sequence is not None else range(len(legs))),
            "contingency": asdict(policy.partial_fill_plan) if policy is not None else None,
            "max_unwind_slippage_usd_per_contract": max_unwind_slippage_usd_per_contract,
            "strategy_family": policy.strategy_family if policy is not None else None,
            "calibration_kind": policy.calibration_kind if policy is not None else None,
            "existing_lots": [asdict(lot) for lot in policy.existing_lots] if policy is not None else [],
            "standalone_closing": closing if policy is None else False,
            "standalone_tif": time_in_force if policy is None else None,
        }
        action_json = json.dumps(plan, sort_keys=True, default=str)

        def declined(reason: str):
            return payload, OrderSubmission(leg.venue, SubmissionOutcome.NOT_SENT, None, reason=reason)

        def prior(row):
            if row is None:
                return None
            if row["action_json"] != action_json or (row["instruction_id"] is not None and json.loads(row["request_json"]) != payload):
                return declined("authorization already binds different terms")
            if row["instruction_id"] is not None and (row["dispatch_started"] or row["submission_outcome"] is not None):
                self._apply_captured_order_responses(leg.venue, row["instruction_id"])
                return payload, ledger.recovered_submission(row["instruction_id"])
            return None

        def decline_remaining(row, reason: str):
            # The caller owns the ledger write transaction and has checked for a competing dispatch.
            if row is not None and row["instruction_id"] is not None:
                instruction_id = row["instruction_id"]
                ledger.release_unsent_siblings(instruction_id)
                return payload, OrderSubmission(leg.venue, SubmissionOutcome.NOT_SENT, None,
                                                reason=reason, instruction_id=instruction_id)
            return declined(reason)

        with ledger.transaction():
            existing = prior(ledger.decision_instruction(key, slot))
        if existing is not None:
            wire, sub = existing
            return wire, self._refresh_recovered_order(sub, time_in_force)
        try:
            balance, positions, visible, evidence = self._reconciled_pmus_funding()
        except (httpx.HTTPError, ValueError) as exc:
            with ledger.transaction():
                row = ledger.decision_instruction(key, slot)
                existing = prior(row)
                if existing is not None:
                    return existing
                return decline_remaining(row, f"funding evidence unavailable: {exc}")

        self._refresh_quote_barriers(leg.instrument_id)
        with ledger.transaction():
            row = ledger.decision_instruction(key, slot)
            existing = prior(row)
            if existing is not None:
                return existing
            available = self._pmus_supported_buying_power(balance, positions)
            if available is None:
                return decline_remaining(row, "account cash, collateral, fees or positions require reconciliation")
            if row is None and unwind_of is not None:
                return declined("unwind requires its persisted parent instruction")
            if row is None:
                entries = []
                for index in plan["sequence"]:
                    planned_leg = legs[index]
                    if planned_leg.venue is not VenueKind.PMUS:
                        continue
                    tif = time_in_force if policy is None else ("gtc" if planned_leg.post_only else "ioc")
                    wire, exposure = _pmus_order_terms(planned_leg, tif, closing if policy is None else False)
                    entries.append((f"leg:{index}", planned_leg, tif, wire, exposure))
            elif row["instruction_id"] is None:
                source = ledger.conn.execute(
                    """SELECT instrument_id, side FROM orders WHERE decision_id=? AND instruction_id=?
                       AND dispatch_started=1 AND closing=0""", (row["decision_id"], unwind_of),
                ).fetchone()
                if (source is None or source[0] != leg.instrument_id or source[1] == leg.side or not closing
                        or candidate.knowledge.requested_qty > ledger.instruction_knowledge(unwind_of).filled_by_trades):
                    return declined("unwind exceeds the attributable fill or changes its instrument or direction")
                entries = [(slot, leg, time_in_force, payload, candidate)]
            else:
                entries = []
            try:
                required = self._pmus_funding_requirement(
                    positions, visible, [e[4] for e in entries] if entries else [candidate],
                    exclude_instruction=row["instruction_id"] if row is not None else None,
                )
            except ValueError as exc:
                return decline_remaining(row, str(exc))
            if required > available:
                return decline_remaining(row, f"joint orders require {required} USD, available {available}")
            if row is None:
                decision_id = ledger.record_decision(
                    policy=policy_id, authorization_key=key, commit_sha="", action=plan,
                    state={"venue": leg.venue.value, "funding_observations": evidence,
                           "free_bp_usd": str(available), "joint_required_usd": str(required),
                           "funding_terms": {"currency": "USD", "collateral_per_short": "1",
                               "api_taker_coefficient": str(PMUS_EMPIRICAL_FEES.taker_coeff_upfront),
                               "straight_maker_coefficient": str(PMUS_EMPIRICAL_FEES.maker_coeff),
                               "combo_maker_coefficient": str(PMUS_EMPIRICAL_FEES.combo_maker_coeff),
                               "combo_taker_extra_coefficient": "3/50", "fee_schedule": "https://docs.polymarket.us/fees"}},
                )
            else:
                decision_id = row["decision_id"]
            for entry_slot, planned_leg, tif, wire, exposure in entries:
                ledger.record_order_intent(
                    venue=planned_leg.venue, client_key=f"semarb-{uuid.uuid4().hex[:20]}", decision_id=decision_id,
                    path=path, payload=wire, instrument_id=planned_leg.instrument_id, side=planned_leg.side,
                    limit_price=exposure.limit_price, requested_qty=exposure.knowledge.requested_qty, time_in_force=tif,
                    post_only=planned_leg.post_only, instruction_slot=entry_slot, dispatch_started=False,
                    fee_reserve_usd=exposure.fee_reserve_usd, closing=exposure.closing,
                )
            current = ledger.decision_instruction(key, slot)
            if current is None or current["instruction_id"] is None or json.loads(current["request_json"]) != payload:
                raise ValueError("dispatch does not match the funded instruction")
            instruction_id = current["instruction_id"]
            # HARD Rule 5.3(n)(vii) information barrier check BEFORE any order leaves!
            self._check_live_constituent_action("create", leg.instrument_id, triggered_by_rfq_id)
            hdrs = {**self.creds.pmus.sign_headers("POST", path), "Idempotency-Key": current["client_key"], "User-Agent": USER_AGENT}
            if not ledger.claim_dispatch(instruction_id):
                return payload, ledger.recovered_submission(instruction_id)
        return payload, self._send_claimed_order(leg.venue, path, hdrs, payload, instruction_id)

    def _send_claimed_order(
        self, venue: VenueKind, path: str, headers: Mapping[str, str], payload: Mapping, instruction_id: int,
    ) -> OrderSubmission:
        ledger = self.execution_ledger
        base = PMUS_API if venue is VenueKind.PMUS else KALSHI_BASE
        try:
            resp = self.http.post(base + path, headers=headers, json=payload)
        except httpx.TransportError as exc:
            sub = OrderSubmission(venue, SubmissionOutcome.UNKNOWN, None, reason=type(exc).__name__)
            with ledger.transaction():
                obs_id = ledger.record_observation(venue, "post_transport_error", {"error": sub.reason},
                                                   request={"instruction_id": instruction_id})
                ledger.record_submission_result(instruction_id, sub, obs_id)
            return replace(ledger.recovered_submission(instruction_id), recovered=False, reason=sub.reason)
        try:
            body = resp.json()
        except ValueError:
            body = resp.text
        ledger.record_observation(
            venue, "post_order", body, http_status=resp.status_code,
            request={"instruction_id": instruction_id},
        )
        reason = self._apply_captured_order_responses(venue, instruction_id)
        return replace(ledger.recovered_submission(instruction_id), recovered=False, reason=reason)

    def _submit_pmus_rfq_quote(
        self,
        *,
        rfq_id: str,
        our_ask_for_requester_buy: Fraction,
        our_bid_for_requester_sell: Fraction,
        dry_run: bool,
        constituents: Sequence[str],
        authorization_id: str,
    ) -> tuple[dict[str, Any], str | None, str | None, int | None]:
        payload = build_pmus_rfq_quote_payload(
            rfq_id=rfq_id,
            our_ask_for_requester_buy=our_ask_for_requester_buy,
            our_bid_for_requester_sell=our_bid_for_requester_sell,
            rest_remainder=False,
            post_only=True,
        )
        if dry_run or not self._armed:
            return payload, f"paper-rfq-q-{uuid.uuid4().hex[:10]}", None, None

        if self.creds is None or self.creds.pmus is None:
            raise RuntimeError("PMUS credentials required for LIVE_ARMED RFQ quote submission")
        path = "/v1/rfqs/quotes"
        protected = sorted(set(constituents))
        if not protected:
            raise ValueError("quote requires its constituent instruments")
        key = json.dumps(["rfq_quote", authorization_id])
        ledger = self.execution_ledger
        with ledger.transaction():
            row = ledger.conn.execute("""SELECT i.instruction_id,i.request_json,d.action_json FROM instructions i
                JOIN decisions d USING(decision_id) WHERE d.authorization_key=? AND i.instruction_slot='quote'""", (key,)).fetchone()
            if row:
                iid, wire, action = row
                if json.loads(wire) != payload or json.loads(action)["constituents"] != protected:
                    return payload, None, "authorization already binds different quote terms", None
            else:
                did = ledger.record_decision(policy="rfq_quote", commit_sha="", authorization_key=key,
                    action={"rfq_id": rfq_id, "constituents": protected}, state={})
                iid = ledger.record_instruction(venue=VenueKind.PMUS, decision_id=did, slot="quote",
                    method="POST", path=path, payload=payload)
            if not ledger.claim_dispatch(iid):
                # Replaying the acknowledgement as a new quote would restart the last-look clock.
                ack = ledger.conn.execute("""SELECT json_extract(payload_json,'$.quoteId') FROM observations
                    WHERE channel='post_quote' AND http_status=200 AND json_extract(request_json,'$.instruction_id')=?""",
                    (iid,)).fetchone()
                return payload, ack[0] if ack else None, "existing_quote_instruction", iid
        try:
            body, _ = self._observed_request(VenueKind.PMUS, "POST", path, channel="post_quote",
                                             body=payload, instruction_id=iid)
        except httpx.HTTPError as exc:
            return payload, None, str(exc), iid
        qid = body.get("quoteId") if isinstance(body, Mapping) else None
        return payload, qid if isinstance(qid, str) else None, None, iid

    def _check_live_constituent_action(self, action: str, instrument: str, triggered_by_rfq_id: str | None = None) -> None:
        self.compliance.check_order_action_allowed(action=action, instrument_id=instrument, triggered_by_rfq_id=triggered_by_rfq_id)
        if self._outstanding_quote_barriers(instrument):
            raise Rule53nComplianceViolation(f"constituent {instrument} has an outstanding quote")

    def _outstanding_quote_barriers(self, instrument: str):
        return self.execution_ledger.conn.execute("""SELECT i.instruction_id,
                json_extract(d.action_json,'$.rfq_id'), json_extract(r.payload_json,'$.quoteId')
            FROM instructions i JOIN decisions d USING(decision_id)
            JOIN json_each(d.action_json,'$.constituents') leg
            LEFT JOIN observations r ON r.channel='post_quote' AND r.http_status=200
                AND json_extract(r.request_json,'$.instruction_id')=i.instruction_id
            WHERE d.policy='rfq_quote' AND i.dispatch_started=1 AND leg.value=?
            AND NOT EXISTS (SELECT 1 FROM observations t WHERE t.channel='quote_terminal'
                AND json_extract(t.request_json,'$.instruction_id')=i.instruction_id)""", (instrument,)).fetchall()

    def _refresh_quote_barriers(self, instrument: str) -> None:
        for iid, rfq, qid in self._outstanding_quote_barriers(instrument):
            query = {"rfqId": rfq, "userFilter": "USER_FILTER_SELF"}
            if qid:
                query["quoteId"] = qid
            body, source = self._observed_request(VenueKind.PMUS, "GET", "/v1/rfqs/quotes", channel="quote_lookup", params=query)
            for item in body.get("quotes", []) if isinstance(body, Mapping) else ():
                if qid and isinstance(item, Mapping) and item.get("id") == qid and item.get("rfqId") == rfq:
                    try:
                        evidence = decode_pmus_quote(item)
                    except SchemaMismatch:
                        continue
                    self._record_rfq_order_or_delete(evidence, item, iid, source)

    def _confirm_pmus_rfq_quote(
        self,
        *,
        rfq_id: str,
        quote_id: str,
        dry_run: bool,
    ) -> tuple[bool, str | None]:
        if dry_run or not self._armed:
            return True, None
        if self.creds is None or self.creds.pmus is None:
            raise RuntimeError("PMUS credentials required for LIVE_ARMED RFQ confirmation")
        path = f"/v1/rfqs/{quote(rfq_id, safe='')}/quotes/{quote(quote_id, safe='')}/confirm"
        ledger = self.execution_ledger
        key = json.dumps(["rfq_confirm", rfq_id, quote_id])
        with ledger.transaction():
            row = ledger.conn.execute("""SELECT instruction_id FROM instructions JOIN decisions USING(decision_id)
                WHERE authorization_key=? AND instruction_slot='confirm'""", (key,)).fetchone()
            if row:
                instruction_id = row[0]
            else:
                decision_id = ledger.record_decision(policy="rfq_confirm", commit_sha="", authorization_key=key,
                    action={"rfq_id": rfq_id, "quote_id": quote_id}, state={})
                instruction_id = ledger.record_instruction(venue=VenueKind.PMUS, decision_id=decision_id,
                    slot="confirm", method="PUT", path=path, payload={})
            if not ledger.claim_dispatch(instruction_id):
                ok = ledger.conn.execute("""SELECT 1 FROM observations WHERE channel='confirm_quote' AND http_status=200
                    AND json_extract(request_json,'$.instruction_id')=?""", (instruction_id,)).fetchone()
                return ok is not None, None if ok is not None else "confirmation_awaits_exchange_evidence"
        try:
            self._observed_request(VenueKind.PMUS, "PUT", path, channel="confirm_quote", body={},
                                   instruction_id=instruction_id)
        except httpx.HTTPError as exc:
            return False, type(exc).__name__
        return True, None

    def _submit_kalshi_v2_order(
        self,
        leg: ConcreteOrderLeg,
        *,
        time_in_force: str,
        dry_run: bool,
        policy_id: str,
        authorization_id: str | None = None,
        policy: FundedPolicy | None = None,
        leg_index: int = 0,
        unwind_of: int | None = None,
        sequence: Sequence[int] | None = None,
        closing: bool = False,
        reduce_only: bool = False,
    ) -> tuple[dict[str, Any], OrderSubmission | ParsedV2OrderResponse]:
        venue = VenueKind.KALSHI
        if leg.venue is not venue:
            raise ValueError("Kalshi transport requires a Kalshi instruction")
        payload = build_kalshi_v2_order_payload(
            ticker=leg.instrument_id,
            side=leg.side,
            limit_price=leg.limit_price,
            quantity=leg.quantity,
            client_order_id=f"semarb-k-{uuid.uuid4().hex}",
            time_in_force=time_in_force,
            post_only=leg.post_only,
            reduce_only=reduce_only,
        )
        if dry_run or not self._armed:
            is_ioc = (time_in_force == "ioc")
            return payload, ParsedV2OrderResponse(
                order_id=f"paper-kalshi-{uuid.uuid4().hex[:10]}",
                lifecycle_state=OrderLifecycleState.FILLED if is_ioc else OrderLifecycleState.WORKING,
                filled_qty=leg.quantity if is_ioc else Fraction(0),
                leaves_qty=Fraction(0) if is_ioc else leg.quantity,
                avg_fill_price=leg.limit_price if is_ioc else None,
                upfront_fee_usd=leg.upfront_fee_usd if is_ioc else Fraction(0),
            )

        if self.creds is None or self.creds.kalshi is None:
            raise RuntimeError("Kalshi credentials required for LIVE_ARMED order submission")
        path = "/trade-api/v2/portfolio/events/orders"
        ledger = self.execution_ledger
        key = _order_authorization_key(venue, policy_id, authorization_id)
        slot = f"unwind:{unwind_of}" if unwind_of is not None else f"leg:{leg_index}"
        legs = policy.order_legs if policy is not None else (leg,)
        plan = {"policy_id": policy_id, "legs": [asdict(item) for item in legs],
                "sequence": list(sequence if sequence is not None else range(len(legs))),
                "contingency": asdict(policy.partial_fill_plan) if policy is not None else None,
                "closing": closing if policy is None else None}
        encoded_plan = json.dumps(plan, sort_keys=True, default=str)
        qty = Fraction(payload["count"])
        price = Fraction(payload["price"])
        side = "buy_yes" if payload["side"] == "bid" else "sell_yes"
        fee_reserve = max(leg.upfront_fee_usd, KALSHI_EMPIRICAL_FEES.fee_reserve(qty, price, side, leg.post_only))

        def declined(reason: str):
            return payload, OrderSubmission(venue, SubmissionOutcome.NOT_SENT, None, reason=reason)

        def prior_intent(row):
            if row is not None and row["action_json"] != encoded_plan:
                return declined("authorization already binds a different policy")
            if row is not None and row["instruction_id"] is not None:
                wire = json.loads(row["request_json"])
                if wire != {**payload, "exchange_index": wire["exchange_index"], "client_order_id": row["client_key"]}:
                    return declined("authorization already binds a different request")
                return wire, row["instruction_id"]
            return None

        prior = prior_intent(ledger.decision_instruction(key, slot))
        if prior is not None:
            wire, previous = prior
            return prior if isinstance(previous, OrderSubmission) else (wire, self._recover_kalshi_instruction(previous))

        try:
            market_path = f"/trade-api/v2/markets/{quote(leg.instrument_id, safe='')}"
            market_page, listing_obs = self._observed_request(venue, "GET", market_path, channel="order_route")
            market = market_page.get("market") if isinstance(market_page, Mapping) else None
            if (not isinstance(market, Mapping) or market.get("ticker") != leg.instrument_id
                    or type(market.get("exchange_index")) is not int or market["exchange_index"] < 0):
                raise SchemaMismatch("Kalshi market lacks an attributable exchange index")
            payload["exchange_index"] = market["exchange_index"]
            selectors = {field: payload[field] for field in ("exchange_index", "subaccount")}
            funding_since = ledger.conn.execute("SELECT COALESCE(MAX(obs_id),0) FROM observations").fetchone()[0]
            balance, funding_obs = self._observed_request(
                venue, "GET", "/trade-api/v2/portfolio/balance", channel="funding", params=selectors,
            )
            cash = _frac(balance.get("balance_dollars")) if isinstance(balance, Mapping) else None
            if cash is None or cash < 0:
                raise SchemaMismatch("Kalshi shard balance is unavailable")
        except (httpx.HTTPError, SchemaMismatch) as exc:
            prior = prior_intent(ledger.decision_instruction(key, slot))
            if prior is not None:
                wire, previous = prior
                return prior if isinstance(previous, OrderSubmission) else (wire, self._recover_kalshi_instruction(previous))
            return declined(f"funding evidence unavailable: {exc}")

        with ledger.transaction():
            row = ledger.decision_instruction(key, slot)
            prior = prior_intent(row)
            if prior is None:
                if unwind_of is not None:
                    parent = ledger.conn.execute(
                        """SELECT instrument_id,side FROM orders WHERE instruction_id=?
                           AND decision_id=? AND venue=? AND dispatch_started=1""",
                        (unwind_of, row["decision_id"] if row else None, venue.value),
                    ).fetchone()
                    if (parent is None or parent != (leg.instrument_id, "sell_yes" if side == "buy_yes" else "buy_yes")
                            or qty > ledger.instruction_knowledge(unwind_of).filled_by_trades or not payload["reduce_only"]):
                        return declined("unwind must reduce the attributable parent fill")
                unit_cost = price if side == "buy_yes" else 1 - price
                pending = ledger.outstanding_exposures(venue, subaccount_and_index=(payload["subaccount"], payload["exchange_index"]))
                # The venue limit bounds acquisition. An attributed closing order still occupies
                # inventory until a terminal record establishes the unexecuted remainder.
                if closing:
                    owned = sum((lot.net_qty for lot in self.owned_inventory
                                 if lot.venue is venue and lot.instrument_id == leg.instrument_id), Fraction(0))
                    if unwind_of is not None:
                        owned = ledger.net_positions(venue).get(leg.instrument_id, Fraction(0))
                    direction = 1 if side == "sell_yes" else -1
                    committed = sum((item.knowledge.fill_interval[1] - (item.knowledge.filled_by_trades if unwind_of is not None else 0)
                                     for item in pending if item.instrument_id == leg.instrument_id and item.side == side), Fraction(0))
                    if qty > direction * owned - committed:
                        return declined("exit exceeds ledger-adjusted inventory available to close")
                else:
                    required = gross_binary_funding_required(venue, {}, pending) + qty * unit_cost + fee_reserve
                    for filled_side, filled_price, filled_qty, reserve_fee in ledger.conn.execute(
                        """SELECT o.side,o.limit_price,o.requested_qty,o.fee_reserve_usd FROM orders o
                           WHERE o.venue=? AND o.book='exchange' AND json_extract(o.request_json,'$.subaccount')=?
                           AND json_extract(o.request_json,'$.exchange_index')=? AND o.order_id IS NOT NULL
                           AND o.closing=0 AND EXISTS (
                               SELECT 1 FROM order_events e WHERE e.venue=o.venue AND e.order_id=o.order_id
                               AND e.obs_id>? AND e.state IN ('filled','canceled','expired') AND e.cum_qty!='0/1'
                           )""",
                        (venue.value, payload["subaccount"], payload["exchange_index"], funding_since),
                    ):
                        # An execution evidenced during the balance read can still be absent from its buying power.
                        fill_limit = Fraction(filled_price)
                        required += Fraction(filled_qty) * (fill_limit if filled_side == "buy_yes" else 1 - fill_limit)
                        required += Fraction(reserve_fee)
                    if required > cash:
                        return declined(f"Kalshi orders require {required} USD, available {cash}")

                decision_id = (row["decision_id"] if row is not None else ledger.record_decision(
                    policy=policy_id, authorization_key=key, commit_sha="", action=plan,
                    state={"cash_usd": str(cash), "funding_observation": funding_obs, "listing_observation": listing_obs},
                ))
                instruction = ledger.record_order_intent(
                    venue=venue, client_key=payload["client_order_id"], decision_id=decision_id, path=path, payload=payload,
                    instrument_id=leg.instrument_id, side=side, limit_price=price, requested_qty=qty,
                    time_in_force=time_in_force, post_only=leg.post_only, instruction_slot=slot,
                    dispatch_started=False, fee_reserve_usd=fee_reserve, closing=closing,
                )
                claimed = ledger.claim_dispatch(instruction)

        if prior is not None:
            wire, previous = prior
            return prior if isinstance(previous, OrderSubmission) else (wire, self._recover_kalshi_instruction(previous))
        if not claimed:
            return payload, self._recover_kalshi_instruction(instruction)
        headers = {**self.creds.kalshi.sign_headers("POST", path), "User-Agent": USER_AGENT}
        sub = self._send_claimed_order(venue, path, headers, payload, instruction)
        if sub.order_id is not None and (sub.confirmed_filled_qty != 0 or time_in_force == "ioc"):
            return payload, replace(self._recover_kalshi_instruction(instruction), recovered=False, reason=sub.reason)
        return payload, sub

    def _observed_request(
        self, venue: VenueKind, method: str, path: str, *, channel: str,
        params: Mapping | None = None, body: Mapping | None = None, instruction_id: int | None = None,
    ) -> tuple[Any, int]:
        """Preserve the full response, including ambiguous transport outcomes."""
        if method != "GET" and not self._armed:
            raise PermissionError("exchange write requires an armed executor")
        if venue not in (VenueKind.PMUS, VenueKind.KALSHI):
            raise PermissionError(f"no executable transport for {venue.value}")
        signer, base = ((self.creds.pmus, PMUS_API) if venue is VenueKind.PMUS else (self.creds.kalshi, KALSHI_BASE))
        headers = {**signer.sign_headers(method, path), "User-Agent": USER_AGENT}
        req = {"method": method, "path": path, "params": params, "instruction_id": instruction_id}
        try:
            response = self.http.request(method, base + path, headers=headers, params=params, json=body)
        except httpx.TransportError as exc:
            self.execution_ledger.record_observation(venue, channel + "_transport_error", {"error": type(exc).__name__}, request=req)
            raise
        try:
            result = response.json()
        except ValueError:
            result = response.text
        obs_id = self.execution_ledger.record_observation(venue, channel,
            result, request=req, http_status=response.status_code)
        response.raise_for_status()
        return result, obs_id

    def _open_cancellation_targets(
        self, venue: VenueKind,
    ) -> tuple[dict[str, tuple[str, int | None]], list[int], list[str]]:
        """Keep every attributable target and the evidence for any gap in the selection."""
        pmus = venue is VenueKind.PMUS
        path = "/v2/orders/open" if pmus else "/trade-api/v2/portfolio/orders"
        params = {} if pmus else {"status": "resting"}
        seen = set()
        targets = {}
        conflicting = set()
        sources, issues = [], []
        while True:
            try:
                page, source = self._observed_request(venue, "GET", path, channel="cancel_read", params=params)
            except httpx.HTTPError as exc:
                issues.append(str(exc))
                break
            sources.append(source)
            if not isinstance(page, Mapping) or not isinstance(page.get("orders"), list):
                issues.append(f"observation {source} lacks the open-order list")
                break
            for index, raw in enumerate(page["orders"]):
                try:
                    obs = (decode_pmus_order(raw, channel="open_orders").observation if pmus
                           else decode_kalshi_order(raw, channel="open_orders")[0])
                    if not obs.instrument_id:
                        raise SchemaMismatch(f"order {obs.order_id} lacks instrument")
                except SchemaMismatch as exc:
                    issues.append(f"observation {source}, order {index}: {exc}")
                    continue
                self.execution_ledger.record_order_observation(obs, obs_id=source)
                subaccount = None if pmus else raw.get("subaccount_number")
                route = (obs.instrument_id, subaccount)
                if obs.order_id in targets and targets[obs.order_id] != route:
                    conflicting.add(obs.order_id)
                    del targets[obs.order_id]
                    issues.append(f"inconsistent cancel target {obs.order_id}")
                if not obs.state.is_terminal and obs.order_id not in conflicting:
                    targets[obs.order_id] = route
            if pmus or page.get("cursor") == "":
                break
            cursor = page.get("cursor")
            if not isinstance(cursor, str) or not cursor or cursor in seen:
                issues.append(f"observation {source} lacks a usable next cursor")
                break
            seen.add(cursor)
            params["cursor"] = cursor
        return targets, sources, issues

    def _kalshi_rows(self, path: str, params: Mapping, field: str, *, channel: str):
        query = dict(params)
        seen = set()
        while True:
            page, source = self._observed_request(VenueKind.KALSHI, "GET", path, channel=channel, params=query)
            if not isinstance(page, Mapping) or not isinstance(page.get(field), list):
                raise SchemaMismatch(f"missing {field} page")
            yield from ((raw, source) for raw in page[field])
            cursor = page.get("cursor")
            if cursor == "":
                return
            if not isinstance(cursor, str) or not cursor or cursor in seen:
                raise SchemaMismatch(f"incomplete {field} pages")
            seen.add(cursor)
            query["cursor"] = cursor

    def _recover_kalshi_instruction(self, instruction: int) -> OrderSubmission:
        venue = VenueKind.KALSHI
        ledger = self.execution_ledger
        with ledger.transaction():
            self._apply_captured_order_responses(venue, instruction)
            sub = ledger.recovered_submission(instruction)
            request, attempted = ledger.conn.execute(
                "SELECT request_json,dispatch_started FROM orders WHERE instruction_id=?", (instruction,),
            ).fetchone()
        if not attempted or sub.outcome in (SubmissionOutcome.NOT_SENT, SubmissionOutcome.REJECTED):
            return sub
        wire = json.loads(request)
        try:
            if sub.order_id is None:
                params = {"ticker": wire["ticker"], "subaccount": wire["subaccount"]}
                for prefix in ("portfolio", "historical"):
                    for raw, source in self._kalshi_rows(
                        f"/trade-api/v2/{prefix}/orders", params, "orders", channel="find_order",
                    ):
                        if not isinstance(raw, Mapping) or raw.get("client_order_id") != wire["client_order_id"]:
                            continue
                        obs, _ = decode_kalshi_order(raw, channel="find_order")
                        if (obs.instrument_id != wire["ticker"] or obs.requested_qty != Fraction(wire["count"])
                                or raw.get("book_side") != wire["side"]
                                or raw.get("subaccount_number") != wire["subaccount"]
                                or raw.get("exchange_index") != wire["exchange_index"]
                                or _frac(raw.get("yes_price_dollars")) != Fraction(wire["price"])):
                            raise SchemaMismatch("matching client key has different order terms")
                        sub = OrderSubmission(venue, SubmissionOutcome.ACCEPTED, obs.order_id, (obs,))
                        ledger.record_submission_result(instruction, sub, source)
                        break
                    if sub.order_id is not None:
                        break
            if sub.order_id is not None:
                self._recover_kalshi_order(sub.order_id, wire["ticker"], wire, historical=True)
        except (httpx.HTTPError, SchemaMismatch) as exc:
            return replace(ledger.recovered_submission(instruction), reason=str(exc))
        return ledger.recovered_submission(instruction)

    def _recover_kalshi_order(self, oid: str, instrument: str, params: Mapping, *, historical: bool = False) -> None:
        """Poll the original order and its attributable executions."""
        ledger = self.execution_ledger
        venue = VenueKind.KALSHI
        subaccount = {k: v for k, v in params.items() if k == "subaccount"}
        channel = "get_order" if historical else "cancel_read"
        found_current = False
        if not ledger.order_knowledge(venue, oid).state.is_terminal:
            try:
                page, source = self._observed_request(venue, "GET",
                    "/trade-api/v2/portfolio/orders/" + quote(oid, safe=""), channel=channel, params=subaccount)
                raw = page.get("order") if isinstance(page, Mapping) else None
                obs, _ = decode_kalshi_order(raw)
                if obs.order_id != oid or obs.instrument_id != instrument:
                    raise SchemaMismatch("order lookup returned different order or instrument")
                if historical and raw.get("client_order_id") != params["client_order_id"]:
                    raise SchemaMismatch("order lookup returned a different client key")
                ledger.record_order_observation(obs, obs_id=source)
                found_current = True
                if obs.state is OrderLifecycleState.WORKING and obs.cum_qty == 0 and historical:
                    return
            except (httpx.HTTPError, SchemaMismatch):
                if historical:
                    try:
                        for raw, source in self._kalshi_rows("/trade-api/v2/historical/orders",
                                {**subaccount, "ticker": instrument}, "orders", channel=channel):
                            if isinstance(raw, Mapping) and raw.get("order_id") == oid:
                                obs, _ = decode_kalshi_order(raw)
                                if obs.instrument_id == instrument and raw.get("client_order_id") == params["client_order_id"]:
                                    ledger.record_order_observation(obs, obs_id=source)
                                    break
                    except (httpx.HTTPError, SchemaMismatch):
                        pass  # Independently attributable fill pages can still establish executions.
        if not ledger.unsettled_order_ids(venue, order_id=oid):
            return
        lanes = [("portfolio", {**subaccount, "order_id": oid})]
        if historical:
            lanes.append(("historical", {**subaccount, "ticker": instrument}))
        for prefix, query in lanes:
            malformed = False
            for raw, source in self._kalshi_rows(f"/trade-api/v2/{prefix}/fills", query, "fills", channel=channel):
                if prefix == "historical" and isinstance(raw, Mapping) and raw.get("order_id") != oid:
                    continue
                try:
                    fill = decode_kalshi_fill(raw)
                    if (fill.order_id != oid or fill.instrument_id != instrument
                            or (historical and (fill.exchange_index != params["exchange_index"]
                                or raw.get("subaccount_number") != params["subaccount"]
                                or (fill.yes_qty > 0) != (params["side"] == "bid")))):
                        raise SchemaMismatch("fill lookup returned different order terms")
                    ledger.ingest_fill(fill, obs_id=source)
                except SchemaMismatch:
                    malformed = True
            if malformed:
                raise SchemaMismatch("one or more fill records could not be attributed")
            knowledge = ledger.order_knowledge(venue, oid)
            if (found_current and not knowledge.unbacked_fill_qty) or (
                knowledge.state.is_terminal and not ledger.unsettled_order_ids(venue, order_id=oid)
            ):
                break

    def _cancel_orders(self, venues: Sequence[VenueKind], authorization_id: str, *,
                       target: tuple[str, str, int | None] | None = None) -> dict[str, Any]:
        """Freeze all venue selections together. Only the committed decision can reach dispatch."""
        if any(v not in (VenueKind.PMUS, VenueKind.KALSHI) for v in venues):
            raise PermissionError("unsupported cancellation venue")
        ledger = self.execution_ledger
        scope = {"venues": [v.value for v in venues], "target": list(target) if target else None}
        key = json.dumps(["cancel", authorization_id])

        def decision():
            return ledger.conn.execute("SELECT decision_id,action_json,state_json FROM decisions WHERE authorization_key=?", (key,)).fetchone()

        parent = decision()
        if parent is None:
            targets = {}
            sources = {}
            errors = {}
            for v in venues:
                if target:
                    oid, instrument, subaccount = target
                    targets[v] = {oid: (instrument, subaccount)}
                    continue
                targets[v], sources[v.value], issues = self._open_cancellation_targets(v)
                if issues:
                    errors[v.value] = "; ".join(issues)
            with ledger.transaction():
                parent = decision()
                if parent is None:
                    did = ledger.record_decision(policy="cancel_orders", authorization_key=key, commit_sha="",
                        action=scope, state={"observations": sources, "selection_errors": errors})
                    for v, orders in targets.items():
                        for oid, (instrument, subaccount) in sorted(orders.items()):
                            encoded = quote(oid, safe="")
                            if v is VenueKind.PMUS:
                                method, path, wire = "POST", f"/v1/order/{encoded}/cancel", {"marketSlug": instrument}
                            else:
                                method, path = "DELETE", f"/trade-api/v2/portfolio/events/orders/{encoded}"
                                wire = {"market_ticker": instrument}
                                if subaccount is not None:
                                    wire["subaccount"] = subaccount
                            ledger.record_instruction(venue=v, decision_id=did, slot=json.dumps([v.value, oid]),
                                                      target_order_id=oid, method=method, path=path, payload=wire)
                    parent = decision()
        did, action, state = parent
        if json.loads(action) != scope:
            raise ValueError("authorization already binds a different cancellation scope")
        errors = json.loads(state)["selection_errors"]
        # A slow order lookup or trade-history page must not delay a different authorized cancellation.
        attempts = {v: self._dispatch_cancellations(v, did) for v in venues}
        result = {}
        for v, orders in attempts.items():
            result[v.value] = {"decision_id": did, "orders": self._reconcile_cancellations(v, orders)}
            if v.value in errors:
                result[v.value]["selection_error"] = errors[v.value]
        return result

    def _dispatch_cancellations(self, venue: VenueKind, did: int) -> list:
        ledger = self.execution_ledger
        rows = ledger.conn.execute("""SELECT instruction_id,target_order_id,method,path,request_json
                    FROM instructions WHERE decision_id=? AND venue=? ORDER BY instruction_id""", (did, venue.value)).fetchall()
        results = []
        for iid, oid, method, path, raw in rows:
            wire = json.loads(raw)
            pmus = venue is VenueKind.PMUS
            instrument = wire["marketSlug" if pmus else "market_ticker"]
            result = {"order_id": oid, "instruction_id": iid}
            try:
                dispatched, = ledger.conn.execute("SELECT dispatch_started FROM instructions WHERE instruction_id=?", (iid,)).fetchone()
                claimed = False
                if not dispatched and not ledger.order_knowledge(venue, oid).state.is_terminal:
                    if pmus:
                        self._refresh_quote_barriers(instrument)
                    with ledger.transaction():
                        if pmus:
                            self._check_live_constituent_action("cancel", instrument)
                        else:
                            self.compliance.check_order_action_allowed(action="cancel", instrument_id=instrument)
                        if not ledger.order_knowledge(venue, oid).state.is_terminal:
                            claimed = ledger.claim_dispatch(iid)
                if claimed:
                    self._observed_request(venue, method, path, channel="cancel_response", params=None if pmus else wire,
                                           body=wire if pmus else None, instruction_id=iid)
            except (httpx.HTTPError, SchemaMismatch, Rule53nComplianceViolation) as exc:
                result["reason"] = str(exc)
            results.append((wire, result))
        return results

    def _reconcile_cancellations(self, venue: VenueKind, attempts: Sequence) -> list[dict]:
        ledger = self.execution_ledger
        results = []
        for wire, result in attempts:
            oid = result["order_id"]
            try:
                if venue is VenueKind.PMUS:
                    self.recover_pmus_orders(order_id=oid)
                else:
                    self._recover_kalshi_order(oid, wire["market_ticker"], wire)
            except (httpx.HTTPError, SchemaMismatch) as exc:
                result["recovery_error"] = str(exc)
            knowledge = ledger.order_knowledge(venue, oid)
            lo, hi = knowledge.fill_interval
            result.update(state=knowledge.state.value, filled_min=str(lo), filled_max=None if hi is None else str(hi),
                          unitemized_fill=str(knowledge.unbacked_fill_qty),
                          order_reconciled=not ledger.unsettled_order_ids(venue, order_id=oid))
            results.append(result)
        return results

    def resume_authorized_cancellations(self, *, dry_run: bool = True) -> None:
        """Resume the frozen instructions of interrupted operator decisions before the next controller cycle."""
        if dry_run or not self._armed:
            return
        ledger = self.execution_ledger
        rows = ledger.conn.execute("""SELECT i.decision_id,i.venue,i.target_order_id FROM instructions i
            JOIN decisions d USING(decision_id) WHERE d.policy='cancel_orders' AND i.dispatch_started=0""").fetchall()
        pending = {(did, VenueKind(v)) for did, v, oid in rows if self.creds and getattr(self.creds, v)
                   and not ledger.order_knowledge(VenueKind(v), oid).state.is_terminal}
        for did, venue in sorted(pending, key=lambda item: (item[0], item[1].value)):
            self._dispatch_cancellations(venue, did)

    def cancel_all_open_orders(self, *, dry_run: bool = True, authorization_id: str | None = None) -> dict[str, Any]:
        """Cancel the open orders selected for one operator decision at each venue."""
        res = {"dry_run": dry_run or not self._armed, "pmus": "skipped", "kalshi": "skipped"}
        if res["dry_run"]:
            return res
        if not authorization_id:
            raise ValueError("live cancellation requires the operator decision identity")
        venues = [v for v in (VenueKind.PMUS, VenueKind.KALSHI) if self.creds and getattr(self.creds, v.value)]
        res.update(self._cancel_orders(venues, authorization_id))
        return res

    # ------------------------------------------------------------------ #
    # Priority Track 1: Covered-Liability RFQ Quoting + Last-Look Confirm
    # ------------------------------------------------------------------ #

    def execute_covered_rfq_plan(
        self,
        plan: CoveredRFQQuotePlan,
        *,
        constituent_leg_ids: Sequence[str],
        rfq_seen_at_ms: int,
        now_ms: int | None = None,
        is_accelerated: bool = False,
        authorization_id: str | None = None,
        dry_run: bool = True,
        entailment_graph: EntailmentCoverGraph | None = None,
    ) -> PolicyExecutionReceipt:
        """Quote a 2..50 leg customer RFQ strictly backed by pre-existing owned inventory."""
        now = now_ms if now_ms is not None else int(time.time() * 1000)
        pol = plan.policy
        if pol is None:
            rec = PolicyExecutionReceipt(
                policy_id=f"covered_rfq:{plan.rfq_id}",
                strategy_family="covered_liability_rfq",
                accepted=False,
                dry_run=dry_run or not self._armed,
                status="rejected",
                order_ids=(),
                submitted_payloads=(),
                expected_settlement_floor_usd=0.0,
                realized_or_simulated_pnl_usd=0.0,
                upfront_fees_usd=0.0,
                buying_power_used_usd=0.0,
                block_reason="no_policy_generated",
            )
            self.receipts.append(rec)
            return rec

        ok, reason = self.validate_funded_policy(pol, now_ms=now)
        if ok:
            leg = pol.order_legs[0]
            if (len(pol.order_legs) != 1 or leg.venue is not VenueKind.PMUS or leg.side != "rfq_two_sided_quote"
                    or leg.instrument_id != plan.combo_symbol or leg.quantity != _frac(plan.requested_qty_contracts)
                    or leg.maker_bid_price != _frac(plan.maker_bid_price) or leg.maker_ask_price != _frac(plan.maker_ask_price)):
                ok, reason = False, "rfq_request_does_not_match_funded_quote"
        strip = pol.diagnostics.get("retained_payout_strip")
        if ok and strip is not None and plan.requested_qty_contracts is not None:
            parent_legs, retained_qty = strip
            add_shorts: list[tuple[Sequence[tuple[str, str]], float]] = [(parent_legs, float(retained_qty))]
            rem_q = float(plan.requested_qty_contracts) - float(retained_qty)
            if rem_q > 1e-12:
                add_shorts.append((plan.constituent_signed_legs, rem_q))
            ok = can_portfolio_support_joint_actions(
                owned_inventory=self.owned_inventory,
                committed_obligations=self.all_committed_obligations(),
                additional_short_combos=add_shorts,
                entailment_graph=entailment_graph,
            )
            if not ok:
                reason = "retained_payout_strip_unfunded"
        if not ok:
            rec = PolicyExecutionReceipt(
                policy_id=pol.policy_id,
                strategy_family=pol.strategy_family,
                accepted=False,
                dry_run=dry_run or not self._armed,
                status="blocked",
                order_ids=(),
                submitted_payloads=(),
                expected_settlement_floor_usd=pol.settlement_floor_usd,
                realized_or_simulated_pnl_usd=0.0,
                upfront_fees_usd=0.0,
                buying_power_used_usd=0.0,
                block_reason=reason,
            )
            self.receipts.append(rec)
            return rec

        assert plan.maker_ask_price is not None and plan.maker_bid_price is not None and plan.requested_qty_contracts is not None
        # Validate hard Rule 5.3(n)(ii) & (vii) compliance + EXACT residual cover capacity BEFORE submitting!
        signed_legs = plan.constituent_signed_legs or tuple((mid, "SIDE_BUY") for mid in constituent_leg_ids)
        self.compliance.validate_two_sided_rfq_quote(
            rfq_id=plan.rfq_id,
            rfq_seen_at_ms=rfq_seen_at_ms,
            buy_price_requester=plan.maker_ask_price,
            sell_price_requester=plan.maker_bid_price,
            quantity_contracts=plan.requested_qty_contracts,
            cover_lots=pol.existing_lots,
            free_buying_power_usd=self.free_bp_by_venue.get(VenueKind.PMUS, 0.0),
            required_buying_power_usd=pol.incremental_buying_power_usd,
            owned_inventory=self.owned_inventory,
            target_combo_legs=signed_legs,
            entailment_graph=entailment_graph,
            extra_committed_obligations=self.resting_exit_obligations(),
        )

        abstention = self._quote_probe_assignment(pol, authorization_id, paper=dry_run or not self._armed, now_ms=now)
        if abstention is not None:
            return abstention
        payload, quote_id, err, instruction = self._submit_pmus_rfq_quote(
            constituents=tuple(set(constituent_leg_ids) | {mid for mid, _ in signed_legs}),
            authorization_id=authorization_id or pol.policy_id,
            rfq_id=plan.rfq_id,
            our_ask_for_requester_buy=pol.order_legs[0].maker_ask_price,
            our_bid_for_requester_sell=pol.order_legs[0].maker_bid_price,
            dry_run=dry_run,
        )
        if err is not None or not quote_id:
            rec = PolicyExecutionReceipt(
                policy_id=pol.policy_id,
                strategy_family=pol.strategy_family,
                accepted=True if quote_id else (None if instruction is not None else False),
                dry_run=dry_run or not self._armed,
                status=("rfq_quote_recovered" if quote_id else "awaiting_quote_evidence") if instruction is not None else "blocked",
                order_ids=(quote_id,) if quote_id else (),
                submitted_payloads=(payload,) if instruction is not None else (),
                expected_settlement_floor_usd=pol.settlement_floor_usd,
                realized_or_simulated_pnl_usd=None if instruction is not None else 0.0,
                upfront_fees_usd=None if instruction is not None else 0.0,
                buying_power_used_usd=None if instruction is not None else 0.0,
                pending_instruction_id=instruction if not quote_id else None,
                block_reason=err or "missing_quote_id",
            )
            self.receipts.append(rec)
            return rec

        # Activate hard Rule 5.3(n)(vii) information barrier across ALL constituent legs!
        cover_ids = frozenset(
            (l.lot_id or f"{l.venue.value}:{l.instrument_id}") for l in pol.existing_lots
        )
        if signed_legs:
            self.known_combo_legs_by_symbol[plan.combo_symbol] = signed_legs
        self.compliance.register_quoted_rfq(
            ActiveRFQQuoteState(
                rfq_id=plan.rfq_id,
                quote_id=quote_id,
                combo_symbol=plan.combo_symbol,
                constituent_leg_ids=frozenset(constituent_leg_ids),
                cover_lot_ids=cover_ids,
                rfq_seen_at_ms=rfq_seen_at_ms,
                quoted_at_ms=now,
                buy_price_requester=plan.maker_ask_price,
                sell_price_requester=plan.maker_bid_price,
                quantity_contracts=plan.requested_qty_contracts,
                is_accelerated=is_accelerated,
                combo_signed_legs=signed_legs,
                retained_payout_strip=pol.diagnostics.get("retained_payout_strip"),
                wire_instruction_id=instruction,
            )
        )

        rec = PolicyExecutionReceipt(
            policy_id=pol.policy_id,
            strategy_family=pol.strategy_family,
            accepted=True,
            dry_run=dry_run or not self._armed,
            status="rfq_quoted_awaiting_requester",
            order_ids=(quote_id,),
            submitted_payloads=(payload,),
            expected_settlement_floor_usd=pol.settlement_floor_usd,
            realized_or_simulated_pnl_usd=0.0,  # Cash P&L booked ONLY after requester accepts, confirms & executes!
            upfront_fees_usd=pol.total_upfront_fee_usd,
            buying_power_used_usd=pol.incremental_buying_power_usd,
            carried_residual_note=plan.residual_payoff_formula,
        )
        self.receipts.append(rec)
        return rec

    def handle_rfq_acceptance_last_look(
        self,
        *,
        quote_id: str,
        accepted_at_ms: int,
        now_ms: int,
        confirm_by_ms: int | None = None,
        dry_run: bool = True,
        entailment_graph: EntailmentCoverGraph | None = None,
    ) -> tuple[bool, str]:
        """Execute Rule 5.3(n)(iii)-(iv) last-look verification & `PUT .../confirm`."""
        self.compliance.on_requester_acceptance(quote_id, accepted_at_ms=accepted_at_ms, confirm_by_ms=confirm_by_ms)
        ok, reason = self.compliance.can_confirm_last_look(
            quote_id,
            now_ms=now_ms,
            current_owned_lots=self.owned_inventory,
            entailment_graph=entailment_graph,
            extra_committed_obligations=self.resting_exit_obligations(),
        )
        if not ok:
            return False, reason
        st = self.compliance.quotes[quote_id]
        conf_ok, conf_err = self._confirm_pmus_rfq_quote(
            rfq_id=st.rfq_id,
            quote_id=quote_id,
            dry_run=dry_run,
        )
        if not conf_ok:
            if st.wire_instruction_id is None:
                self.compliance.mark_terminal(quote_id, RFQQuoteLifecycleState.DECLINED)
            return False, conf_err or "confirm_failed"
        self.compliance.mark_confirmed_crossing_timer(quote_id, confirmed_at_ms=now_ms)
        return True, "confirmed_crossing_timer_active"

    def finalize_rfq_trade_execution(
        self,
        *,
        quote_id: str,
        executed_at_ms: int,
        execution_price: float,
        combo_fee_usd: float,
        cover_unit_cost_usd: float,
        requester_side: str = "buy",  # "buy" -> requester bought (we SOLD combo); "sell" -> requester sold (we BOUGHT combo)
        is_paper_simulation: bool = True,
    ) -> InventoryLot:
        """Transition RFQ state to EXECUTED (releasing Rule 5.3(n)(vii) barrier), decrement BP, and record OPEN locked position.

        Under gross collateral, cash stays locked until settlement/exit — NEVER booked prematurely as
        realized cash until `scoreboard.settle_open_position(...)`!
        """
        if not is_paper_simulation:
            raise ValueError("Native RFQ fills require attributed account order and fill evidence")
        if requester_side not in ("buy", "sell"):
            raise ValueError(f"requester_side must be 'buy' or 'sell', got {requester_side!r}")
        st = self.compliance.mark_terminal(quote_id, RFQQuoteLifecycleState.EXECUTED)
        q = st.quantity_contracts
        if requester_side == "buy":
            # Requester BOUGHT -> we SOLD combo (`net_qty = -q`) covered by pre-existing `X_S`!
            floor_net = q * (execution_price - cover_unit_cost_usd) - combo_fee_usd
            bp = q * (1.0 - execution_price) + combo_fee_usd
            signed_q = -Fraction(q).limit_denominator(10_000)
            lot_prefix = "short_combo"
        else:
            # Requester SOLD -> we BOUGHT combo (`net_qty = +q`) at our bounded bid!
            floor_net = -(q * execution_price + combo_fee_usd)
            bp = q * execution_price + combo_fee_usd
            signed_q = Fraction(q).limit_denominator(10_000)
            lot_prefix = "long_combo"

        self.free_bp_by_venue[VenueKind.PMUS] = max(0.0, self.free_bp_by_venue.get(VenueKind.PMUS, 0.0) - bp)
        if is_paper_simulation or not self._armed:
            self._auto_cancel_unfunded_pmus_resting_orders()
        self.scoreboard.record_open_locked_position(
            position_id=f"{lot_prefix}:{quote_id}",
            policy_id=f"covered_rfq:{st.rfq_id}",
            strategy_family="covered_liability_rfq",
            guaranteed_floor_pnl_usd=floor_net,
            upfront_fee_usd=combo_fee_usd,
            buying_power_locked_usd=bp,
            opened_at_ms=executed_at_ms,
            is_paper_simulation=is_paper_simulation,
            note=f"requester_{requester_side}_filled_combo_locked_until_settlement",
        )
        if st.combo_signed_legs:
            self.known_combo_legs_by_symbol[st.combo_symbol] = st.combo_signed_legs
        combo_lot = InventoryLot(
            venue=VenueKind.PMUS,
            instrument_id=st.combo_symbol,
            net_qty=signed_q,
            avg_entry_price=Fraction(execution_price).limit_denominator(10_000),
            is_combo=True,
            combo_legs=st.combo_signed_legs,
            lot_id=f"{lot_prefix}:{quote_id}",
            acquired_at_ms=executed_at_ms,
        )
        self.owned_inventory.append(combo_lot)
        return combo_lot

    # ------------------------------------------------------------------ #
    # Priority Track 2: Variable-Quantity Fractional L2 Sub-Baskets & Lot Continuation
    # ------------------------------------------------------------------ #

    def _cold_start_execution_order(self, policy: FundedPolicy) -> PrefixUnwindOrder:
        """Value the incomplete prefixes when fill and future exit liquidity are uncalibrated."""
        legs = policy.order_legs
        settlements = policy.partial_fill_plan.prefix_acquired_payouts_by_world
        if not settlements:
            sides = {}
            keys = [(leg.venue, leg.instrument_id) for leg in legs]
            for key, leg in zip(keys, legs):
                sides.setdefault(key, set()).add(leg.side)
            shared = tuple(key for key, directions in sides.items() if len(directions) > 1)
            rows = []
            for payoff in product((Fraction(0), Fraction(1)), repeat=len(shared)):
                joint = dict(zip(shared, payoff))
                rows.append(tuple(
                    (joint[key] if leg.side == "buy_yes" else 1 - joint[key]) if key in joint else Fraction(0)
                    for key, leg in zip(keys, legs)
                ))
            settlements = tuple(rows)
        purchase_costs = tuple(leg.limit_price if leg.side == "buy_yes" else 1 - leg.limit_price for leg in legs)
        fees = tuple(max(leg.upfront_fee_usd,
                         PMUS_EMPIRICAL_FEES.fee_reserve(leg.quantity, leg.limit_price, leg.side, leg.post_only, leg.is_combo)
                         if leg.venue is VenueKind.PMUS else KALSHI_EMPIRICAL_FEES.fee_reserve(
                             leg.quantity, leg.limit_price, leg.side, leg.post_only))
                     for leg in legs)
        full_losses = []
        first_miss_losses = []
        for world in settlements:
            per_unit = tuple(cost - payout for cost, payout in zip(purchase_costs, world, strict=True))
            full_losses.append(tuple(leg.quantity * loss + fee for leg, loss, fee in zip(legs, per_unit, fees)))
            first_miss_losses.append(tuple(
                max(Fraction(0), fee + loss * (
                    leg.quantity - leg.min_trade_qty if loss >= 0 else leg.min_trade_qty
                )) if leg.quantity > leg.min_trade_qty else Fraction(0)
                for leg, loss, fee in zip(legs, per_unit, fees)
            ))
        return minimax_prefix_unwind_order(full_losses, first_miss_losses)

    def _paper_basket_receipt(self, authorization_key: str) -> PolicyExecutionReceipt | None:
        row = self.execution_ledger.conn.execute(
            "SELECT action_json FROM decisions WHERE authorization_key=? AND arm='paper'", (authorization_key,),
        ).fetchone()
        if row is None:
            return None
        receipt = json.loads(row[0])["receipt"]
        receipt["order_ids"] = tuple(receipt["order_ids"])
        receipt["submitted_payloads"] = tuple(receipt["submitted_payloads"])
        receipt["disputed_fee_amounts_usd"] = tuple(receipt["disputed_fee_amounts_usd"])
        return PolicyExecutionReceipt(**receipt)

    def _commit_paper_basket(
        self, *, policy: FundedPolicy, authorization_key: str, receipt: PolicyExecutionReceipt,
        attempts: Sequence[tuple[int, dict[str, Any], Fraction, Fraction, Fraction]],
        at_ms: int, context: Mapping[str, Any], alternatives: Sequence[Mapping[str, Any]],
    ) -> tuple[PolicyExecutionReceipt, bool]:
        """Commit the hypothesis and its simulated order facts to the ledger's paper book."""
        ledger = self.execution_ledger
        with ledger.transaction():
            prior = self._paper_basket_receipt(authorization_key)
            if prior is not None:
                return prior, False
            ids, wires = [], []
            for index, wire, *_ in attempts:
                identity = "paper-" + sha256_canonical((authorization_key, index))[:32]
                ids.append(identity)
                wires.append({**wire, "client_order_id": identity} if "client_order_id" in wire else wire)
            receipt = replace(receipt, order_ids=tuple(ids), submitted_payloads=tuple(wires))
            decision = ledger.record_decision(
                policy=policy.policy_id, commit_sha=str(context.get("git_sha", "")), arm="paper",
                action={"policy": asdict(policy), "leg_sequence": [i for i, *_ in attempts], "receipt": asdict(receipt)},
                state={**context, "free_bp_by_venue": {v.value: str(amount) for v, amount in self.free_bp_by_venue.items()},
                       "owned_inventory": [asdict(lot) for lot in self.owned_inventory]},
                alternatives=alternatives, ts_ms=at_ms, authorization_key=authorization_key,
            )
            for identity, wire, (index, _, qty, price, fee) in zip(ids, wires, attempts, strict=True):
                leg = policy.order_legs[index]
                tif = "gtc" if leg.post_only else "ioc"
                route = "/v2/orders" if leg.venue is VenueKind.PMUS else "/trade-api/v2/portfolio/events/orders"
                instruction = ledger.record_order_intent(
                    venue=leg.venue, decision_id=decision, client_key=identity, instruction_slot=f"leg:{index}",
                    path=route, payload=wire, instrument_id=leg.instrument_id, side=leg.side,
                    limit_price=leg.limit_price, requested_qty=leg.quantity, time_in_force=tif,
                    post_only=leg.post_only, book="paper", fee_reserve_usd=leg.upfront_fee_usd,
                    submitted_at_ms=at_ms,
                )
                fills = (Fill(
                    leg.venue, identity, identity + ":fill", leg.instrument_id,
                    qty if leg.side == "buy_yes" else -qty, price, frozenset({FeeAssertion(fee, None)}),
                    not leg.post_only, None, book="paper",
                ),) if qty else ()
                state = (OrderLifecycleState.FILLED if qty == leg.quantity else
                         OrderLifecycleState.WORKING if leg.post_only else OrderLifecycleState.EXPIRED)
                leaves = leg.quantity - qty if state is OrderLifecycleState.WORKING else Fraction(0)
                observed = OrderObservation(
                    leg.venue, identity, state, leg.quantity, qty, leaves, price if qty else None, None,
                    None, "paper", instrument_id=leg.instrument_id,
                )
                obs_id = ledger.record_observation(
                    leg.venue, "paper_order", {"order_id": identity, "filled_qty": str(qty), "state": state.value},
                    recv_ts_ms=at_ms, request={"instruction_id": instruction, "decision_id": decision},
                )
                ledger.record_submission_result(instruction, OrderSubmission(
                    leg.venue, SubmissionOutcome.ACCEPTED, identity, (observed,), fills, instruction_id=instruction,
                ), obs_id)
            return receipt, True

    def execute_subbasket_or_structural_policy(
        self,
        policy: FundedPolicy,
        *,
        authorization_id: str | None = None,
        dry_run: bool = True,
        simulated_leg_fill_mask: Sequence[bool] | None = None,
        current_books_by_instrument: Mapping[tuple[VenueKind, str], OrderBookLadder] | None = None,
        decision_context: Mapping[str, Any] | None = None,
        available_alternatives: Sequence[Mapping[str, Any]] = (),
        max_unwind_slippage_usd_per_contract: float = 0.05,
        now_ms: int | None = None,
    ) -> PolicyExecutionReceipt:
        """Execute the funded leg sequence, retaining its dispatch order across recovery.

        - On partial miss: evaluates Pillar 7 `evaluate_lot_continuation_actions` against real opposite-side
          L2 books with an explicit slippage cap (NEVER sending blind `$0.01`/`$0.99` market sweeps!),
          logs price slippage strictly separately from `upfront_fee_usd` (ZERO fee double-counting!),
          and persists any un-unwound residual lot into `self.owned_inventory`.
        - On full fill: records open locked position (`open_locked_floor_pnl_usd` + `open_locked_bp_usd`)
          rather than prematurely booking unrealized settlement profit as cash!
        """
        is_sim = dry_run or not self._armed
        paper_key = json.dumps(["paper_basket", authorization_id]) if is_sim and authorization_id is not None else None
        if paper_key is not None:
            previous = self._paper_basket_receipt(paper_key)
            if previous is not None:
                return previous
        ok, reason = self.validate_funded_policy(policy, now_ms=now_ms)
        if not ok:
            return self._blocked_order_policy(policy, authorization_id, is_sim, reason)

        abstention = self._quote_probe_assignment(policy, authorization_id, paper=is_sim, now_ms=now_ms)
        if abstention is not None:
            return abstention
        ordered_indices = None
        if not is_sim:
            for venue in dict.fromkeys(leg.venue for leg in policy.order_legs):
                key = _order_authorization_key(venue, policy.policy_id, authorization_id)
                previous = self.execution_ledger.decision_instruction(key, "leg:0")
                if previous is not None:
                    sequence = json.loads(previous["action_json"]).get("sequence")
                    if sequence is not None and sorted(sequence) == list(range(len(policy.order_legs))):
                        ordered_indices = sequence
                        break
        if ordered_indices is None:
            ordered_indices = self._cold_start_execution_order(policy).leg_indices

        order_ids: list[str] = []
        payloads: list[dict[str, Any]] = []
        # Exact actual fills: `(orig_leg, actual_filled_qty, actual_avg_px, actual_fee_usd)`
        filled_legs: list[tuple[ConcreteOrderLeg, Fraction, Fraction, Fraction, int | None]] = []
        total_fees = 0.0
        total_bp = 0.0
        missed = False
        paper_attempts: list[tuple[int, dict[str, Any], Fraction, Fraction, Fraction]] = []

        for step_idx, leg_idx in enumerate(ordered_indices):
            leg = policy.order_legs[leg_idx]
            force_miss = (
                is_sim
                and simulated_leg_fill_mask is not None
                and leg_idx < len(simulated_leg_fill_mask)
                and not simulated_leg_fill_mask[leg_idx]
            )
            tif = "gtc" if leg.post_only else "ioc"
            if leg.venue is VenueKind.PMUS:
                payload, parsed = self._submit_pmus_v2_order(
                    leg, time_in_force=tif, dry_run=dry_run, policy_id=policy.policy_id, authorization_id=authorization_id,
                    policy=policy, leg_index=leg_idx, sequence=ordered_indices,
                    max_unwind_slippage_usd_per_contract=max_unwind_slippage_usd_per_contract,
                )
            elif leg.venue is VenueKind.KALSHI:
                payload, parsed = self._submit_kalshi_v2_order(
                    leg, time_in_force=tif, dry_run=dry_run, policy_id=policy.policy_id,
                    authorization_id=authorization_id, policy=policy, leg_index=leg_idx, sequence=ordered_indices,
                )
            else:
                missed = True
                break
            if isinstance(parsed, OrderSubmission) and parsed.outcome is SubmissionOutcome.NOT_SENT and filled_legs:
                missed = True
                break  # execute the authorized contingency for the legs already filled
            deferred = self._order_receipt_if_deferred(parsed, payload, policy_id=policy.policy_id,
                family=policy.strategy_family, floor=policy.settlement_floor_usd,
                previous_ids=order_ids, previous_payloads=payloads,
                continue_recovered_prefix=(step_idx + 1 < len(ordered_indices) and isinstance(parsed, OrderSubmission)
                                           and parsed.state is OrderLifecycleState.FILLED and parsed.confirmed_filled_qty == leg.quantity))
            if deferred is not None:
                return deferred
            payloads.append(payload)
            if parsed.order_id:
                order_ids.append(parsed.order_id)

            state = parsed.state if isinstance(parsed, OrderSubmission) else parsed.lifecycle_state
            actual_q, actual_px, actual_fee = _booking_amounts(parsed, leg)
            if force_miss:
                actual_q = actual_fee = Fraction(0)
            if paper_key is not None:
                paper_attempts.append((leg_idx, payload, actual_q, actual_px, actual_fee))
            if actual_q > 0:
                filled_legs.append((leg, actual_q, actual_px, actual_fee, parsed.instruction_id if isinstance(parsed, OrderSubmission) else None))
                total_fees += float(actual_fee)
                unit_bp = actual_px if leg.side == "buy_yes" else (Fraction(1) - actual_px)
                total_bp += float(actual_q * unit_bp + actual_fee)

            # ANY incomplete fill (`actual_q < leg.quantity`, PARTIALLY_FILLED, EXPIRED with partial fill,
            # REJECTED, UNKNOWN) aborts immediately so subsequent legs NEVER fire full size against a partial leg!
            if (
                force_miss
                or state not in (OrderLifecycleState.FILLED, OrderLifecycleState.WORKING)
                or (not leg.post_only and actual_q < leg.quantity)
            ):
                if isinstance(parsed, OrderSubmission) and parsed.instruction_id is not None:
                    self.execution_ledger.release_unsent_siblings(parsed.instruction_id)
                missed = True
                break

        now_ts = now_ms if now_ms is not None else int(time.time() * 1000)
        cash_adjustment = Fraction(0)
        for leg, q_f, px_f, fee_f, _ in filled_legs:
            reference = leg.planned_average_price if leg.planned_average_price is not None else leg.limit_price
            sign = 1 if leg.side == "sell_yes" else -1
            cash_adjustment += sign * q_f * (px_f - reference) + leg.upfront_fee_usd - fee_f
        filled_floor = policy.settlement_floor_usd + float(cash_adjustment)
        paper_receipt = None
        if paper_key is not None:
            paper_receipt, committed = self._commit_paper_basket(
                policy=policy, authorization_key=paper_key, attempts=paper_attempts, at_ms=now_ts,
                context=decision_context or {}, alternatives=available_alternatives,
                receipt=PolicyExecutionReceipt(
                    policy_id=policy.policy_id, strategy_family=policy.strategy_family, accepted=not missed, dry_run=True,
                    status="aborted_partial_fill" if missed else "completed_full_basket_open_locked",
                    order_ids=(), submitted_payloads=(), upfront_fees_usd=total_fees, buying_power_used_usd=total_bp,
                    expected_settlement_floor_usd=policy.settlement_floor_usd if missed else filled_floor,
                    realized_or_simulated_pnl_usd=-total_fees if missed else 0.0,
                    block_reason="partial_fill_contingency_triggered" if missed else None,
                ),
            )
            if not committed:
                return paper_receipt
        books_map = current_books_by_instrument or {}
        if missed:
            # Reconcile EVERY actually filled contract (`actual_q > 0`), price unwinds strictly via
            # Pillar 7 `evaluate_lot_continuation_actions` + slippage-capped real L2 quotes (NEVER blind $0.01/$0.99!),
            # and keep `realized_price_slippage_loss` strictly disjoint from `total_fees` (ZERO double-counting!).
            realized_price_slippage_loss = 0.0
            for leg, actual_q, actual_px, actual_fee, original_instruction in filled_legs:
                unit_bp = actual_px if leg.side == "buy_yes" else (Fraction(1) - actual_px)
                leg_bp = float(actual_q * unit_bp + actual_fee)
                self.free_bp_by_venue[leg.venue] = max(0.0, self.free_bp_by_venue.get(leg.venue, 0.0) - leg_bp)

                residual_q = actual_q
                if not is_sim:
                    unwind_side = "sell_yes" if leg.side == "buy_yes" else "buy_yes"
                    bk = books_map.get((leg.venue, leg.instrument_id))
                    temp_lot = InventoryLot(
                        venue=leg.venue,
                        instrument_id=leg.instrument_id,
                        net_qty=(actual_q if leg.side == "buy_yes" else -actual_q),
                        avg_entry_price=actual_px,
                        is_combo=leg.is_combo,
                        lot_id=f"partial_unhedged:{policy.policy_id}:{leg.venue.value}:{leg.instrument_id}",
                        acquired_at_ms=now_ts,
                    )
                    cont_opts = evaluate_lot_continuation_actions(
                        temp_lot,
                        bk,
                        fair_prob_estimate=float(actual_px),
                        hours_to_settlement=24.0,
                    )
                    cross_opt = next((o for o in cont_opts if o.action is LotActionKind.CROSS_EXIT and o.limit_price is not None), None)
                    unwind_px: Fraction | None = None
                    if cross_opt is not None and cross_opt.limit_price is not None:
                        cand_px = Fraction(cross_opt.limit_price).limit_denominator(10_000)
                        unit_slip = float(actual_px - cand_px) if leg.side == "buy_yes" else float(cand_px - actual_px)
                        if unit_slip <= float(max_unwind_slippage_usd_per_contract) + 1e-9:
                            unwind_px = cand_px
                    if unwind_px is not None:
                        unwind_leg = ConcreteOrderLeg(
                            venue=leg.venue,
                            instrument_id=leg.instrument_id,
                            side=unwind_side,
                            quantity=actual_q,
                            limit_price=unwind_px,
                            post_only=False,
                            is_combo=leg.is_combo,
                            min_trade_qty=leg.min_trade_qty,
                        )
                        if leg.venue is VenueKind.PMUS:
                            u_payload, u_parsed = self._submit_pmus_v2_order(
                                unwind_leg, time_in_force="ioc", dry_run=False, policy_id=policy.policy_id, closing=True,
                                authorization_id=authorization_id, policy=policy, unwind_of=original_instruction,
                                sequence=ordered_indices, max_unwind_slippage_usd_per_contract=max_unwind_slippage_usd_per_contract,
                            )
                        else:
                            u_payload, u_parsed = self._submit_kalshi_v2_order(
                                unwind_leg, time_in_force="ioc", dry_run=False, reduce_only=True, closing=True,
                                policy_id=policy.policy_id, authorization_id=authorization_id, policy=policy,
                                unwind_of=original_instruction, sequence=ordered_indices,
                            )
                        if isinstance(u_parsed, OrderSubmission) and u_parsed.outcome is not SubmissionOutcome.NOT_SENT:
                            deferred = self._order_receipt_if_deferred(
                                u_parsed, u_payload, policy_id=policy.policy_id, family=policy.strategy_family,
                                floor=policy.settlement_floor_usd, previous_ids=order_ids, previous_payloads=payloads,
                            )
                            if deferred is not None:
                                return deferred
                        unwind_qty, u_px, unwind_fee = _booking_amounts(u_parsed, unwind_leg)
                        unwound_q = min(actual_q, unwind_qty)
                        if unwound_q > 0:
                            u_fee = float(unwind_fee)
                            if leg.side == "buy_yes":
                                px_loss = float(unwound_q * (actual_px - u_px))
                            else:
                                px_loss = float(unwound_q * (u_px - actual_px))
                            # Strictly price slippage ONLY here; `u_fee` goes ONCE into `total_fees`!
                            realized_price_slippage_loss += px_loss
                            total_fees += u_fee
                            released_bp = max(0.0, float(unwound_q * unit_bp) - px_loss - u_fee)
                            self.free_bp_by_venue[leg.venue] = self.free_bp_by_venue.get(leg.venue, 0.0) + released_bp
                            residual_q = actual_q - unwound_q

                if residual_q > 0:
                    q_signed = residual_q if leg.side == "buy_yes" else -residual_q
                    self.owned_inventory.append(
                        InventoryLot(
                            venue=leg.venue,
                            instrument_id=leg.instrument_id,
                            net_qty=q_signed,
                            avg_entry_price=actual_px,
                            is_combo=leg.is_combo,
                            lot_id=f"partial_unhedged:{policy.policy_id}:{leg.venue.value}:{leg.instrument_id}",
                            acquired_at_ms=now_ts,
                        )
                    )

            self.scoreboard.record_incomplete_partial_fill(
                policy_id=policy.policy_id,
                strategy_family=policy.strategy_family,
                realized_loss_usd=realized_price_slippage_loss,
                upfront_fee_usd=total_fees,
                buying_power_usd=max(total_bp, 1.0),
                hours_exposed=0.01,
                is_paper_simulation=is_sim,
                reason=f"partial_fill_aborted_after_{len(filled_legs)}_of_{len(policy.order_legs)}_legs",
            )
            rec = paper_receipt or PolicyExecutionReceipt(
                policy_id=policy.policy_id,
                strategy_family=policy.strategy_family,
                accepted=False,
                dry_run=is_sim,
                status="aborted_partial_fill",
                order_ids=tuple(order_ids),
                submitted_payloads=tuple(payloads),
                expected_settlement_floor_usd=policy.settlement_floor_usd,
                realized_or_simulated_pnl_usd=-(realized_price_slippage_loss + total_fees),
                upfront_fees_usd=total_fees,
                buying_power_used_usd=total_bp,
                block_reason="partial_fill_contingency_triggered",
            )
            self.receipts.append(rec)
            return rec

        # Full basket filled -> carry exact filled lots, decrement exact BP, and record OPEN LOCKED position!
        for leg, actual_q, actual_px, actual_fee, _ in filled_legs:
            q_signed = actual_q if leg.side == "buy_yes" else -actual_q
            unit_bp = actual_px if leg.side == "buy_yes" else (Fraction(1) - actual_px)
            self.owned_inventory.append(
                InventoryLot(
                    venue=leg.venue,
                    instrument_id=leg.instrument_id,
                    net_qty=q_signed,
                    avg_entry_price=actual_px,
                    is_combo=leg.is_combo,
                    lot_id=f"{policy.policy_id}:{leg.venue.value}:{leg.instrument_id}",
                    acquired_at_ms=now_ts,
                )
            )
            self.free_bp_by_venue[leg.venue] = max(
                0.0,
                self.free_bp_by_venue.get(leg.venue, 0.0) - float(actual_q * unit_bp + actual_fee),
            )

        # Full quantities preserve settlement exposure; actual execution prices & fees shift
        # every settlement world's P&L by the exact signed cash-and-fee difference.
        self.scoreboard.record_open_locked_position(
            position_id=f"basket:{policy.policy_id}:{now_ts}",
            policy_id=policy.policy_id,
            strategy_family=policy.strategy_family,
            guaranteed_floor_pnl_usd=filled_floor,
            upfront_fee_usd=total_fees,
            buying_power_locked_usd=total_bp,
            opened_at_ms=now_ts,
            is_paper_simulation=is_sim,
            note="paper_full_basket_open_locked" if is_sim else "live_full_basket_open_locked",
        )
        rec = paper_receipt or PolicyExecutionReceipt(
            policy_id=policy.policy_id,
            strategy_family=policy.strategy_family,
            accepted=True,
            dry_run=is_sim,
            status="completed_full_basket_open_locked",
            order_ids=tuple(order_ids),
            submitted_payloads=tuple(payloads),
            expected_settlement_floor_usd=filled_floor,
            realized_or_simulated_pnl_usd=0.0,  # Locked until settlement/exit!
            upfront_fees_usd=total_fees,
            buying_power_used_usd=total_bp,
        )
        self.receipts.append(rec)
        return rec

    def execute_lot_continuation_action(
        self,
        lot: InventoryLot,
        option: LotContinuationOption,
        *,
        authorization_id: str | None = None,
        dry_run: bool = True,
        min_trade_qty: Fraction = Fraction(1, 100),
        entailment_graph: EntailmentCoverGraph | None = None,
    ) -> PolicyExecutionReceipt:
        """Execute a dominating disposal/exit continuation action on an existing carried lot."""
        is_sim = dry_run or not self._armed
        if option.action in (LotActionKind.HOLD_TO_SETTLEMENT, LotActionKind.COVER_CUSTOMER_RFQ):
            rec = PolicyExecutionReceipt(
                policy_id=f"lot:{lot.lot_id or lot.instrument_id}:{option.action.value}",
                strategy_family="lot_continuation",
                accepted=True,
                dry_run=is_sim,
                status=f"no_direct_order:{option.action.value}",
                order_ids=(),
                submitted_payloads=(),
                expected_settlement_floor_usd=option.guaranteed_floor_vs_entry_usd,
                realized_or_simulated_pnl_usd=0.0,
                upfront_fees_usd=0.0,
                buying_power_used_usd=0.0,
            )
            self.receipts.append(rec)
            return rec

        if option.limit_price is None:
            raise ValueError(f"LotContinuationOption {option.action} requires limit_price")
        sched = PMUS_EMPIRICAL_FEES if lot.venue is VenueKind.PMUS else KALSHI_EMPIRICAL_FEES

        # Canonical fail-closed parent-exit encumbrance guard (`uncovered_parent_exit_creates_negative_settlement_floor`):
        # NEVER permit disposing more than `free_exitable_qty = max(0, lot_qty - peak_encumbered_qty)`!
        # Includes BOTH active RFQ quotes AND existing resting passive exits (`disjoint_rfq_exit_partition_preserves_coverage`)!
        enc = compute_lot_encumbrance_and_proceeds(
            lot,
            owned_inventory=self.owned_inventory,
            committed_obligations=self.all_committed_obligations(),
            pmus_fees=sched,
            entailment_graph=entailment_graph,
        )
        q_abs = abs(lot.net_qty)
        req_exit_q = (
            min(q_abs, Fraction(option.exit_qty).limit_denominator(10_000))
            if option.exit_qty > 0.0
            else q_abs
        )
        if req_exit_q <= 0 or float(req_exit_q) > enc.free_exitable_qty + 1e-9 or enc.free_exitable_qty < float(min_trade_qty):
            rec = PolicyExecutionReceipt(
                policy_id=f"lot:{lot.lot_id or lot.instrument_id}:{option.action.value}",
                strategy_family="lot_continuation",
                accepted=False,
                dry_run=is_sim,
                status="blocked",
                order_ids=(),
                submitted_payloads=(),
                expected_settlement_floor_usd=0.0,
                realized_or_simulated_pnl_usd=0.0,
                upfront_fees_usd=0.0,
                buying_power_used_usd=0.0,
                block_reason=(
                    f"encumbered_cover_lot_exit_blocked:"
                    f"req={float(req_exit_q):.4f}>free={enc.free_exitable_qty:.4f}"
                    f"(encumbered={enc.peak_encumbered_qty:.4f},unresolved={enc.unresolved_short_combo_qty:.4f})"
                ),
            )
            self.receipts.append(rec)
            return rec

        px_frac = Fraction(option.limit_price).limit_denominator(10_000)
        close_side = "sell_yes" if lot.net_qty > 0 else "buy_yes"
        is_passive = option.action is LotActionKind.PASSIVE_EXIT
        fee_u = sched.maker_fee(px_frac, req_exit_q, is_combo=lot.is_combo) if is_passive else sched.taker_fee_upfront(px_frac, req_exit_q)
        leg = ConcreteOrderLeg(
            venue=lot.venue,
            instrument_id=lot.instrument_id,
            side=close_side,
            quantity=req_exit_q,
            limit_price=px_frac,
            post_only=is_passive,
            is_combo=lot.is_combo,
            upfront_fee_usd=fee_u,
            net_fee_usd=fee_u,
            buying_power_usd=Fraction(0),  # Verified unencumbered risk-reducing exit releases capital!
            min_trade_qty=min_trade_qty,
        )

        if not lot.is_combo:
            # CFTC PMUS Rule 5.3(n)(vii): hard barrier prohibiting placing straight constituent orders
            # while an RFQ referencing `lot.instrument_id` is in active quote/last-look/crossing-timer state!
            self.compliance.check_order_action_allowed(action="create", instrument_id=lot.instrument_id)

        if lot.venue is VenueKind.PMUS:
            payload, parsed = self._submit_pmus_v2_order(
                leg, policy_id=f"lot:{lot.lot_id or lot.instrument_id}:{option.action.value}", closing=True, authorization_id=authorization_id,
                time_in_force="gtc" if is_passive else "ioc",
                dry_run=dry_run,
            )
        else:
            payload, parsed = self._submit_kalshi_v2_order(
                leg,
                time_in_force="gtc" if is_passive else "ioc",
                dry_run=dry_run,
                policy_id=f"lot:{lot.lot_id or lot.instrument_id}:{option.action.value}",
                authorization_id=authorization_id,
                closing=True,
                reduce_only=not is_passive,
            )
        deferred = self._order_receipt_if_deferred(parsed, payload,
            policy_id=f"lot:{lot.lot_id or lot.instrument_id}:{option.action.value}", family="lot_continuation",
            floor=option.guaranteed_floor_vs_entry_usd, resting=is_passive)
        if deferred is not None:
            return deferred
        oid = parsed.order_id

        if is_passive:
            accepted = _accepted_for_resting(parsed)
            status_str = "lot_exit_submitted" if accepted else "lot_exit_rejected"
            realized_pnl = 0.0
            actual_fee_flt = 0.0
            if accepted and oid:
                self.resting_passive_orders[oid] = RestingPassiveOrder(
                    order_id=oid,
                    venue=lot.venue,
                    instrument_id=lot.instrument_id,
                    side=close_side,
                    quantity=req_exit_q,
                    limit_price=px_frac,
                    buying_power_usd=0.0,  # Verified reduce-only passive exit consumes $0 BP and releases cash on fill!
                    rested_at_ms=int(time.time() * 1000),
                    policy_id=f"lot:{lot.lot_id or lot.instrument_id}:{option.action.value}",
                    strategy_family="lot_continuation",
                    is_combo=lot.is_combo,
                    is_exit=True,
                    target_lot_id=lot.lot_id,
                )
        else:
            filled_qty, actual_px, actual_fee = _booking_amounts(parsed, leg)
            closed_q = min(req_exit_q, filled_qty)
            accepted = closed_q > 0
            actual_fee_flt = float(actual_fee)
            if closed_q <= 0:
                status_str = "lot_cross_exit_unfilled"
                realized_pnl = 0.0
            else:
                rem_q = q_abs - closed_q
                updated_inv: list[InventoryLot] = []
                matched_once = False
                for l in self.owned_inventory:
                    is_target = (
                        not matched_once
                        and (
                            l is lot
                            or (lot.lot_id and l.lot_id == lot.lot_id)
                            or (not lot.lot_id and l.venue == lot.venue and l.instrument_id == lot.instrument_id and l.net_qty == lot.net_qty)
                        )
                    )
                    if is_target:
                        matched_once = True
                        if rem_q > 0:
                            updated_inv.append(
                                InventoryLot(
                                    venue=l.venue,
                                    instrument_id=l.instrument_id,
                                    net_qty=rem_q if l.net_qty > 0 else -rem_q,
                                    avg_entry_price=l.avg_entry_price,
                                    is_combo=l.is_combo,
                                    combo_legs=l.combo_legs,  # ALWAYS preserve combo_legs on partial exit!
                                    lot_id=l.lot_id,
                                    acquired_at_ms=l.acquired_at_ms,
                                )
                            )
                    else:
                        updated_inv.append(l)
                self.owned_inventory = updated_inv

                if lot.net_qty > 0:
                    gross_pnl = float(closed_q * (actual_px - lot.avg_entry_price))
                    cash_release = max(0.0, float(closed_q * actual_px) - actual_fee_flt)
                else:
                    gross_pnl = float(closed_q * (lot.avg_entry_price - actual_px))
                    cash_release = max(0.0, float(closed_q * (Fraction(1) - actual_px)) - actual_fee_flt)
                realized_pnl = gross_pnl - actual_fee_flt
                self.free_bp_by_venue[lot.venue] = self.free_bp_by_venue.get(lot.venue, 0.0) + cash_release
                released_basis = float(lot.cost_basis_usd * (closed_q / q_abs))
                self.scoreboard.open_locked_bp_usd = max(
                    0.0, self.scoreboard.open_locked_bp_usd - released_basis
                )
                hrs_held = max(0.0, (int(time.time() * 1000) - lot.acquired_at_ms) / 3_600_000.0) if lot.acquired_at_ms > 0 else 0.0
                self.scoreboard.record_completed_trade(
                    policy_id=f"lot_exit:{lot.lot_id or lot.instrument_id}",
                    strategy_family="lot_continuation",
                    gross_pnl_usd=gross_pnl,
                    upfront_fee_usd=actual_fee_flt,
                    predicted_edge_usd=option.guaranteed_floor_vs_entry_usd * float(closed_q / q_abs),
                    buying_power_usd=float(lot.cost_basis_usd * (closed_q / q_abs)),
                    hours_to_cash_recovery=hrs_held,
                    is_paper_simulation=is_sim,
                    fill_assumption_note="paper_cross_exit" if is_sim else "live_cross_exit",
                    exchange_trade_ids=(oid,) if oid else (),
                )
                status_str = "lot_cross_exited" if rem_q <= 0 else "lot_cross_exit_partial"

        rec = PolicyExecutionReceipt(
            policy_id=f"lot:{lot.lot_id or lot.instrument_id}:{option.action.value}",
            strategy_family="lot_continuation",
            accepted=accepted,
            dry_run=is_sim,
            status=status_str,
            order_ids=(oid,) if oid else (),
            submitted_payloads=(payload,),
            expected_settlement_floor_usd=option.guaranteed_floor_vs_entry_usd,
            realized_or_simulated_pnl_usd=realized_pnl,
            upfront_fees_usd=actual_fee_flt,
            buying_power_used_usd=0.0,
        )
        self.receipts.append(rec)
        return rec

    # ------------------------------------------------------------------ #
    # Priority Track 3: Lawful Shared-BP Passive Maker & Cover Acquisition
    # ------------------------------------------------------------------ #

    def execute_passive_shared_bp_policy(
        self,
        policy: FundedPolicy,
        *,
        authorization_id: str | None = None,
        dry_run: bool = True,
        now_ms: int | None = None,
    ) -> PolicyExecutionReceipt:
        """Rest a lawful 0%-maker `post_only=True` quote using shared per-instrument buying power.

        Strictly requires `CalibrationKind.EMPIRICAL_CALIBRATED` (or positive floor), `post_only=True`,
        and full clearance through `Rule53nComplianceGuard` (never touches any leg of an active RFQ!).
        """
        ok, reason = self.validate_funded_policy(policy, now_ms=now_ms)
        is_sim = dry_run or not self._armed
        if not ok:
            return self._blocked_order_policy(policy, authorization_id, is_sim, reason)

        # Enforce exact exchange resting-order buying-power physics BEFORE submitting:
        # - PMUS: shared per-instrument BP -> `existing_resting[PMUS, inst] + leg_bp <= free_bp[PMUS]`,
        #   with `$0.00` deducted from aggregate `free_bp[PMUS]` until fill!
        # - Kalshi: resting orders deduct immediately from `free_bp[KALSHI]`.
        for leg in policy.order_legs:
            if not leg.post_only:
                raise ValueError(f"Passive shared-BP policy {policy.policy_id} requires post_only=True")
            leg_bp = float(leg.buying_power_usd)
            if leg.venue is VenueKind.PMUS:
                prior_inst_bp = self.resting_bp_by_venue_instrument.get((VenueKind.PMUS, leg.instrument_id), 0.0)
                avail_pmus = self.free_bp_by_venue.get(VenueKind.PMUS, 0.0)
                if prior_inst_bp + leg_bp > avail_pmus + 1e-6:
                    return self._blocked_order_policy(policy, authorization_id, is_sim,
                        f"pmus_per_instrument_resting_bp_exceeded:{leg.instrument_id}:{prior_inst_bp + leg_bp:.2f}>{avail_pmus:.2f}")

        abstention = self._quote_probe_assignment(policy, authorization_id, paper=is_sim, now_ms=now_ms)
        if abstention is not None:
            return abstention
        order_ids: list[str] = []
        payloads: list[dict[str, Any]] = []
        actual_free_bp_locked_usd = 0.0
        resting_notional_usd = 0.0
        rest_ts = int(now_ms) if now_ms is not None else int(time.time() * 1000)
        for leg_index, leg in enumerate(policy.order_legs):
            leg_bp = float(leg.buying_power_usd)
            if leg.venue is VenueKind.PMUS:
                payload, parsed = self._submit_pmus_v2_order(
                    leg, time_in_force="gtc", dry_run=dry_run, policy_id=policy.policy_id,
                    authorization_id=authorization_id, policy=policy, leg_index=leg_index,
                )
                deferred = self._order_receipt_if_deferred(parsed, payload, policy_id=policy.policy_id,
                    family=policy.strategy_family, floor=policy.settlement_floor_usd, resting=True,
                    previous_ids=order_ids, previous_payloads=payloads,
                    continue_recovered_prefix=(leg_index + 1 < len(policy.order_legs) and isinstance(parsed, OrderSubmission)
                                               and parsed.state is OrderLifecycleState.WORKING and parsed.confirmed_filled_qty == 0))
                if deferred is not None:
                    return deferred
                payloads.append(payload)
                if _accepted_for_resting(parsed) and parsed.order_id:
                    order_ids.append(parsed.order_id)
                    resting_notional_usd += leg_bp
                    if parsed.order_id in self.resting_passive_orders:
                        continue
                    self.resting_passive_orders[parsed.order_id] = RestingPassiveOrder(
                        order_id=parsed.order_id,
                        venue=VenueKind.PMUS,
                        instrument_id=leg.instrument_id,
                        side=leg.side,
                        quantity=leg.quantity,
                        limit_price=leg.limit_price,
                        buying_power_usd=leg_bp,
                        rested_at_ms=rest_ts,
                        policy_id=policy.policy_id,
                        strategy_family=policy.strategy_family,
                        is_combo=leg.is_combo,
                    )
                    key = (VenueKind.PMUS, leg.instrument_id)
                    self.resting_bp_by_venue_instrument[key] = self.resting_bp_by_venue_instrument.get(key, 0.0) + leg_bp
            elif leg.venue is VenueKind.KALSHI:
                payload, parsed = self._submit_kalshi_v2_order(
                    leg, time_in_force="gtc", dry_run=dry_run, policy_id=policy.policy_id,
                    authorization_id=authorization_id, policy=policy, leg_index=leg_index,
                )
                deferred = self._order_receipt_if_deferred(parsed, payload, policy_id=policy.policy_id,
                    family=policy.strategy_family, floor=policy.settlement_floor_usd, resting=True,
                    previous_ids=order_ids, previous_payloads=payloads,
                    continue_recovered_prefix=(leg_index + 1 < len(policy.order_legs) and isinstance(parsed, OrderSubmission)
                                               and parsed.state is OrderLifecycleState.WORKING and parsed.confirmed_filled_qty == 0))
                if deferred is not None:
                    return deferred
                payloads.append(payload)
                if _accepted_for_resting(parsed) and parsed.order_id:
                    order_ids.append(parsed.order_id)
                    resting_notional_usd += leg_bp
                    if parsed.order_id in self.resting_passive_orders:
                        continue
                    actual_free_bp_locked_usd += leg_bp
                    self.resting_passive_orders[parsed.order_id] = RestingPassiveOrder(
                        order_id=parsed.order_id,
                        venue=VenueKind.KALSHI,
                        instrument_id=leg.instrument_id,
                        side=leg.side,
                        quantity=leg.quantity,
                        limit_price=leg.limit_price,
                        buying_power_usd=leg_bp,
                        rested_at_ms=rest_ts,
                        policy_id=policy.policy_id,
                        strategy_family=policy.strategy_family,
                        is_combo=leg.is_combo,
                    )
                    key = (VenueKind.KALSHI, leg.instrument_id)
                    self.resting_bp_by_venue_instrument[key] = self.resting_bp_by_venue_instrument.get(key, 0.0) + leg_bp
                    self.free_bp_by_venue[VenueKind.KALSHI] = max(
                        0.0, self.free_bp_by_venue.get(VenueKind.KALSHI, 0.0) - leg_bp
                    )

        rec = PolicyExecutionReceipt(
            policy_id=policy.policy_id,
            strategy_family=policy.strategy_family,
            accepted=bool(order_ids),
            dry_run=is_sim,
            status="passive_shared_bp_resting",
            order_ids=tuple(order_ids),
            submitted_payloads=tuple(payloads),
            expected_settlement_floor_usd=policy.settlement_floor_usd,
            realized_or_simulated_pnl_usd=0.0,
            upfront_fees_usd=0.0,
            buying_power_used_usd=round(actual_free_bp_locked_usd, 6),
            resting_order_notional_usd=round(resting_notional_usd, 6),
            carried_residual_note=(
                f"resting_notional=${resting_notional_usd:.4f};free_bp_locked=${actual_free_bp_locked_usd:.4f}"
            ),
        )
        self.receipts.append(rec)
        return rec

    def _recompute_resting_bp_by_venue_instrument(self) -> None:
        """Canonical recomputation of per-(venue, instrument) resting BP from `resting_passive_orders`."""
        totals: dict[tuple[VenueKind, str], float] = {}
        for ro in self.resting_passive_orders.values():
            key = (ro.venue, ro.instrument_id)
            totals[key] = totals.get(key, 0.0) + float(ro.buying_power_usd)
        self.resting_bp_by_venue_instrument = totals

    def resting_exit_obligations(
        self,
        *,
        exclude_order_id: str | None = None,
    ) -> tuple[CommittedComboObligation, ...]:
        """Convert resting passive-exit orders (`is_exit=True`) into `CommittedComboObligation` reservations.

        Exact Lean 4 Theorem S1.4a (`disjoint_rfq_exit_partition_preserves_coverage`) realization:
        a resting passive exit of `q_exit` shares on `(mid, side)` reserves payoff `q_exit * P(ω)`,
        forcing `Q_rfq + Q_exit <= Q` so incoming RFQs can NEVER double-encumber shares committed to a
        resting exit — guaranteeing CFTC Rule 5.3(n)(vii) compliance with ZERO cancel/modify reaction!
        """
        out: list[CommittedComboObligation] = []
        for ro in self.resting_passive_orders.values():
            if not ro.is_exit:
                continue
            if exclude_order_id is not None and ro.order_id == exclude_order_id:
                continue
            if ro.quantity <= 0:
                continue
            # Exiting a long lot (`sell_yes`) removes long YES payoff `SIDE_BUY`;
            # exiting a short lot (`buy_yes`) removes short YES payoff `SIDE_SELL`.
            res_leg_side = "SIDE_BUY" if ro.side == "sell_yes" else "SIDE_SELL"
            out.append(
                CommittedComboObligation(
                    obligation_id=f"passive_exit:{ro.order_id}",
                    cover_lot_id=ro.target_lot_id or f"{ro.venue.value}:{ro.instrument_id}",
                    combo_symbol=ro.instrument_id,
                    combo_legs=((ro.instrument_id, res_leg_side),),
                    quantity_contracts=float(ro.quantity),
                    status="resting_passive_exit",
                )
            )
        return tuple(out)

    def all_committed_obligations(
        self,
        *,
        exclude_quote_id: str | None = None,
        exclude_exit_order_id: str | None = None,
    ) -> tuple[CommittedComboObligation, ...]:
        """Canonical union of active RFQ quotes AND disjoint resting passive-exit reservations."""
        return (
            self.compliance.active_committed_obligations(exclude_quote_id=exclude_quote_id)
            + self.resting_exit_obligations(exclude_order_id=exclude_exit_order_id)
        )

    def _auto_cancel_unfunded_pmus_resting_orders(self) -> tuple[str, ...]:
        """Project the newest-first shared-BP cascade in paper. Retire live orders from terminal evidence."""
        if self._armed:
            # A change in buying power can trigger a venue cancellation. Only its order evidence retires the hold.
            self._retire_terminal_resting_orders()
            return ()
        rem_bp = self.free_bp_by_venue.get(VenueKind.PMUS, 0.0)
        by_inst: dict[str, list[RestingPassiveOrder]] = {}
        for r_ord in self.resting_passive_orders.values():
            if r_ord.venue is VenueKind.PMUS and not r_ord.is_exit:
                by_inst.setdefault(r_ord.instrument_id, []).append(r_ord)
        auto_canceled: list[str] = []
        for ords in by_inst.values():
            ords_sorted = sorted(ords, key=lambda o: (o.rested_at_ms, o.order_id))
            tot_inst = sum(float(o.buying_power_usd) for o in ords_sorted)
            while tot_inst > rem_bp + 1e-6 and ords_sorted:
                drop_ord = ords_sorted.pop()
                self.resting_passive_orders.pop(drop_ord.order_id, None)
                auto_canceled.append(drop_ord.order_id)
                tot_inst -= float(drop_ord.buying_power_usd)
        if auto_canceled:
            self._recompute_resting_bp_by_venue_instrument()
        return tuple(auto_canceled)

    def _retire_terminal_resting_orders(self) -> None:
        for oid, order in tuple(self.resting_passive_orders.items()):
            knowledge = self.execution_ledger.order_knowledge(order.venue, oid)
            if knowledge.state.is_terminal and knowledge.is_settled_knowledge and not knowledge.unbacked_fill_qty:
                self.resting_passive_orders.pop(oid)
        self._recompute_resting_bp_by_venue_instrument()

    def cancel_resting_passive_order(self, order_id: str, *, dry_run: bool = True,
                                     authorization_id: str | None = None) -> bool:
        """Return whether the tracked remainder is closed. Exchange buying power comes from the account feed."""
        ro = self.resting_passive_orders.get(order_id)
        if ro is None:
            return False
        if self._armed:
            if dry_run:
                return False
            if not authorization_id:
                raise ValueError("live cancellation requires the operator decision identity")
            if ro.venue is VenueKind.KALSHI:
                # Tracked IDs may originate in any subaccount. Resolve its routing from the authoritative list.
                targets, _, _ = self._open_cancellation_targets(ro.venue)
                route = targets.get(order_id)
                if route is None:
                    self._recover_kalshi_order(order_id, ro.instrument_id, {})
                    self._retire_terminal_resting_orders()
                    return order_id not in self.resting_passive_orders
                if route[0] != ro.instrument_id:
                    raise SchemaMismatch("tracked order instrument differs from venue")
                subaccount = route[1]
            else:
                subaccount = None
            self._cancel_orders([ro.venue], authorization_id, target=(order_id, ro.instrument_id, subaccount))
            self._retire_terminal_resting_orders()
            return order_id not in self.resting_passive_orders
        self.resting_passive_orders.pop(order_id)
        if ro.venue is VenueKind.KALSHI:
            self.free_bp_by_venue[ro.venue] = self.free_bp_by_venue.get(ro.venue, 0.0) + ro.buying_power_usd
        self._recompute_resting_bp_by_venue_instrument()
        return True

    def fill_resting_passive_order(
        self,
        order_id: str,
        *,
        filled_qty: Fraction | float | None = None,
        fill_price: Fraction | float | None = None,
        filled_at_ms: int | None = None,
        dry_run: bool = True,
    ) -> tuple[InventoryLot | None, tuple[str, ...]]:
        """Transition a tracked `0%`-maker `RestingPassiveOrder` into an owned `InventoryLot`.

        Exact realization of `passive_maker_strictly_dominates_taker_cover_acquisition`,
        `shared_bp_fill_auto_cancel_preserves_bankroll_solvency`, and
        `full_denominator_bankroll_conservation_invariant`:
        1. Straight maker fee is `$0.00` (empirical PMUS/Kalshi `post_only=True`).
        2. On PMUS, debits exact `fill_bp` from `free_bp[PMUS]` (rejecting cleanly if `fill_bp > free_bp`)
           and automatically cancels any remaining PMUS resting orders whose per-instrument total
           resting BP now exceeds post-fill `free_bp[PMUS]`!
        3. Creates a genuine `InventoryLot` in `self.owned_inventory` and records exact open locked BP
           in `self.scoreboard` (full-denominator conservation: `free_bp + locked_bp == B_0 + realized_pnl`).
        """
        ro = self.resting_passive_orders.get(order_id)
        if ro is None:
            return (None, ())
        q_fill = ro.quantity if filled_qty is None else min(ro.quantity, as_fraction(filled_qty))
        if q_fill <= 0:
            return (None, ())
        px_fill = ro.limit_price if fill_price is None else as_fraction(fill_price)
        unit_bp = px_fill if ro.side == "buy_yes" else (Fraction(1) - px_fill)
        fill_bp = float(q_fill * unit_bp)
        ts_ms = int(filled_at_ms) if filled_at_ms is not None else int(time.time() * 1000)
        is_sim = dry_run or not self._armed

        if ro.venue is VenueKind.PMUS:
            avail_pmus = self.free_bp_by_venue.get(VenueKind.PMUS, 0.0)
            if fill_bp > avail_pmus + 1e-6:
                if not is_sim:
                    # A local funding estimate cannot establish whether the venue filled or canceled the order.
                    self.recover_pmus_orders(order_id=order_id)
                    self._retire_terminal_resting_orders()
                    return (None, ())
                self.resting_passive_orders.pop(order_id, None)
                self._recompute_resting_bp_by_venue_instrument()
                return (None, (order_id,))
            self.free_bp_by_venue[VenueKind.PMUS] = max(0.0, avail_pmus - fill_bp)
        elif ro.venue is VenueKind.KALSHI:
            # Kalshi locked `limit_bp` at rest time; refund any price improvement on filled portion
            orig_unit_bp = ro.limit_price if ro.side == "buy_yes" else (Fraction(1) - ro.limit_price)
            locked_for_fill = float(q_fill * orig_unit_bp)
            refund = max(0.0, locked_for_fill - fill_bp)
            if refund > 0.0:
                self.free_bp_by_venue[VenueKind.KALSHI] = self.free_bp_by_venue.get(VenueKind.KALSHI, 0.0) + refund

        # Remove or shrink resting order
        rem_q = ro.quantity - q_fill
        if rem_q <= Fraction(1, 1000):
            self.resting_passive_orders.pop(order_id, None)
        else:
            orig_unit_bp = ro.limit_price if ro.side == "buy_yes" else (Fraction(1) - ro.limit_price)
            self.resting_passive_orders[order_id] = RestingPassiveOrder(
                order_id=ro.order_id,
                venue=ro.venue,
                instrument_id=ro.instrument_id,
                side=ro.side,
                quantity=rem_q,
                limit_price=ro.limit_price,
                buying_power_usd=float(rem_q * orig_unit_bp),
                rested_at_ms=ro.rested_at_ms,
                policy_id=ro.policy_id,
                strategy_family=ro.strategy_family,
                is_combo=ro.is_combo,
            )

        # Create real owned InventoryLot (`0%` maker fee!)
        signed_q = q_fill if ro.side == "buy_yes" else -q_fill
        lot = InventoryLot(
            venue=ro.venue,
            instrument_id=ro.instrument_id,
            net_qty=signed_q,
            avg_entry_price=px_fill,
            is_combo=ro.is_combo,
            lot_id=f"passive_{order_id}_{ts_ms}",
            acquired_at_ms=ts_ms,
        )
        self.owned_inventory.append(lot)
        self.scoreboard.record_open_locked_position(
            position_id=lot.lot_id,
            policy_id=ro.policy_id,
            strategy_family=ro.strategy_family,
            guaranteed_floor_pnl_usd=-fill_bp,  # Brutal honest full-denominator worst-case floor until covered/settled!
            upfront_fee_usd=0.0,
            buying_power_locked_usd=fill_bp,
            opened_at_ms=ts_ms,
            is_paper_simulation=is_sim,
            note=f"0%_maker_passive_fill:{ro.side}@{float(px_fill):.4f}",
        )

        # PMUS Shared-BP Automatic Cancel Cascade (`shared_bp_fill_auto_cancel_preserves_bankroll_solvency`)
        auto_canceled = (
            self._auto_cancel_unfunded_pmus_resting_orders() if ro.venue is VenueKind.PMUS else ()
        )
        self._recompute_resting_bp_by_venue_instrument()
        # Update Theorem 9.3 online dealership dual tracker with scale-invariant bankroll fraction
        b_scale = max(1.0, float(self.scoreboard.starting_cash_usd))
        fill_frac = fill_bp / b_scale
        self.online_dealership_dual.decide_and_update(
            resource_consumption={"capital": 1.0},
            net_receipt=0.0,
            max_qty=fill_frac,
            actual_executed_qty=fill_frac,
        )
        return (lot, auto_canceled)

    def rest_passive_exit_order(
        self,
        lot: InventoryLot,
        *,
        authorization_id: str | None = None,
        limit_price: Fraction | float,
        exit_qty: Fraction | float | None = None,
        rested_at_ms: int | None = None,
        dry_run: bool = True,
        min_trade_qty: Fraction = Fraction(1, 100),
        entailment_graph: EntailmentCoverGraph | None = None,
        strategy_family: str = "pillar9_passive_exit",
    ) -> PolicyExecutionReceipt:
        """Rest a CFTC-safe `0%`-maker reduce-only passive exit on an unencumbered slice of `lot`.

        Exact realization of Lean 4 Theorem S1.4a (`disjoint_rfq_exit_partition_preserves_coverage`)
        and CFTC PMUS Rule 5.3(n)(vii):
        1. Raises `Rule53nComplianceViolation` if `lot.instrument_id` is under an active RFQ barrier.
        2. Computes exact `free_exitable_qty` against `self.all_committed_obligations()` (active RFQ
           quotes + existing resting passive exits) and blocks cleanly if `q_exit > free_exitable_qty`.
        3. Submits `post_only=True` GTC order at `$0` straight maker fee (`buying_power_usd=0.0`) and
           records `RestingPassiveOrder(is_exit=True, target_lot_id=lot.lot_id)` so subsequent RFQs
           see `Q_rfq <= Q - Q_exit` without ever canceling or modifying this order!
        """
        is_sim = dry_run or not self._armed
        ts_ms = int(rested_at_ms) if rested_at_ms is not None else int(time.time() * 1000)
        policy_id = f"passive_exit:{lot.lot_id or lot.instrument_id}"
        if is_sim and rested_at_ms is not None:
            policy_id += f":{rested_at_ms}"
        if not lot.is_combo:
            self.compliance.check_order_action_allowed(action="create", instrument_id=lot.instrument_id)

        sched = PMUS_EMPIRICAL_FEES if lot.venue is VenueKind.PMUS else KALSHI_EMPIRICAL_FEES
        enc = compute_lot_encumbrance_and_proceeds(
            lot,
            owned_inventory=self.owned_inventory,
            committed_obligations=self.all_committed_obligations(),
            pmus_fees=sched,
            entailment_graph=entailment_graph,
        )
        q_abs = abs(lot.net_qty)
        req_q = q_abs if exit_qty is None else min(q_abs, as_fraction(exit_qty))
        # Quantize down cleanly to `min_trade_qty`
        steps = int(req_q // min_trade_qty)
        req_q = steps * min_trade_qty
        if req_q < min_trade_qty or float(req_q) > enc.free_exitable_qty + 1e-9 or enc.free_exitable_qty < float(min_trade_qty):
            rec = PolicyExecutionReceipt(
                policy_id=policy_id,
                strategy_family=strategy_family,
                accepted=False,
                dry_run=is_sim,
                status="blocked",
                order_ids=(),
                submitted_payloads=(),
                expected_settlement_floor_usd=0.0,
                realized_or_simulated_pnl_usd=0.0,
                upfront_fees_usd=0.0,
                buying_power_used_usd=0.0,
                block_reason=(
                    f"encumbered_passive_exit_blocked:req={float(req_q):.4f}>free={enc.free_exitable_qty:.4f}"
                ),
            )
            self.receipts.append(rec)
            return rec

        px_frac = as_fraction(limit_price).limit_denominator(10_000)
        if not (Fraction(0) < px_frac < Fraction(1)):
            raise ValueError(f"Passive exit limit_price must lie strictly in (0, 1), got {limit_price}")
        close_side = "sell_yes" if lot.net_qty > 0 else "buy_yes"
        fee_u = sched.maker_fee(px_frac, req_q, is_combo=lot.is_combo)
        leg = ConcreteOrderLeg(
            venue=lot.venue,
            instrument_id=lot.instrument_id,
            side=close_side,
            quantity=req_q,
            limit_price=px_frac,
            post_only=True,
            is_combo=lot.is_combo,
            upfront_fee_usd=fee_u,
            net_fee_usd=fee_u,
            buying_power_usd=Fraction(0),
            min_trade_qty=min_trade_qty,
        )
        if lot.venue is VenueKind.PMUS:
            payload, parsed = self._submit_pmus_v2_order(leg, time_in_force="gtc", dry_run=dry_run, policy_id=policy_id, closing=True, authorization_id=authorization_id)
        else:
            payload, parsed = self._submit_kalshi_v2_order(
                leg, time_in_force="gtc", dry_run=dry_run, policy_id=policy_id,
                authorization_id=authorization_id, closing=True,
            )

        unit_pnl = (px_frac - lot.avg_entry_price) if lot.net_qty > 0 else (lot.avg_entry_price - px_frac)
        exp_pnl = float(req_q * unit_pnl - fee_u)
        deferred = self._order_receipt_if_deferred(parsed, payload, policy_id=policy_id, family=strategy_family,
                                                   floor=exp_pnl, resting=True)
        if deferred is not None:
            return deferred
        accepted = _accepted_for_resting(parsed) and bool(parsed.order_id)
        if accepted and parsed.order_id:
            self.resting_passive_orders[parsed.order_id] = RestingPassiveOrder(
                order_id=parsed.order_id,
                venue=lot.venue,
                instrument_id=lot.instrument_id,
                side=close_side,
                quantity=req_q,
                limit_price=px_frac,
                buying_power_usd=0.0,
                rested_at_ms=ts_ms,
                policy_id=policy_id,
                strategy_family=strategy_family,
                is_combo=lot.is_combo,
                is_exit=True,
                target_lot_id=lot.lot_id,
            )
            self._recompute_resting_bp_by_venue_instrument()

        rec = PolicyExecutionReceipt(
            policy_id=policy_id,
            strategy_family=strategy_family,
            accepted=accepted,
            dry_run=is_sim,
            status="passive_exit_resting" if accepted else "passive_exit_rejected",
            order_ids=(parsed.order_id,) if (accepted and parsed.order_id) else (),
            submitted_payloads=(payload,),
            expected_settlement_floor_usd=round(exp_pnl, 6),
            realized_or_simulated_pnl_usd=0.0,
            upfront_fees_usd=0.0,
            buying_power_used_usd=0.0,
            carried_residual_note=f"target_lot={lot.lot_id};qty={float(req_q):.4f}@{float(px_frac):.4f}",
        )
        self.receipts.append(rec)
        return rec

    def fill_resting_passive_exit_order(
        self,
        order_id: str,
        *,
        filled_qty: Fraction | float | None = None,
        fill_price: Fraction | float | None = None,
        filled_at_ms: int | None = None,
        dry_run: bool = True,
        entailment_graph: EntailmentCoverGraph | None = None,
    ) -> tuple[float, float, float]:
        """Execute a fill on a tracked `is_exit=True` `RestingPassiveOrder` and release locked BP.

        Exact realization of Lean 4 Theorem S1.4b (`passive_exit_redeployment_dominates_unpaired_hold`):
        - Returns `(closed_qty, realized_pnl_usd, bp_released_usd)`.
        - Charges `$0` straight maker fee (or exact combo maker fee if `lot.is_combo`).
        - Preserves exact bankroll conservation `(free_bp + cash_released) + (open_locked_bp - locked_basis_released)
          == B_0 + (realized_pnl + cash_released - locked_basis_released)` to `$0.00000000` drift!
        - Releases capital dual pressure in `self.online_dealership_dual.record_collateral_release(...)`.
        """
        ro = self.resting_passive_orders.get(order_id)
        if ro is None or not ro.is_exit:
            return (0.0, 0.0, 0.0)
        q_req = ro.quantity if filled_qty is None else min(ro.quantity, as_fraction(filled_qty))
        if q_req <= 0:
            return (0.0, 0.0, 0.0)

        # Locate target lot in `self.owned_inventory`
        target_idx: int | None = None
        for idx, l in enumerate(self.owned_inventory):
            if l.venue != ro.venue or l.instrument_id != ro.instrument_id or l.net_qty == 0:
                continue
            if ro.target_lot_id and l.lot_id == ro.target_lot_id:
                target_idx = idx
                break
        if target_idx is None:
            want_pos = ro.side == "sell_yes"
            for idx, l in enumerate(self.owned_inventory):
                if l.venue == ro.venue and l.instrument_id == ro.instrument_id and ((l.net_qty > 0) == want_pos):
                    target_idx = idx
                    break
        if target_idx is None:
            self.resting_passive_orders.pop(order_id, None)
            self._recompute_resting_bp_by_venue_instrument()
            return (0.0, 0.0, 0.0)

        lot = self.owned_inventory[target_idx]
        q_abs = abs(lot.net_qty)
        sched = PMUS_EMPIRICAL_FEES if lot.venue is VenueKind.PMUS else KALSHI_EMPIRICAL_FEES
        # Verify exact unencumbered capacity excluding THIS resting exit's own reservation!
        enc = compute_lot_encumbrance_and_proceeds(
            lot,
            owned_inventory=self.owned_inventory,
            committed_obligations=self.all_committed_obligations(exclude_exit_order_id=order_id),
            pmus_fees=sched,
            entailment_graph=entailment_graph,
        )
        max_safe_q = min(q_abs, Fraction(max(0.0, enc.free_exitable_qty)).limit_denominator(10_000))
        closed_q = min(q_req, max_safe_q)
        if closed_q <= 0:
            return (0.0, 0.0, 0.0)

        px_fill = ro.limit_price if fill_price is None else as_fraction(fill_price)
        exit_fee = sched.maker_fee(px_fill, closed_q, is_combo=lot.is_combo)
        exit_fee_flt = float(exit_fee)
        ts_ms = int(filled_at_ms) if filled_at_ms is not None else int(time.time() * 1000)
        is_sim = dry_run or not self._armed

        # Update or remove the resting exit order
        rem_order_q = ro.quantity - closed_q
        if rem_order_q <= Fraction(1, 1000):
            self.resting_passive_orders.pop(order_id, None)
        else:
            self.resting_passive_orders[order_id] = RestingPassiveOrder(
                order_id=ro.order_id,
                venue=ro.venue,
                instrument_id=ro.instrument_id,
                side=ro.side,
                quantity=rem_order_q,
                limit_price=ro.limit_price,
                buying_power_usd=0.0,
                rested_at_ms=ro.rested_at_ms,
                policy_id=ro.policy_id,
                strategy_family=ro.strategy_family,
                is_combo=ro.is_combo,
                is_exit=True,
                target_lot_id=ro.target_lot_id,
            )

        # Shrink or remove target InventoryLot (ALWAYS preserving `combo_legs` on partial exit!)
        rem_lot_q = q_abs - closed_q
        if rem_lot_q <= Fraction(1, 1000):
            self.owned_inventory.pop(target_idx)
            fully_closed = True
        else:
            self.owned_inventory[target_idx] = InventoryLot(
                venue=lot.venue,
                instrument_id=lot.instrument_id,
                net_qty=(rem_lot_q if lot.net_qty > 0 else -rem_lot_q),
                avg_entry_price=lot.avg_entry_price,
                is_combo=lot.is_combo,
                combo_legs=lot.combo_legs,
                lot_id=lot.lot_id,
                acquired_at_ms=lot.acquired_at_ms,
            )
            fully_closed = False

        # Exact Theorem S1.4b bankroll conservation (`$0.00000000` drift!):
        # Cash returned to `free_bp`: `q * px_fill - fee` (long) or `q * (1 - px_fill) - fee` (short).
        if lot.net_qty > 0:
            cash_released = max(0.0, float(closed_q * px_fill) - exit_fee_flt)
        else:
            cash_released = max(0.0, float(closed_q * (Fraction(1) - px_fill)) - exit_fee_flt)

        frac_closed = 1.0 if fully_closed else float(closed_q / q_abs)
        open_pos = self.scoreboard._open_positions.get(lot.lot_id) if lot.lot_id else None
        if open_pos is not None:
            if fully_closed:
                locked_basis_released = float(open_pos["buying_power_locked_usd"])
                floor_released = float(open_pos["guaranteed_floor_pnl_usd"])
                self.scoreboard._open_positions.pop(lot.lot_id, None)
                self.scoreboard.open_locked_positions_count = max(0, self.scoreboard.open_locked_positions_count - 1)
                self.scoreboard.open_locked_bp_usd = max(0.0, self.scoreboard.open_locked_bp_usd - locked_basis_released)
                self.scoreboard.open_locked_floor_pnl_usd -= floor_released
            else:
                locked_basis_released = float(open_pos["buying_power_locked_usd"]) * frac_closed
                floor_released = float(open_pos["guaranteed_floor_pnl_usd"]) * frac_closed
                open_pos["buying_power_locked_usd"] = max(0.0, float(open_pos["buying_power_locked_usd"]) - locked_basis_released)
                open_pos["guaranteed_floor_pnl_usd"] = float(open_pos["guaranteed_floor_pnl_usd"]) - floor_released
                self.scoreboard.open_locked_bp_usd = max(0.0, self.scoreboard.open_locked_bp_usd - locked_basis_released)
                self.scoreboard.open_locked_floor_pnl_usd -= floor_released
        else:
            unit_cost = lot.avg_entry_price if lot.net_qty > 0 else (Fraction(1) - lot.avg_entry_price)
            locked_basis_released = float(closed_q * unit_cost)
            self.scoreboard.open_locked_bp_usd = max(0.0, self.scoreboard.open_locked_bp_usd - locked_basis_released)

        # `realized_pnl = cash_released - locked_basis_released` guarantees:
        # `(free_bp + cash_released) + (open_locked_bp - locked_basis_released) == B_0 + (pnl + realized_pnl)`!
        realized_pnl = cash_released - locked_basis_released
        self.free_bp_by_venue[lot.venue] = self.free_bp_by_venue.get(lot.venue, 0.0) + cash_released
        hrs_held = max(0.0, (ts_ms - lot.acquired_at_ms) / 3_600_000.0) if lot.acquired_at_ms > 0 else 0.0
        self.scoreboard.record_completed_trade(
            policy_id=ro.policy_id,
            strategy_family=ro.strategy_family,
            gross_pnl_usd=realized_pnl + exit_fee_flt,
            upfront_fee_usd=exit_fee_flt,
            predicted_edge_usd=realized_pnl,
            buying_power_usd=locked_basis_released,
            hours_to_cash_recovery=hrs_held,
            is_paper_simulation=is_sim,
            fill_assumption_note="paper_0%_maker_passive_exit" if is_sim else "live_0%_maker_passive_exit",
            exchange_trade_ids=(order_id,),
        )
        self._recompute_resting_bp_by_venue_instrument()
        b_scale = max(1.0, float(self.scoreboard.starting_cash_usd))
        self.online_dealership_dual.record_collateral_release(cash_released / b_scale)
        return (float(closed_q), realized_pnl, cash_released)

    # ------------------------------------------------------------------ #
    # End-to-End Cycle Execution Over Stage 2 `ControllerCycleSummary`
    # ------------------------------------------------------------------ #

    def price_market_snapshot(
        self,
        controller: UniversalBothSidesController,
        snapshot: UniversalSnapshot,
        *,
        s1_inquiry_consumer: S1SettlementInquiryConsumer | None = None,
        max_standalone_drawdown_usd: float | None = None,
        demand_tape: Path | None = None,
        ingestor: Any | None = None,
        while_pricing: Callable[[Callable[[], ControllerCycleSummary]], ControllerCycleSummary] | None = None,
        semantic_search: SemanticSearchPublication | None = None,
    ) -> tuple[ControllerCycleSummary, dict[tuple[VenueKind, str], OrderBookLadder], int]:
        """Use the current bankroll and the published observation to price one funded decision."""
        self.register_known_combo_legs(snapshot.rfqs)
        books = {(m.venue, m.market_id): m.orderbook for m in snapshot.all_markets
                 if m.orderbook is not None and m.executable}
        demand = aggregate_public_rfq_cover_demand(
            snapshot_rfqs=snapshot.rfqs, snapshot_rfq_trades=snapshot.rfq_trades, tape_db_path=demand_tape,
            ingestor=ingestor, snapshot_captured_at_ms=snapshot.as_of_ms,
            snapshot_books_by_id={mid: book for (venue, mid), book in books.items() if venue is VenueKind.PMUS},
        )
        cont_bounds = estimate_public_print_price_ranges(
            snapshot_rfqs=snapshot.rfqs, snapshot_rfq_trades=snapshot.rfq_trades, tape_db_path=demand_tape,
        )
        board = self.scoreboard
        recovered_hours = sum(board.capital_recovery_hours)
        empirical_rate = None
        if recovered_hours > 0 and board.completed_trades_count > 0 and board.completed_position_realized_pnl_usd > 0:
            average_hours = recovered_hours / len(board.capital_recovery_hours)
            empirical_rate = board.completed_position_realized_pnl_usd / (
                board.completed_trades_count * average_hours * max(1.0, float(self.risk.total_current_equity))
            )
        try:
            pmus_budget = self.pmus_sizing_budget()
        except (httpx.HTTPError, ValueError) as exc:
            print(f"PMUS sizing awaits account reconciliation: {exc}", file=sys.stderr)
            pmus_budget = Fraction(0)
        while True:
            inventory = tuple(self.owned_inventory)
            obligations = self.all_committed_obligations()
            free = dict(self.free_bp_by_venue)
            equity = self.risk.total_current_equity
            fill_models = dict(self.fill_tilt_learners)

            def price() -> ControllerCycleSummary:
                return controller.run_cycle(
                    snapshot, owned_inventory=inventory, committed_obligations=obligations,
                    free_bp_by_venue={**free, VenueKind.PMUS: pmus_budget}, bankroll_equity_usd=equity,
                    empirical_realized_rate_per_dollar_hour=empirical_rate, empirical_fill_tilt_by_market=fill_models,
                    public_rfq_trade_cover_value_by_market=demand, public_continuation_proxy_by_rfq=cont_bounds,
                    quote_exploration=self.quote_exploration, max_standalone_drawdown_usd=max_standalone_drawdown_usd,
                    s1_inquiry_consumer=s1_inquiry_consumer,
                    semantic_search=semantic_search, search_inline=False,
                )

            summary = while_pricing(price) if while_pricing else price()
            if (tuple(self.owned_inventory), self.all_committed_obligations(), self.free_bp_by_venue,
                    self.risk.total_current_equity) == (inventory, obligations, free, equity):
                return summary, books, len(demand)
            pmus_budget = self.pmus_sizing_budget()

    def process_controller_cycle(
        self,
        summary: ControllerCycleSummary,
        *,
        rfq_constituents_by_id: Mapping[str, Sequence[str]] | None = None,
        current_books_by_instrument: Mapping[tuple[VenueKind, str], OrderBookLadder] | None = None,
        dry_run: bool = True,
    ) -> list[PolicyExecutionReceipt]:
        """Consume a Stage 2 `ControllerCycleSummary` strictly via Pillar 7+8 Coupled Sequence Allocation.

        Financing-Feasible Sequence Order (`cash_releasing_exit_unlocks_coupled_gain`):
        1. Execute selected **cash-releasing** `MANAGE_INVENTORY_LOT` exits & short buybacks FIRST so freed
           buying power is actually credited into `free_bp_by_venue` before dependent entries run!
        2. Execute selected cash-consuming Covered-Liability RFQs, Sub-Baskets, Structural Clusters,
           Tier-2 Statistical trades, and Calibrated Passive Shared-BP quotes strictly from
           `summary.sequence_allocation.selected_candidate_ids` (zero hardcoded track silos!).
        """
        const_map = rfq_constituents_by_id or {}
        ent_graph = summary.discovery.entailment_graph if summary.discovery is not None else None
        self.compliance.expire_stale_quotes(summary.captured_at_ms)
        cycle_receipts: list[PolicyExecutionReceipt] = []
        semantic_decisions = tuple(
            {"decision_id": d.decision_id, "action": d.action_kind.value, "scope_supervision": evidence}
            for d in summary.decisions if (evidence := d.diagnostics.get("scope_supervision"))
        )
        if semantic_decisions:
            ledger = self.execution_ledger
            observation_key = json.dumps(
                ["s1_scope_verification", summary.snapshot_id, sha256_canonical(semantic_decisions)]
            )
            with ledger.transaction():
                if ledger.conn.execute("SELECT 1 FROM decisions WHERE authorization_key=?", (observation_key,)).fetchone() is None:
                    ledger.record_decision(
                        policy="s1_scope_verification", commit_sha="", ts_ms=summary.available_at_ms,
                        arm="paper_observation" if dry_run or not self._armed else "exchange_observation",
                        action={}, state={"snapshot_id": summary.snapshot_id}, alternatives=semantic_decisions,
                        authorization_key=observation_key,
                    )

        seq_alloc = summary.sequence_allocation
        selected_ids: set[str] | None = (
            set(seq_alloc.selected_candidate_ids) if seq_alloc is not None else None
        )

        # Phase 1: Cash-Releasing Exits & Short-Combo Buybacks FIRST (`prefix_cash_feasibility_under_partial_release`:
        # Phase 2 entries strictly observe ONLY confirmed cash released into `self.free_bp_by_venue`!).
        bp_before_phase1 = dict(self.free_bp_by_venue)
        expected_phase1_release = {VenueKind.PMUS: 0.0, VenueKind.KALSHI: 0.0}
        lot_by_key = {(l.lot_id or f"{l.venue.value}:{l.instrument_id}"): l for l in self.owned_inventory}
        for lot_key, opts in summary.lot_continuations.items():
            lot = lot_by_key.get(lot_key)
            if lot is None or not opts:
                continue
            cand_id = f"lot_manage:{lot_key}"
            cross_opt = next(
                (o for o in opts if o.action is LotActionKind.CROSS_EXIT and o.exit_qty > 0.0 and o.limit_price is not None),
                None,
            )
            if cross_opt is None:
                continue
            if selected_ids is not None:
                should_run = cand_id in selected_ids
            else:
                best = opts[0]
                hold = next((o for o in opts if o.action is LotActionKind.HOLD_TO_SETTLEMENT), None)
                should_run = bool(
                    best.action is LotActionKind.CROSS_EXIT
                    and best.calibration_kind is CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED
                    and hold is not None
                    and best.guaranteed_floor_vs_entry_usd > hold.expected_incremental_pnl_vs_entry_usd + 1e-4
                )
            if should_run:
                expected_phase1_release[lot.venue] = expected_phase1_release.get(lot.venue, 0.0) + max(0.0, cross_opt.net_cash_release_usd)
                try:
                    cycle_receipts.append(
                        self.execute_lot_continuation_action(
                            lot,
                            cross_opt,
                            authorization_id=json.dumps([summary.snapshot_id, cand_id, cross_opt.action.value]),
                            dry_run=dry_run,
                            entailment_graph=ent_graph,
                        )
                    )
                except Rule53nComplianceViolation:
                    continue

        self.last_phase1_prefix_report = {
            v.value: {
                "expected_release_usd": round(expected_phase1_release.get(v, 0.0), 4),
                "confirmed_release_usd": round(
                    max(0.0, self.free_bp_by_venue.get(v, 0.0) - bp_before_phase1.get(v, 0.0)), 4
                ),
                "post_phase1_free_bp_usd": round(self.free_bp_by_venue.get(v, 0.0), 4),
            }
            for v in (VenueKind.PMUS, VenueKind.KALSHI)
        }

        def execute_rfq(plan: CoveredRFQQuotePlan) -> PolicyExecutionReceipt:
            c_legs = (const_map.get(plan.rfq_id) or plan.constituent_leg_ids
                      or ([mid for mid, _ in plan.best_preexisting_cover.cover_legs] if plan.best_preexisting_cover else []))
            return self.execute_covered_rfq_plan(
                plan, authorization_id=json.dumps([summary.snapshot_id, plan.policy.policy_id]),
                constituent_leg_ids=c_legs, rfq_seen_at_ms=summary.captured_at_ms,
                now_ms=summary.captured_at_ms, dry_run=dry_run, entailment_graph=ent_graph,
            )

        # Phase 2A: Funded quotes with pre-existing cover.
        for plan in summary.covered_rfq_plans:
            if plan.policy is None or plan.policy.quote_exploration is not None:
                continue
            if selected_ids is not None and plan.policy.policy_id not in selected_ids:
                continue
            ask_floor = float(plan.policy.diagnostics.get("ask_side_floor_usd", 0.0))
            inc_surplus = float(plan.policy.diagnostics.get("incremental_sequence_surplus_usd", ask_floor))
            if plan.policy.executable_ready and max(ask_floor, inc_surplus) > 1e-6:
                cycle_receipts.append(execute_rfq(plan))

        decision_ms = summary.available_at_ms if summary.available_at_ms is not None else summary.captured_at_ms
        alternatives = tuple({"decision_id": d.decision_id, "action": d.action_kind.value,
                              "net_floor_usd": d.certified_net_surplus_upfront_usd}
                             for d in summary.decisions)
        # Phase 2B: Selected structural and funded statistical policies.
        for dec in summary.decisions:
            if (
                dec.action_kind in (DecisionActionKind.ACT_STRUCTURAL_ARB, DecisionActionKind.ACT_FUNDED_STATISTICAL)
                and dec.funded_policy is not None
            ):
                if selected_ids is not None and dec.decision_id not in selected_ids:
                    continue
                bracket = dec.verified_bracket
                cycle_receipts.append(
                    self.execute_subbasket_or_structural_policy(
                        dec.funded_policy,
                        authorization_id=json.dumps([summary.snapshot_id, dec.decision_id]),
                        dry_run=dry_run,
                        current_books_by_instrument=current_books_by_instrument,
                        now_ms=decision_ms,
                        decision_context={
                            "snapshot_id": summary.snapshot_id, "snapshot_available_at_ms": decision_ms,
                            "scope_input_digest": bracket.input_digest if bracket is not None else None,
                            "obs_deps": sorted(dec.provenance_tag.obs_deps),
                            "rule_deps": sorted(dec.provenance_tag.rule_deps),
                            "hyp_deps": sorted(dec.provenance_tag.hyp_deps),
                        },
                        available_alternatives=alternatives,
                    )
                )

        # Phase 2C: Selected Lawful Calibrated Shared-BP Passive Maker Quotes
        for dec in summary.decisions:
            if dec.action_kind is DecisionActionKind.PASSIVE_SHARED_BP_QUOTE and dec.funded_policy is not None:
                if dec.funded_policy.quote_exploration is not None:
                    continue
                if selected_ids is not None and dec.decision_id not in selected_ids:
                    continue
                try:
                    cycle_receipts.append(
                        self.execute_passive_shared_bp_policy(
                            dec.funded_policy,
                            authorization_id=json.dumps([summary.snapshot_id, dec.decision_id]),
                            dry_run=dry_run,
                            now_ms=summary.captured_at_ms,
                        )
                    )
                except Rule53nComplianceViolation:
                    # Strictly honor Rule 5.3(n)(vii): skip any leg currently under an active RFQ barrier!
                    continue

        # Phase 2D: Selected Disjoint `0%`-Maker Passive Exits (`disjoint_rfq_exit_partition_preserves_coverage`)
        active_exit_lids = {
            r.target_lot_id for r in self.resting_passive_orders.values() if r.is_exit and r.target_lot_id
        }
        lot_by_key_post = {(l.lot_id or f"{l.venue.value}:{l.instrument_id}"): l for l in self.owned_inventory}
        for lot_key, opts in summary.lot_continuations.items():
            lot = lot_by_key_post.get(lot_key)
            if lot is None or not opts or lot.lot_id in active_exit_lids:
                continue
            cand_id = f"lot_manage:{lot_key}"
            best = opts[0]
            if best.action is not LotActionKind.PASSIVE_EXIT or best.limit_price is None or best.exit_qty <= 0.0:
                continue
            if selected_ids is not None and cand_id not in selected_ids:
                continue
            try:
                rec_pe = self.execute_lot_continuation_action(
                    lot,
                    best,
                    authorization_id=json.dumps([summary.snapshot_id, cand_id, best.action.value]),
                    dry_run=dry_run,
                    entailment_graph=ent_graph,
                )
                cycle_receipts.append(rec_pe)
                if rec_pe.accepted and lot.lot_id:
                    active_exit_lids.add(lot.lot_id)
            except Rule53nComplianceViolation:
                continue

        # Charge explicitly approved information gathering to its loss budget and the same spendable cash.
        if self.quote_exploration is not None:
            spare_loss = self.quote_exploration.loss_limit_usd
            rfq_probes = {plan.policy.policy_id: plan for plan in summary.covered_rfq_plans
                          if plan.policy is not None and plan.policy.quote_exploration is not None}
            for decision in summary.decisions:
                policy = decision.funded_policy
                if (policy is None or not policy.executable_ready or policy.quote_exploration != self.quote_exploration
                        or decision.action_kind not in (DecisionActionKind.PASSIVE_SHARED_BP_QUOTE, DecisionActionKind.QUOTE_LIVE_RFQ)):
                    continue
                loss = self._quote_probe_loss(policy)
                if loss > spare_loss:
                    continue
                try:
                    if decision.action_kind is DecisionActionKind.QUOTE_LIVE_RFQ:
                        receipt = execute_rfq(rfq_probes[policy.policy_id])
                    else:
                        receipt = self.execute_passive_shared_bp_policy(
                            policy, authorization_id=json.dumps([summary.snapshot_id, decision.decision_id]),
                            now_ms=summary.captured_at_ms, dry_run=dry_run,
                        )
                except Rule53nComplianceViolation:
                    continue
                cycle_receipts.append(receipt)
                if receipt.accepted is not False or receipt.submitted_payloads:
                    spare_loss -= loss

        return cycle_receipts

    # ------------------------------------------------------------------ #
    # Live RFQ Quote Acceptance Poller & Checkpoint Persistence
    # ------------------------------------------------------------------ #

    def _record_rfq_order_or_delete(
        self, status: PmusQuoteObservation, raw: Mapping[str, Any], instruction_id: int, source_obs_id: int,
    ) -> None:
        """Bind the generated maker order to its source while closing the RFQ information barrier."""
        if status.status == "QUOTE_STATUS_EXECUTED" and status.maker_order_id is None:
            return
        if status.status not in ("QUOTE_STATUS_EXECUTED", "QUOTE_STATUS_DELETED"):
            return
        ledger = self.execution_ledger
        with ledger.transaction():
            previous = ledger.conn.execute("""SELECT channel, payload_json FROM observations
                WHERE channel IN ('rfq_order','quote_terminal')
                  AND json_extract(request_json,'$.instruction_id')=? ORDER BY obs_id""", (instruction_id,)).fetchall()
            if status.maker_order_id:
                prior_ids = {json.loads(payload).get("creatorOrderId") for channel, payload in previous
                             if channel == "rfq_order"}
                if prior_ids and prior_ids != {status.maker_order_id}:
                    raise ValueError(f"Conflicting maker order IDs for quote {status.quote_id}")
                if not prior_ids:
                    ledger.record_observation(VenueKind.PMUS, "rfq_order", raw,
                        request={"instruction_id": instruction_id, "source_obs_id": source_obs_id})
            if not any(channel == "quote_terminal" for channel, _ in previous):
                ledger.record_observation(VenueKind.PMUS, "quote_terminal", raw,
                    request={"instruction_id": instruction_id, "source_obs_id": source_obs_id})

    def _apply_rfq_quote_observation(
        self, raw: Mapping[str, Any], *, recv_ms: int, now_ms: int, dry_run: bool,
        entailment_graph: EntailmentCoverGraph | None = None,
    ) -> tuple[str, str] | None:
        try:
            observed = decode_pmus_quote(raw)
        except SchemaMismatch:
            return None
        q = self.compliance.quotes.get(observed.quote_id)
        if q is None or q.rfq_id != observed.rfq_id or observed.symbol not in (None, q.combo_symbol):
            return None
        qid = q.quote_id
        if q.wire_instruction_id is not None:
            obs = self.execution_ledger.record_observation(VenueKind.PMUS, "rfq_quote_status", raw, recv_ts_ms=recv_ms)
            self._record_rfq_order_or_delete(observed, raw, q.wire_instruction_id, obs)

        if observed.status == "QUOTE_STATUS_EXECUTED" and q.reserves_cover:
            if observed.maker_order_id is None:
                return qid, "paired_submission_awaits_maker_order_id"
            q.maker_order_id = observed.maker_order_id
            q.state = RFQQuoteLifecycleState.ORDER_SUBMITTED
            return qid, "maker_order_observed"
        if observed.status == "QUOTE_STATUS_DELETED" and q.is_information_barrier_active:
            self.compliance.mark_terminal(qid, RFQQuoteLifecycleState.DECLINED)
            return qid, "quote_deleted"
        if observed.status == "QUOTE_STATUS_CONFIRMED" and q.is_information_barrier_active:
            q.state = RFQQuoteLifecycleState.CONFIRMED_CROSSING_TIMER
            q.crossing_timer_deadline_ms = observed.execution_at_ms
            return qid, "confirmed_by_exchange"
        if observed.status != "QUOTE_STATUS_ACCEPTED" or q.state is not RFQQuoteLifecycleState.QUOTED:
            return None

        accepted, deadline = observed.accepted_at_ms, observed.confirm_by_ms
        if accepted is None or deadline is None or not q.quoted_at_ms <= accepted <= recv_ms <= now_ms:
            return qid, "acceptance_clock_unresolved"
        if (observed.symbol is None or observed.accepted_side not in ("SIDE_BUY", "SIDE_SELL")
                or observed.accepted_qty is None):
            return qid, "acceptance_terms_unresolved"
        expected_price = q.buy_price_requester if observed.accepted_side == "SIDE_BUY" else q.sell_price_requester
        if (observed.accepted_price != Fraction(_format_price_decimal(as_fraction(expected_price), 4))
                or not 0 < observed.accepted_qty <= as_fraction(q.quantity_contracts)):
            return qid, "acceptance_terms_exceed_funded_quote"
        ok, reason = self.handle_rfq_acceptance_last_look(
            quote_id=qid, accepted_at_ms=accepted, now_ms=now_ms, confirm_by_ms=deadline,
            dry_run=dry_run, entailment_graph=entailment_graph,
        )
        return qid, "confirmed" if ok else reason

    def service_rfq_quote_events(
        self, events: Sequence[Mapping[str, Any]], *, now_ms: int | None = None, dry_run: bool = True,
        entailment_graph: EntailmentCoverGraph | None = None,
    ) -> dict[str, str]:
        """Apply native quote observations in receipt order on the execution owner."""
        transitions: dict[str, str] = {}
        for event in events:
            payload = event["payload"]
            raw = payload.get("quote")
            if not isinstance(raw, Mapping):
                continue
            if event["event_type"] == "quoteAccepted" and payload.get("confirmationDeadline"):
                deadline = payload["confirmationDeadline"]
                if raw.get("confirmationDeadline") not in (None, deadline):
                    continue
                raw = {**raw, "confirmationDeadline": deadline}
            now = int(time.time() * 1000) if now_ms is None else now_ms
            transition = self._apply_rfq_quote_observation(
                raw, recv_ms=event["received_at_ms"], now_ms=now, dry_run=dry_run, entailment_graph=entailment_graph,
            )
            if transition:
                transitions[transition[0]] = transition[1]
        self.compliance.expire_stale_quotes(int(time.time() * 1000) if now_ms is None else now_ms)
        return transitions

    def recover_active_rfq_quotes(
        self, *, dry_run: bool = True, entailment_graph: EntailmentCoverGraph | None = None,
    ) -> dict[str, str]:
        """Recover exact quote versions after stream startup, a gap, or an unresolved confirmation."""
        if self.creds is None or self.creds.pmus is None:
            return {}
        transitions: dict[str, str] = {}
        active = {q.rfq_id for q in self.compliance.quotes.values() if q.wire_instruction_id is not None
                  and q.is_information_barrier_active}
        for rfq_id in sorted(active):
            params = {"rfqId": rfq_id, "userFilter": "USER_FILTER_SELF"}
            body = self._read_account_evidence(VenueKind.PMUS, "/v1/rfqs/quotes", "quote_lookup", params)
            for raw in body.get("quotes", ()) if body else ():
                if not isinstance(raw, Mapping):
                    continue
                now = int(time.time() * 1000)
                transition = self._apply_rfq_quote_observation(
                    raw, recv_ms=now, now_ms=now, dry_run=dry_run, entailment_graph=entailment_graph,
                )
                if transition:
                    transitions[transition[0]] = transition[1]
        return transitions

    def _retire_reconciled_rfq_orders(self, reported_positions: Mapping[str, Fraction]) -> None:
        pending = [q for q in self.compliance.quotes.values()
                   if q.state is RFQQuoteLifecycleState.ORDER_SUBMITTED and q.maker_order_id]
        if not pending:
            return
        ledger = self.execution_ledger
        with ledger.transaction(read_only=True):
            projected_positions = ledger.net_positions(VenueKind.PMUS)
            unresolved = set(ledger.unsettled_order_ids(VenueKind.PMUS))
            for q in pending:
                if q.maker_order_id in unresolved or not ledger.order_knowledge(VenueKind.PMUS, q.maker_order_id).state.is_terminal:
                    continue
                if reported_positions.get(q.combo_symbol, Fraction(0)) == projected_positions.get(q.combo_symbol, Fraction(0)):
                    self.compliance.mark_terminal(q.quote_id, RFQQuoteLifecycleState.ORDER_RECONCILED)

    def save_checkpoint(self, path: Path | str = Path("data/universal_executor_checkpoint.json")) -> Path:
        """Persist inventory, active RFQ barriers, and scoreboard state across daemon restarts."""
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        payload = {
            "saved_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "session_started_at_ms": self.session_started_at_ms,
            "cycle_index": self.cycle_index,
            "baseline_anchored": self._baseline_anchored,
            "starting_cash_usd": self.scoreboard.starting_cash_usd,
            "completed_trades_count": self.scoreboard.completed_trades_count,
            "completed_position_realized_pnl_usd": self.scoreboard.completed_position_realized_pnl_usd,
            "incomplete_trades_count": self.scoreboard.incomplete_trades_count,
            "incomplete_partial_fill_loss_usd": self.scoreboard.incomplete_partial_fill_loss_usd,
            "upfront_fees_paid_usd": self.scoreboard.upfront_fees_paid_usd,
            "auto_anchor_baseline": self._auto_anchor_baseline,
            "opening_rebate_amount": str(self.scoreboard.opening_rebate_amount) if self.scoreboard.opening_rebate_amount is not None else None,
            "rebate_opening_window_ns": self._rebate_opening_window_ns,
            "open_positions": self.scoreboard._open_positions,
            "owned_inventory": [
                {
                    "venue": l.venue.value,
                    "instrument_id": l.instrument_id,
                    "net_qty": str(l.net_qty),
                    "avg_entry_price": str(l.avg_entry_price),
                    "is_combo": l.is_combo,
                    "combo_legs": [list(cl) for cl in l.combo_legs],
                    "lot_id": l.lot_id,
                    "acquired_at_ms": l.acquired_at_ms,
                }
                for l in self.owned_inventory
            ],
            "active_rfq_quotes": [
                {
                    "rfq_id": q.rfq_id,
                    "quote_id": q.quote_id,
                    "combo_symbol": q.combo_symbol,
                    "constituent_leg_ids": sorted(q.constituent_leg_ids),
                    "combo_signed_legs": [list(cl) for cl in q.combo_signed_legs],
                    "retained_payout_strip": (
                        [[list(cl) for cl in q.retained_payout_strip[0]], float(q.retained_payout_strip[1])]
                        if q.retained_payout_strip is not None
                        else None
                    ),
                    "cover_lot_ids": sorted(q.cover_lot_ids),
                    "rfq_seen_at_ms": q.rfq_seen_at_ms,
                    "quoted_at_ms": q.quoted_at_ms,
                    "buy_price_requester": q.buy_price_requester,
                    "sell_price_requester": q.sell_price_requester,
                    "quantity_contracts": q.quantity_contracts,
                    "is_accelerated": q.is_accelerated,
                    "state": q.state.value,
                    "quote_expiry_ms": q.quote_expiry_ms,
                    "last_look_deadline_ms": q.last_look_deadline_ms,
                    "crossing_timer_deadline_ms": q.crossing_timer_deadline_ms,
                    "wire_instruction_id": q.wire_instruction_id,
                    "maker_order_id": q.maker_order_id,
                }
                for q in self.compliance.quotes.values()
                if q.reserves_cover
            ],
            "live_completed_realized_pnl_usd": self.scoreboard.live_completed_realized_pnl_usd,
            "paper_completed_realized_pnl_usd": self.scoreboard.paper_completed_realized_pnl_usd,
            "live_incomplete_partial_fill_loss_usd": self.scoreboard.live_incomplete_partial_fill_loss_usd,
            "paper_incomplete_partial_fill_loss_usd": self.scoreboard.paper_incomplete_partial_fill_loss_usd,
            "fill_tilt_counts": {
                mid: list(lr.counts) for mid, lr in self.fill_tilt_learners.items() if lr.sample_count > 0
            },
            "known_combo_legs_by_symbol": {
                sym: [list(cl) for cl in legs] for sym, legs in self.known_combo_legs_by_symbol.items() if legs
            },
            "resting_bp_by_venue_instrument": {
                f"{v.value}:{inst}": round(float(val), 6)
                for (v, inst), val in self.resting_bp_by_venue_instrument.items()
                if val > 0.0
            },
            "resting_passive_orders": [
                {
                    "order_id": ro.order_id,
                    "venue": ro.venue.value,
                    "instrument_id": ro.instrument_id,
                    "side": ro.side,
                    "quantity": str(ro.quantity),
                    "limit_price": str(ro.limit_price),
                    "buying_power_usd": round(float(ro.buying_power_usd), 6),
                    "rested_at_ms": ro.rested_at_ms,
                    "policy_id": ro.policy_id,
                    "strategy_family": ro.strategy_family,
                    "is_combo": ro.is_combo,
                    "is_exit": ro.is_exit,
                    "target_lot_id": ro.target_lot_id,
                }
                for ro in self.resting_passive_orders.values()
            ],
        }
        with NamedTemporaryFile("w", encoding="utf-8", dir=p.parent, prefix=f".{p.name}.", delete=False) as out:
            temporary = Path(out.name)
            try:
                json.dump(payload, out, indent=2)
                out.flush()
                os.fsync(out.fileno())
            except BaseException:
                temporary.unlink(missing_ok=True)
                raise
        try:
            temporary.replace(p)
        finally:
            temporary.unlink(missing_ok=True)
        return p

    def load_checkpoint(
        self,
        path: Path | str = Path("data/universal_executor_checkpoint.json"),
        *,
        now_ms: int | None = None,
    ) -> bool:
        """Restore persisted engine state if a checkpoint exists on disk (explicit clock hygiene!)."""
        p = Path(path)
        if not p.exists():
            return False
        try:
            data = json.loads(p.read_text(encoding="utf-8"))
        except Exception:
            return False
        self.session_started_at_ms = int(data.get("session_started_at_ms") or self.session_started_at_ms)
        self.cycle_index = int(data.get("cycle_index") or 0)
        if data.get("baseline_anchored") and data.get("starting_cash_usd") is not None:
            self.scoreboard.starting_cash_usd = float(data["starting_cash_usd"])
            self._baseline_anchored = True
        self.scoreboard.completed_trades_count = int(data.get("completed_trades_count") or 0)
        self.scoreboard.completed_position_realized_pnl_usd = float(data.get("completed_position_realized_pnl_usd") or 0.0)
        self.scoreboard.live_completed_realized_pnl_usd = float(data.get("live_completed_realized_pnl_usd") or 0.0)
        self.scoreboard.paper_completed_realized_pnl_usd = float(data.get("paper_completed_realized_pnl_usd") or 0.0)
        self.scoreboard.incomplete_trades_count = int(data.get("incomplete_trades_count") or 0)
        self.scoreboard.incomplete_partial_fill_loss_usd = float(data.get("incomplete_partial_fill_loss_usd") or 0.0)
        self.scoreboard.live_incomplete_partial_fill_loss_usd = float(data.get("live_incomplete_partial_fill_loss_usd") or 0.0)
        self.scoreboard.paper_incomplete_partial_fill_loss_usd = float(data.get("paper_incomplete_partial_fill_loss_usd") or 0.0)
        self.scoreboard.upfront_fees_paid_usd = float(data.get("upfront_fees_paid_usd") or 0.0)
        self._auto_anchor_baseline = data.get("auto_anchor_baseline", self._auto_anchor_baseline)
        window = data.get("rebate_opening_window_ns")
        if ("rebate_opening_window_ns" not in data and self._auto_anchor_baseline and data.get("baseline_anchored")
                and data.get("session_started_at_ms") and data.get("saved_at_utc")):
            # Earlier checkpoints bound the original read by startup and save time.
            saved = datetime.fromisoformat(data["saved_at_utc"].replace("Z", "+00:00"))
            window = (self.session_started_at_ms * 10**6, (int(saved.timestamp()) + 1) * 10**9 - 1)
        self._rebate_opening_window_ns = tuple(window) if window is not None else None
        if self.creds is not None and self.creds.pmus is not None:
            self.scoreboard.rebate_credit_ranges = ()
            self.scoreboard.rebate_activity_count = None
        amount = data.get("opening_rebate_amount")
        self.scoreboard.opening_rebate_amount = Fraction(amount) if amount is not None else None
        open_pos = data.get("open_positions") or {}
        if isinstance(open_pos, Mapping):
            self.scoreboard._open_positions = dict(open_pos)
            self.scoreboard.open_locked_positions_count = len(self.scoreboard._open_positions)
            self.scoreboard.open_locked_floor_pnl_usd = sum(float(v.get("guaranteed_floor_pnl_usd", 0.0)) for v in self.scoreboard._open_positions.values())
            self.scoreboard.open_locked_bp_usd = sum(float(v.get("buying_power_locked_usd", 0.0)) for v in self.scoreboard._open_positions.values())

        restored_inv: list[InventoryLot] = []
        for item in data.get("owned_inventory") or []:
            if not isinstance(item, Mapping):
                continue
            try:
                c_legs = tuple((str(cl[0]), str(cl[1])) for cl in (item.get("combo_legs") or ()) if len(cl) >= 2)
                restored_inv.append(
                    InventoryLot(
                        venue=VenueKind(item["venue"]),
                        instrument_id=str(item["instrument_id"]),
                        net_qty=Fraction(item["net_qty"]),
                        avg_entry_price=Fraction(item["avg_entry_price"]),
                        is_combo=bool(item.get("is_combo", False)),
                        combo_legs=c_legs,
                        lot_id=str(item.get("lot_id") or ""),
                        acquired_at_ms=int(item.get("acquired_at_ms") or 0),
                    )
                )
            except Exception:
                continue
        if restored_inv:
            self.owned_inventory = restored_inv

        for sym, legs_raw in (data.get("known_combo_legs_by_symbol") or {}).items():
            if isinstance(legs_raw, list):
                parsed = tuple((str(cl[0]), str(cl[1])) for cl in legs_raw if isinstance(cl, (list, tuple)) and len(cl) >= 2)
                if parsed:
                    self.known_combo_legs_by_symbol[str(sym)] = parsed

        for q in data.get("active_rfq_quotes") or []:
            if not isinstance(q, Mapping):
                continue
            try:
                sym_q = str(q["combo_symbol"])
                signed_l = tuple((str(cl[0]), str(cl[1])) for cl in (q.get("combo_signed_legs") or ()) if len(cl) >= 2)
                if not signed_l and sym_q in self.known_combo_legs_by_symbol:
                    signed_l = self.known_combo_legs_by_symbol[sym_q]
                st = ActiveRFQQuoteState(
                    rfq_id=str(q["rfq_id"]),
                    quote_id=str(q["quote_id"]),
                    combo_symbol=sym_q,
                    constituent_leg_ids=frozenset(q.get("constituent_leg_ids") or ()),
                    cover_lot_ids=frozenset(q.get("cover_lot_ids") or ()),
                    rfq_seen_at_ms=int(q["rfq_seen_at_ms"]),
                    quoted_at_ms=int(q["quoted_at_ms"]),
                    buy_price_requester=float(q["buy_price_requester"]),
                    sell_price_requester=float(q["sell_price_requester"]),
                    quantity_contracts=float(q["quantity_contracts"]),
                    is_accelerated=bool(q.get("is_accelerated", False)),
                    state=RFQQuoteLifecycleState(q["state"]),
                    quote_expiry_ms=q.get("quote_expiry_ms"),
                    last_look_deadline_ms=q.get("last_look_deadline_ms"),
                    crossing_timer_deadline_ms=q.get("crossing_timer_deadline_ms"),
                    wire_instruction_id=q.get("wire_instruction_id"),
                    maker_order_id=q.get("maker_order_id"),
                    combo_signed_legs=signed_l,
                    retained_payout_strip=(
                        (
                            tuple((str(cl[0]), str(cl[1])) for cl in q["retained_payout_strip"][0] if len(cl) >= 2),
                            float(q["retained_payout_strip"][1]),
                        )
                        if isinstance(q.get("retained_payout_strip"), (list, tuple))
                        and len(q["retained_payout_strip"]) == 2
                        else None
                    ),
                )
                if signed_l:
                    self.known_combo_legs_by_symbol[st.combo_symbol] = signed_l
                self.compliance.register_quoted_rfq(st)
            except Exception:
                continue

        for mid, cnts in (data.get("fill_tilt_counts") or {}).items():
            if isinstance(cnts, list) and len(cnts) == 2:
                lr = AnytimeFillTiltLearner(num_scenarios=2, alpha=0.05)
                lr.observe_many([0] * int(cnts[0]) + [1] * int(cnts[1]))
                self.fill_tilt_learners[str(mid)] = lr

        for k_rest, val_rest in (data.get("resting_bp_by_venue_instrument") or {}).items():
            if ":" in str(k_rest):
                v_s, inst_s = str(k_rest).split(":", 1)
                try:
                    self.resting_bp_by_venue_instrument[(VenueKind(v_s), inst_s)] = float(val_rest)
                except Exception:
                    continue

        for ro_d in data.get("resting_passive_orders") or []:
            if not isinstance(ro_d, Mapping):
                continue
            try:
                ro_obj = RestingPassiveOrder(
                    order_id=str(ro_d["order_id"]),
                    venue=VenueKind(ro_d["venue"]),
                    instrument_id=str(ro_d["instrument_id"]),
                    side=str(ro_d["side"]),
                    quantity=Fraction(ro_d["quantity"]),
                    limit_price=Fraction(ro_d["limit_price"]),
                    buying_power_usd=float(ro_d["buying_power_usd"]),
                    rested_at_ms=int(ro_d.get("rested_at_ms") or 0),
                    policy_id=str(ro_d.get("policy_id") or ""),
                    strategy_family=str(ro_d.get("strategy_family") or "shared_bp_orthogonal_maker"),
                    is_combo=bool(ro_d.get("is_combo", False)),
                    is_exit=bool(ro_d.get("is_exit", False)),
                    target_lot_id=str(ro_d.get("target_lot_id") or ""),
                )
                self.resting_passive_orders[ro_obj.order_id] = ro_obj
            except Exception:
                continue
        if self.resting_passive_orders:
            self._recompute_resting_bp_by_venue_instrument()

        if now_ms is not None:
            self.compliance.expire_stale_quotes(now_ms)
        return True

    def record_realized_fill_markout(
        self,
        *,
        market_id: str,
        fill_side: str,
        fill_price: float,
        post_fill_mid: float,
        spread: float,
    ) -> bool:
        """Update Pillar 5 `AnytimeFillTiltLearner` STRICTLY from genuine realized passive fills!

        Unconditional polling midpoint drift is NEVER fill-conditional adverse selection and MUST NOT
        update `self.fill_tilt_learners`. Scenario `0` = favorable post-fill markout; `1` = adverse selection.
        """
        if not market_id or float(spread) < 0.01:
            return False
        if fill_side == "buy_yes":
            favorable = float(post_fill_mid) >= float(fill_price)
        elif fill_side == "sell_yes":
            favorable = float(post_fill_mid) <= float(fill_price)
        else:
            return False
        lr = self.fill_tilt_learners.get(market_id)
        if lr is None:
            lr = AnytimeFillTiltLearner(num_scenarios=2, alpha=0.05)
            self.fill_tilt_learners[market_id] = lr
        lr.observe(0 if favorable else 1)
        return True

    def observe_snapshot_midpoints_diagnostic(self, snapshot_markets: Sequence[Any]) -> int:
        """Strictly diagnostic midpoint tracker — NEVER feeds `AnytimeFillTiltLearner` or `EMPIRICAL_CALIBRATED`!"""
        observed = 0
        for m in snapshot_markets:
            mid = getattr(m, "market_id", "")
            mp = getattr(m, "midpoint", None)
            if mid and mp is not None:
                self._last_observed_mid_by_market[mid] = float(mp)
                observed += 1
        return observed

    def append_equity_history(self, path: Path | str = Path("data/universal_equity_history.jsonl")) -> Path:
        """Append one timestamped Stage 3 equity & cash-reconciliation snapshot for `webapp.py`."""
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        pmus_bp = float(self.free_bp_by_venue.get(VenueKind.PMUS, 0.0))
        kalshi_bp = float(self.free_bp_by_venue.get(VenueKind.KALSHI, 0.0))
        locked_bp = float(self.last_reconciliation.locked_open_buying_power_usd) if self.last_reconciliation else self.scoreboard.open_locked_bp_usd
        total_eq = round(pmus_bp + kalshi_bp + locked_bp, 4)
        row = {
            "ts_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "cycle": self.cycle_index,
            "execution_mode": self.execution_mode.value,
            "is_live_armed": self._armed,
            "pmus_usd": round(pmus_bp, 4),
            "kalshi_usd": round(kalshi_bp, 4),
            "locked_bp_usd": round(locked_bp, 4),
            "total_usd": total_eq,
            "starting_cash_usd": round(self.scoreboard.starting_cash_usd, 4),
            "net_strategy_pnl_usd": round(
                self.scoreboard.completed_position_realized_pnl_usd - self.scoreboard.incomplete_partial_fill_loss_usd, 4
            ),
            "unattributed_cash_drift_ranges_usd": self.last_reconciliation.unattributed_cash_drift_ranges_usd if self.last_reconciliation else (),
            "unattributed_cash_drift_usd": (
                self.last_reconciliation.unattributed_cash_drift_usd if self.last_reconciliation else None
            ),
        }
        with p.open("a", encoding="utf-8") as fh:
            fh.write(json.dumps(row) + "\n")
        return p

    # ------------------------------------------------------------------ #
    # Dashboard / Telemetry Export (`data/universal_executor_state.json`)
    # ------------------------------------------------------------------ #

    def export_state_dict(self) -> dict[str, Any]:
        pmus_bp = float(self.free_bp_by_venue.get(VenueKind.PMUS, 0.0))
        kalshi_bp = float(self.free_bp_by_venue.get(VenueKind.KALSHI, 0.0))
        locked_bp = float(self.last_reconciliation.locked_open_buying_power_usd) if self.last_reconciliation else self.scoreboard.open_locked_bp_usd
        total_eq = round(pmus_bp + kalshi_bp + locked_bp, 4)
        return {
            "updated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "cycle_index": self.cycle_index,
            "execution_mode": self.execution_mode.value,
            "is_live_armed": self._armed,
            "kill_switch_tripped": self.risk.kill_switch_tripped,
            "kill_reason": self.risk.kill_reason,
            "starting_total_usd": round(self.scoreboard.starting_cash_usd, 4),
            "current_total_usd": total_eq,
            "hard_reserve_floor_usd": round(float(self.risk.hard_equity_floor), 4),
            "free_bp_by_venue": {v.value: round(val, 4) for v, val in self.free_bp_by_venue.items()},
            "resting_order_notional_total_usd": round(sum(self.resting_bp_by_venue_instrument.values()), 4),
            "resting_passive_orders_count": len(self.resting_passive_orders),
            "online_dealership_dual_capital_lambda": round(self.online_dealership_dual.theta.get("capital", 0.0), 6),
            "resting_bp_by_venue_instrument": {
                f"{v.value}:{inst}": round(val, 4)
                for (v, inst), val in self.resting_bp_by_venue_instrument.items()
                if val > 0.0
            },
            "owned_inventory_count": len(self.owned_inventory),
            "owned_inventory": [
                {
                    "venue": l.venue.value,
                    "instrument_id": l.instrument_id,
                    "net_qty": round(float(l.net_qty), 4),
                    "avg_entry_price": round(float(l.avg_entry_price), 4),
                    "is_combo": l.is_combo,
                    "lot_id": l.lot_id,
                    "acquired_at_ms": l.acquired_at_ms,
                }
                for l in self.owned_inventory
            ],
            "active_rfq_quotes_count": sum(1 for q in self.compliance.quotes.values() if q.is_information_barrier_active),
            "active_rfq_quotes": [
                {
                    "rfq_id": q.rfq_id,
                    "quote_id": q.quote_id,
                    "combo_symbol": q.combo_symbol,
                    "state": q.state.value,
                    "maker_bid_price": q.sell_price_requester,
                    "maker_ask_price": q.buy_price_requester,
                    "quantity_contracts": q.quantity_contracts,
                    "constituent_legs_count": len(q.constituent_leg_ids),
                }
                for q in self.compliance.quotes.values()
                if q.is_information_barrier_active
            ],
            "rule_5_3_n_blocked_violations": len(self.compliance.blocked_violations),
            "last_cycle_telemetry": dict(self.last_cycle_telemetry),
            "scoreboard": self.scoreboard.summary_dict(),
            "reconciliation": asdict(self.last_reconciliation) if self.last_reconciliation is not None else None,
            "recent_receipts": [
                {
                    "policy_id": r.policy_id,
                    "strategy_family": r.strategy_family,
                    "accepted": r.accepted,
                    "dry_run": r.dry_run,
                    "status": r.status,
                    "expected_settlement_floor_usd": r.expected_settlement_floor_usd,
                    "realized_or_simulated_pnl_usd": r.realized_or_simulated_pnl_usd,
                    "upfront_fees_usd": r.upfront_fees_usd,
                    "disputed_fee_amounts_usd": r.disputed_fee_amounts_usd,
                    "buying_power_used_usd": r.buying_power_used_usd,
                    "pending_instruction_id": r.pending_instruction_id,
                    "resting_order_notional_usd": r.resting_order_notional_usd,
                    "block_reason": r.block_reason,
                }
                for r in self.receipts[-40:]
            ],
        }

    def export_state_json(self, path: Path | str = Path("data/universal_executor_state.json")) -> Path:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(self.export_state_dict(), indent=2), encoding="utf-8")
        return p


def load_recurring_rfq_hot_slugs(
    tape_db_path: Path | None,
    *,
    max_slugs: int = 80,
) -> list[str]:
    """Read top recurring historical RFQ straight-leg slugs from SQLite so PMUS WS hydrates 100% of them in one batch."""
    if tape_db_path is None or not tape_db_path.exists() or max_slugs <= 0:
        return []
    import sqlite3

    freq: dict[str, int] = {}
    try:
        conn = sqlite3.connect(str(tape_db_path))
        for (legs_js,) in conn.execute("SELECT legs_json FROM rfqs WHERE legs_json IS NOT NULL"):
            try:
                parsed = json.loads(legs_js)
            except Exception:
                continue
            for l in parsed:
                sym = str(l.get("symbol") or "")
                if sym:
                    freq[sym] = freq.get(sym, 0) + 1
        conn.close()
    except Exception:
        return []
    return [s for s, _ in sorted(freq.items(), key=lambda kv: kv[1], reverse=True)[:max_slugs]]


def aggregate_public_rfq_cover_demand(
    *,
    snapshot_rfqs: Sequence[Any],
    snapshot_rfq_trades: Sequence[Any],
    tape_db_path: Path | None = None,
    ingestor: Any | None = None,
    snapshot_books_by_id: Mapping[str, OrderBookLadder] | None = None,
    snapshot_captured_at_ms: int | None = None,
    max_alignment_window_ms: int = 1_800_000,  # 30 minutes max timestamp drift for contemporaneous book alignment!
    max_direct_hydrate: int = 15,
) -> dict[str, PublicCoverDemandEvidence]:
    """Build signed-leg `(market_id, side)` public RFQ demand evidence with TIMESTAMP- & SIDE-ALIGNED hit rates!

    Epistemic guarantees:
    1. Preserves exact `executed_at_ms` and `aggressor_side` on every trade print; excludes requester-SELL
       prints (`SELL`/`SIDE_SELL`) when estimating combo-ASK cover-sale demand!
    2. Computes `public_print_alignment_rate` STRICTLY by comparing each requester-BUY combo print at `executed_at_ms`
       against a contemporaneous straight-leg book (`|book_ts_ms - executed_at_ms| <= max_alignment_window_ms`)
       — NEVER comparing stale historical prints against one latest book to fabricate `EMPIRICAL_CALIBRATED`!
    3. Reuses already WS-hydrated `snapshot_books_by_id` first (ZERO duplicate REST calls!).
    """
    import sqlite3

    snap_ts = snapshot_captured_at_ms if snapshot_captured_at_ms is not None else int(time.time() * 1000)
    combo_to_signed_legs: dict[str, list[tuple[str, str]]] = {}
    rfq_freq_by_signed_leg: dict[tuple[str, str], int] = {}
    # Current live reference book per market_id -> (bid, ask, bq, aq)
    leg_ref_book: dict[str, tuple[Fraction, Fraction, Fraction, Fraction]] = {}
    # Timestamped straight-leg book history per market_id -> list[(ts_ms, bid, ask)] for contemporaneous alignment!
    leg_books_timed: dict[str, list[tuple[int, float, float]]] = {}

    if snapshot_books_by_id:
        for mid, bk in snapshot_books_by_id.items():
            if bk is not None and bk.bids and bk.asks:
                bb, ba = bk.bids[0].price, bk.asks[0].price
                leg_ref_book[mid] = (bb, ba, bk.bids[0].quantity, bk.asks[0].quantity)
                leg_books_timed.setdefault(mid, []).append((snap_ts, float(bb), float(ba)))

    for r in snapshot_rfqs:
        sym = getattr(r, "combo_symbol", "")
        legs = getattr(r, "legs", ())
        obs_ts = int(getattr(r, "observed_at_ms", 0) or snap_ts)
        s_legs: list[tuple[str, str]] = []
        for l in legs:
            mid = getattr(l, "market_id", "")
            side = str(getattr(l, "side", "SIDE_BUY") or "SIDE_BUY")
            if mid:
                s_legs.append((mid, side))
                rfq_freq_by_signed_leg[(mid, side)] = rfq_freq_by_signed_leg.get((mid, side), 0) + 1
                bb = getattr(l, "best_bid", None)
                ba = getattr(l, "best_ask", None)
                if bb is not None and ba is not None:
                    if mid not in leg_ref_book:
                        leg_ref_book[mid] = (bb, ba, getattr(l, "bid_qty", Fraction(0)), getattr(l, "ask_qty", Fraction(0)))
                    leg_books_timed.setdefault(mid, []).append((obs_ts, float(bb), float(ba)))
        if sym and s_legs:
            combo_to_signed_legs[sym] = s_legs

    def _is_requester_sell(agg_side: str) -> bool:
        s = (agg_side or "").upper()
        return ("SELL" in s) and ("BUY" not in s)

    # Preserve exact (combo_symbol, price, qty, executed_at_ms, aggressor_side) deduplicated by `trade_id`
    seen_trade_ids: set[str] = set()
    prints: list[tuple[str, float, float, int, str]] = []
    for tr in snapshot_rfq_trades:
        sym = str(getattr(tr, "combo_symbol", "") or "")
        qty_d = getattr(tr, "qty_decimal", 0)
        if not sym or qty_d <= 0:
            continue
        tid = str(getattr(tr, "trade_id", "") or "")
        if tid:
            if tid in seen_trade_ids:
                continue
            seen_trade_ids.add(tid)
        m_legs = getattr(tr, "matched_legs", ()) or ()
        if m_legs and sym not in combo_to_signed_legs:
            combo_to_signed_legs[sym] = [(str(m_id), str(sd or "SIDE_BUY")) for m_id, sd in m_legs if m_id]
        prints.append(
            (
                sym,
                float(tr.price),
                float(qty_d),
                int(getattr(tr, "executed_at_ms", 0) or 0),
                str(getattr(tr, "aggressor_side", "") or ""),
            )
        )

    if tape_db_path is not None and tape_db_path.exists():
        try:
            conn = sqlite3.connect(str(tape_db_path))
            tables = {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}

            def _decode_legs(raw_js: str | None) -> list[tuple[str, str]]:
                if not raw_js:
                    return []
                try:
                    parsed = json.loads(raw_js)
                except Exception:
                    return []
                out_l: list[tuple[str, str]] = []
                for l in parsed:
                    if isinstance(l, dict):
                        mid = str(l.get("symbol") or "")
                        sd = str(l.get("side") or "")
                        if mid and sd in ("SIDE_BUY", "SIDE_SELL"):
                            out_l.append((mid, sd))
                return out_l

            if "combo_symbols" in tables:
                for sym, legs_js in conn.execute("SELECT combo_symbol, legs_json FROM combo_symbols WHERE legs_json IS NOT NULL"):
                    if not sym or sym in combo_to_signed_legs:
                        continue
                    s_legs_c = _decode_legs(legs_js)
                    if s_legs_c:
                        combo_to_signed_legs[str(sym)] = s_legs_c

            seen_rfqs = {str(r.rfq_id) for r in snapshot_rfqs}
            for rid, sym, legs_js in conn.execute(
                "SELECT r.rfq_id, r.combo_symbol, r.legs_json FROM rfqs r JOIN snapshots s USING(snapshot_id) "
                "WHERE r.legs_json IS NOT NULL AND s.captured_at_ms <= ?",
                (snap_ts,),
            ):
                if not sym or rid in seen_rfqs:
                    continue
                seen_rfqs.add(rid)
                s_legs_db = _decode_legs(legs_js)
                if s_legs_db:
                    combo_to_signed_legs.setdefault(str(sym), s_legs_db)
                    for lit in s_legs_db:
                        rfq_freq_by_signed_leg[lit] = rfq_freq_by_signed_leg.get(lit, 0) + 1

            if "rfq_trades" in tables:
                t_cols = {r[1] for r in conn.execute("PRAGMA table_info(rfq_trades)").fetchall()}
                legs_col = "matched_legs_json" if "matched_legs_json" in t_cols else "NULL"
                for tid, sym, px, qty, ex_ts, agg_s, m_js in conn.execute(
                    f"SELECT trade_id, combo_symbol, price, qty_decimal, executed_at_ms, aggressor_side, {legs_col} "
                    "FROM rfq_trades WHERE executed_at_ms <= ?",
                    (snap_ts,),
                ):
                    if m_js and sym and sym not in combo_to_signed_legs:
                        dec_l = _decode_legs(m_js)
                        if dec_l:
                            combo_to_signed_legs[str(sym)] = dec_l
                    tid_s = str(tid or "")
                    if tid_s and tid_s in seen_trade_ids:
                        continue
                    if sym and px and qty and qty > 0:
                        if tid_s:
                            seen_trade_ids.add(tid_s)
                        prints.append((str(sym), float(px), float(qty), int(ex_ts or 0), str(agg_s or "")))

            # Only a capture with a known publication clock can supply an as-of book.
            conn.execute("CREATE TEMP TABLE IF NOT EXISTS demand_markets(id TEXT PRIMARY KEY)")
            conn.execute("DELETE FROM demand_markets")
            mids_needed = {m for legs in combo_to_signed_legs.values() for m, _ in legs}
            if mids_needed:
                conn.executemany("INSERT OR IGNORE INTO demand_markets VALUES (?)", ((mid,) for mid in mids_needed))
                completion_expr = _tape_publication_clock(conn)
                executable_expr = _tape_executable_market(conn)
                for mid, b, a, bq, aq, cap_ts in conn.execute(
                    f"""
                    WITH observed AS (
                        SELECT snapshot_id,
                               {completion_expr} AS available
                        FROM snapshots
                        WHERE captured_at_ms <= ?
                    )
                    SELECT m.market_id, m.bid, m.ask, m.bid_qty, m.ask_qty, s.available
                    FROM markets m
                    JOIN observed s USING(snapshot_id)
                    JOIN demand_markets d ON d.id = m.market_id
                    WHERE m.venue = 'pmus' AND m.bid > 0 AND m.bid < m.ask AND m.ask < 1 AND s.available <= ? AND {executable_expr}
                    ORDER BY s.available DESC
                    """,
                    (snap_ts, snap_ts),
                ):
                    mid_s = str(mid)
                    if mid_s not in leg_ref_book:
                        leg_ref_book[mid_s] = (
                            Fraction(str(b)),
                            Fraction(str(a)),
                            Fraction(str(bq or 0)),
                            Fraction(str(aq or 0)),
                        )
                    if cap_ts:
                        leg_books_timed.setdefault(mid_s, []).append((int(cap_ts), float(b), float(a)))
            conn.close()
        except Exception:
            pass

    # Resolve any still-unmatched `combo_symbol`s via `GET /v1/rfqs?symbol=<sym>&limit=1` when an ingestor is supplied
    if ingestor is not None and max_direct_hydrate > 0 and hasattr(ingestor, "resolve_combo_legs_by_symbol"):
        unmatched_print_syms = list(
            dict.fromkeys(sym for sym, _, _, _, agg_s in prints if sym and sym not in combo_to_signed_legs and not _is_requester_sell(agg_s))
        )[: max(0, int(max_direct_hydrate))]
        for sym in unmatched_print_syms:
            try:
                resolved = ingestor.resolve_combo_legs_by_symbol(sym)
                if resolved:
                    combo_to_signed_legs[sym] = list(resolved)
            except Exception:
                continue

    # Filter strictly to requester-BUY (or unspecified side when exchange omits aggressorSide); EXCLUDE requester-SELL!
    by_signed_leg: dict[tuple[str, str], list[tuple[float, float, int, str, tuple[tuple[str, str], ...]]]] = {}
    for sym, px, qty, ex_ts, agg_s in prints:
        if _is_requester_sell(agg_s):
            continue
        s_legs_t = tuple(combo_to_signed_legs.get(sym, ()))
        for mid, side in s_legs_t:
            by_signed_leg.setdefault((mid, side), []).append((px, qty, ex_ts, sym, s_legs_t))

    if ingestor is not None and max_direct_hydrate > 0:
        ranked_mids = sorted(
            set(by_signed_leg.keys()) | set(rfq_freq_by_signed_leg.keys()),
            key=lambda ms: (len(by_signed_leg.get(ms, ())), rfq_freq_by_signed_leg.get(ms, 0)),
            reverse=True,
        )
        hydrated_n = 0
        seen_hydrate: set[str] = set()
        for mid, _ in ranked_mids:
            if hydrated_n >= max_direct_hydrate:
                break
            if mid in leg_ref_book or mid in seen_hydrate:
                continue
            seen_hydrate.add(mid)
            try:
                received = ingestor.fetch_pmus_book(mid)
                if received is not None and received.raw_ladder.bids and received.raw_ladder.asks:
                    bk = received.raw_ladder
                    bb, ba = bk.bids[0].price, bk.asks[0].price
                    leg_ref_book[mid] = (bb, ba, bk.bids[0].quantity, bk.asks[0].quantity)
                    leg_books_timed.setdefault(mid, []).append((received.recv_ts_ms, float(bb), float(ba)))
                    hydrated_n += 1
            except Exception:
                continue

    def _contemporaneous_book(mid: str, trade_ts_ms: int) -> tuple[float, float] | None:
        if trade_ts_ms <= 0:
            return None
        hist = leg_books_timed.get(mid)
        if not hist:
            return None
        best_dt: int | None = None
        best_ba: tuple[float, float] | None = None
        for ts_ms, b_f, a_f in hist:
            dt = trade_ts_ms - ts_ms
            if 0 <= dt <= max_alignment_window_ms and (best_dt is None or dt < best_dt):
                best_dt = dt
                best_ba = (b_f, a_f)
        return best_ba

    out: dict[str, PublicCoverDemandEvidence] = {}
    for (mid, side), rows in by_signed_leg.items():
        tot_q = sum(q for _, q, _, _, _ in rows)
        if tot_q <= 0.0:
            continue
        vwap = sum(p * q for p, q, _, _, _ in rows) / tot_q
        bk_tuple = leg_ref_book.get(mid)
        bb = bk_tuple[0] if bk_tuple else None
        ba = bk_tuple[1] if bk_tuple else None
        bq = bk_tuple[2] if bk_tuple else Fraction(0)
        aq = bk_tuple[3] if bk_tuple else Fraction(0)

        aligned_n = 0
        aligned_hits = 0
        # Pillar 9 Theorem 9.1 causal multi-wave state-price packing across distinct `k >= 2` claims:
        # Aggregate causally aligned claims per unique combo_symbol (keeping causal VWAP & best fee)
        aligned_claims_by_sym: dict[str, tuple[tuple[tuple[str, str], ...], float, float, float]] = {}
        aligned_cov_costs: list[float] = []
        for px, qty_r, ex_ts, sym_r, s_legs_r in rows:
            aligned_ba = _contemporaneous_book(mid, ex_ts)
            if aligned_ba is None:
                continue
            aligned_n += 1
            a_bid, a_ask = aligned_ba
            cover_cost = a_bid if side == "SIDE_BUY" else (1.0 - a_ask)
            aligned_cov_costs.append(cover_cost)
            c_fee = float(
                PMUS_EMPIRICAL_FEES.maker_fee(
                    Fraction(min(0.9999, max(0.0001, px))).limit_denominator(10_000),
                    Fraction(1),
                    is_combo=True,
                )
            )
            if px > cover_cost + c_fee + 0.005:
                aligned_hits += 1
            if len(s_legs_r) >= 2:
                prev = aligned_claims_by_sym.get(sym_r)
                if prev is None:
                    aligned_claims_by_sym[sym_r] = (s_legs_r, px * qty_r, qty_r, c_fee * qty_r)
                else:
                    aligned_claims_by_sym[sym_r] = (
                        prev[0],
                        prev[1] + px * qty_r,
                        prev[2] + qty_r,
                        prev[3] + c_fee * qty_r,
                    )

        emp_hit = max(0.01, min(0.99, aligned_hits / float(aligned_n))) if aligned_n > 0 else None

        mw_state_val = 0.0
        mw_packed_cnt = 0
        mw_aligned_cnt = 0
        mw_cal_hit: float | None = None
        if len(aligned_claims_by_sym) >= 2 and aligned_cov_costs:
            ref_cov_cost = (
                (float(bb) if side == "SIDE_BUY" else (1.0 - float(ba)))
                if (bb is not None and ba is not None)
                else (sum(aligned_cov_costs) / len(aligned_cov_costs))
            )
            claim_specs = [
                DealershipClaimSpec(
                    claim_id=sym_k,
                    signed_legs=legs_k,
                    price=px_q / max(1e-9, q_sum),
                    fee=fee_q / max(1e-9, q_sum),
                    max_qty=1.0,
                )
                for sym_k, (legs_k, px_q, q_sum, fee_q) in aligned_claims_by_sym.items()
            ]
            mw_val = evaluate_parent_multiwave_state_price_demand(
                parent_literal=(mid, side),
                parent_unit_cost=ref_cov_cost,
                observed_claims=claim_specs,
            )
            mw_state_val = mw_val.state_price_value_per_unit
            mw_packed_cnt = mw_val.packed_claim_count
            if mw_packed_cnt >= 2 and mw_val.multiwave_net_surplus_per_unit > 0.005:
                packed_set = set(mw_val.packed_claim_ids)
                # Count strictly causal aligned prints belonging to clearing multi-wave pack claims
                mw_aligned_cnt = aligned_n
                packed_print_hits = sum(
                    1
                    for _, _, ex_ts, sym_r, _ in rows
                    if sym_r in packed_set and _contemporaneous_book(mid, ex_ts) is not None
                )
                if mw_aligned_cnt > 0:
                    mw_cal_hit = round(max(0.01, min(0.99, packed_print_hits / float(mw_aligned_cnt))), 6)

        out[f"{mid}::{side}"] = PublicCoverDemandEvidence(
            market_id=mid,
            side=side,
            vwap_combo_price=round(vwap, 6),
            observed_print_count=aligned_n,  # Strictly timestamp- & side-aligned prints earn calibration!
            observed_total_qty=round(tot_q, 4),
            public_print_alignment_rate=round(emp_hit, 6) if emp_hit is not None else None,
            observed_rfq_count=max(rfq_freq_by_signed_leg.get((mid, side), 0), len(rows)),
            best_bid=bb,
            best_ask=ba,
            bid_qty=bq,
            ask_qty=aq,
            multiwave_state_price_value_usd=round(mw_state_val, 6),
            multiwave_packed_claim_count=mw_packed_cnt,
            multiwave_aligned_pack_count=mw_aligned_cnt,
            multiwave_print_alignment_rate=mw_cal_hit,
        )
    return out


def estimate_public_print_price_ranges(
    *,
    snapshot_rfqs: Sequence[LiveRFQObservation],
    snapshot_rfq_trades: Sequence[PublicRFQTradePrint] = (),
    tape_db_path: Path | str | None = None,
    min_prints: int = 3,
    confidence_alpha: float = 0.05,
) -> dict[str, tuple[float, float]]:
    """Derive finite-sample evidenced continuation-value bounds `[V_lo, V_hi]` from multi-print combo history.

    ZERO point-collapse & ZERO invented constants:
    - NEVER collapses a single historical print (or `< min_prints` prints) into a zero-width point interval!
      Combos with `< min_prints` observations are omitted cleanly so `price_covered_rfq_two_sided` uses the
      honest model-free Fréchet envelope `[max(0, frechet_lo), frechet_hi]` and surfaces `tighten_residual_continuation_range`.
    - When `n >= min_prints` observations exist across the exact `combo_symbol`, computes the size-weighted
      mean and widens strictly by `eps = min(hoeffding_eps, empirical_bernstein_eps)` (always `> 0`,
      monotonically tightening only as genuinely independent print evidence accumulates!).
    """
    import sqlite3

    # Store `(price, qty)` observations per combo_symbol
    prints_by_symbol: dict[str, list[tuple[float, float]]] = {}
    seen_trade_ids: set[str] = set()
    for tr in snapshot_rfq_trades:
        if tr.combo_symbol and Fraction(0) < tr.price < Fraction(1):
            tid = tr.trade_id or f"{tr.combo_symbol}:{tr.executed_at_ms}:{tr.price}"
            if tid in seen_trade_ids:
                continue
            seen_trade_ids.add(tid)
            prints_by_symbol.setdefault(tr.combo_symbol, []).append((float(tr.price), max(0.01, float(tr.qty_decimal))))

    if tape_db_path is not None and Path(tape_db_path).exists():
        try:
            conn = sqlite3.connect(str(tape_db_path))
            tbl = conn.execute("SELECT name FROM sqlite_master WHERE type='table' AND name='rfq_trades'").fetchone()
            if tbl is not None:
                tcols = {str(r[1]) for r in conn.execute("PRAGMA table_info(rfq_trades)").fetchall()}
                qty_col = "qty_decimal" if "qty_decimal" in tcols else ("quantity" if "quantity" in tcols else "1.0")
                for row in conn.execute(f"SELECT trade_id, combo_symbol, price, {qty_col}, executed_at_ms FROM rfq_trades WHERE price > 0 AND price < 1"):
                    tid = str(row[0] or f"{row[1]}:{row[4]}:{row[2]}")
                    if row[1] and tid not in seen_trade_ids:
                        seen_trade_ids.add(tid)
                        prints_by_symbol.setdefault(str(row[1]), []).append((float(row[2]), max(0.01, float(row[3] or 1.0))))
            conn.close()
        except Exception:
            pass

    alpha = max(1e-6, min(0.5, float(confidence_alpha)))
    req_n = max(2, int(min_prints))
    out: dict[str, tuple[float, float]] = {}
    for r in snapshot_rfqs:
        obs = prints_by_symbol.get(r.combo_symbol)
        if not obs or len(obs) < req_n:
            continue
        n = len(obs)
        pxs = [p for p, _ in obs]
        w_sum = sum(q for _, q in obs)
        mu = sum(p * q for p, q in obs) / max(1e-9, w_sum)
        var = sum((p - mu) ** 2 for p in pxs) / max(1, n - 1)
        hoeff_eps = math.sqrt(math.log(2.0 / alpha) / (2.0 * n))
        eb_eps = math.sqrt(2.0 * var * math.log(3.0 / alpha) / n) + (3.0 * math.log(3.0 / alpha) / n)
        eps = min(hoeff_eps, eb_eps)
        lo = max(0.0, min(min(pxs), mu - eps))
        hi = min(1.0, max(max(pxs), mu + eps))
        if hi <= lo:
            hi = min(1.0, lo + max(1e-4, eps))
        out[r.rfq_id] = (round(lo, 6), round(hi, 6))
        out[r.combo_symbol] = (round(lo, 6), round(hi, 6))
    return out


def estimate_successor_residual_bounds(
    *,
    owned_inventory: Sequence[InventoryLot],
    snapshot_rfqs: Sequence[LiveRFQObservation],
    snapshot_books_by_id: Mapping[str, OrderBookLadder] | None = None,
    empirical_combo_bounds_by_signed_legs: Mapping[frozenset[tuple[str, str]], tuple[float, float]] | None = None,
    committed_obligations: Sequence[CommittedComboObligation] = (),
    entailment_graph: EntailmentCoverGraph | None = None,
) -> dict[str, tuple[float, float]]:
    """General `k >= 2` model-free successor-residual bounds `(V_res_lo, V_res_hi)` delegating
    directly to `signed_parent_residual_bounds` (`retained_parent_payoff_iff_joint_delivery`,
    ZERO `len == 2` cap and ZERO duplicate residual logic!).
    """
    from semarb.growth.coverable_policy import signed_parent_residual_bounds

    books = snapshot_books_by_id or {}
    emp_map = empirical_combo_bounds_by_signed_legs or {}
    parent_groups: dict[frozenset[tuple[str, str]], list[InventoryLot]] = {}
    for l in owned_inventory:
        if l.venue is not VenueKind.PMUS or l.net_qty == 0:
            continue
        if l.is_combo:
            if l.net_qty > 0 and l.combo_legs:
                parent_groups.setdefault(frozenset(l.combo_legs), []).append(l)
        else:
            lit = (l.instrument_id, "SIDE_BUY" if l.net_qty > 0 else "SIDE_SELL")
            parent_groups.setdefault(frozenset((lit,)), []).append(l)

    out: dict[str, tuple[float, float]] = {}
    for r in snapshot_rfqs:
        signed_legs = tuple(
            (l.market_id, "SIDE_SELL" if "SELL" in str(l.side).upper() else "SIDE_BUY")
            for l in r.legs
            if l.market_id
        )
        if len(signed_legs) < 2:
            continue
        child_set = frozenset(signed_legs)
        q_req = float(r.order_qty_contracts) if (r.order_qty_contracts is not None and r.order_qty_contracts > 0) else 1.0
        best_bounds: tuple[float, float] | None = None
        for p_set, p_lots in parent_groups.items():
            if not (p_set < child_set):
                continue
            res = signed_parent_residual_bounds(
                p_lots,
                signed_legs,
                q_req,
                books,
                owned_inventory=owned_inventory,
                committed_obligations=committed_obligations,
                entailment_graph=entailment_graph,
            )
            if res is None:
                continue
            lo_cand, hi_cand, avail = res
            if avail <= 1e-6:
                continue
            if len(signed_legs) == 2 and len(p_set) == 1:
                p_lit = next(iter(p_set))
                other_lit = next(iter(child_set - p_set))
                comp_key = frozenset((p_lit, (other_lit[0], "SIDE_SELL" if other_lit[1] == "SIDE_BUY" else "SIDE_BUY")))
                if comp_key in emp_map:
                    avail_ratio = max(0.0, min(1.0, avail / max(1e-9, q_req)))
                    e_lo, e_hi = emp_map[comp_key]
                    lo_cand = max(lo_cand, max(0.0, float(e_lo)) * avail_ratio)
                    hi_cand = max(lo_cand, min(hi_cand, min(1.0, float(e_hi)) * avail_ratio))
            if round(lo_cand, 6) > 0.0:
                if best_bounds is None or lo_cand > best_bounds[0]:
                    best_bounds = (round(lo_cand, 6), round(hi_cand, 6))
        if best_bounds is not None:
            out[r.rfq_id] = best_bounds
            out[r.combo_symbol] = best_bounds
    return out


@dataclass(frozen=True, slots=True)
class CausalSingleBankrollArmReport:
    """Brutally honest full-denominator report for ONE policy arm on ONE continuing bankroll.

    Every trade runs strictly through the canonical `UniversalExecutionEngine` (`PAPER_ONLY`),
    `price_covered_rfq_two_sided`, `signed_parent_residual_bounds`, `Rule53nComplianceGuard`,
    and `MonetaryScoreboard` — ZERO parallel simulators and ZERO unattributed cash drift!
    """

    arm_name: str
    starting_bankroll_usd: float
    ending_free_bp_usd: float
    ending_locked_bp_usd: float
    max_conservation_drift_usd: float
    passive_orders_rested: int
    passive_orders_filled: int
    passive_orders_auto_canceled: int
    acquired_lots_count: int
    acquired_cost_basis_usd: float
    acquisition_upfront_fees_usd: float
    clearing_prints_total: int
    wave1_fills: int
    wave2_plus_fills: int
    k2_fills: int
    k3_plus_fills: int
    customer_net_proceeds_at_our_ask_usd: float
    customer_net_proceeds_at_pub_print_usd: float
    combo_maker_fees_usd: float
    gross_rfq_collateral_locked_usd: float
    completed_multiwave_lots_count: int
    completed_multiwave_guaranteed_floor_usd: float
    full_denominator_unconditional_floor_usd: float
    unencumbered_end_liquidation_value_usd: float
    full_denominator_marked_with_unencumbered_exit_usd: float
    breakeven_customer_acceptance_prob_avg: float | None
    online_dual_final_lambda: float
    online_dual_regret_vs_zero_ref: float
    online_dual_regret_theorem_bound: float
    customer_acceptance_unobserved: bool = True
    passive_exits_rested: int = 0
    passive_exits_filled: int = 0
    passive_exit_realized_pnl_usd: float = 0.0
    passive_exit_bp_released_usd: float = 0.0


@dataclass(frozen=True, slots=True)
class CausalSingleBankrollReplayReport:
    """Side-by-side single-bankroll replay over time-stamped market publications."""

    tape_db_path: str
    full_coverage_snapshots_count: int
    market_snapshots_count: int
    train_snapshots_count: int
    eval_snapshots_count: int
    eval_window_start_ms: int
    eval_window_end_ms: int
    eval_duration_minutes: float
    eval_public_buy_prints_total: int
    eval_public_buy_prints_with_signed_legs: int
    eval_public_buy_prints_k3_plus: int
    starting_bankroll_usd: float
    arms: Mapping[str, CausalSingleBankrollArmReport]


def _tape_publication_clock(conn: sqlite3.Connection) -> str:
    columns = {col[1] for col in conn.execute("PRAGMA table_info(snapshots)")}
    legacy = "json_extract(coverage_json, '$.capture_completed_at_ms')" if "coverage_json" in columns else "NULL"
    return f"COALESCE(available_at_ms, {legacy})" if "available_at_ms" in columns else legacy


def _tape_executable_market(conn: sqlite3.Connection) -> str:
    columns = {col[1] for col in conn.execute("PRAGMA table_info(markets)")}
    if "listing_hash" not in columns:
        return "1"
    return ("(m.listing_hash IS NULL OR EXISTS (SELECT 1 FROM listing_versions v "
            "WHERE v.listing_hash=m.listing_hash AND json_extract(v.terms_json,'$.executable')=1))")


def run_causal_single_bankroll_replay(
    tape_db_path: Path | str,
    *,
    starting_bankroll_usd: float = 155.4499,
    max_standalone_drawdown_usd: float = 10.0,
    max_parents_to_target: int = 12,
    per_parent_notional_cap_usd: float = 10.0,
    train_snapshot_fraction: float = 0.5,
) -> CausalSingleBankrollReplayReport:
    """Canonical zero-lookahead single-bankroll causal replay through `UniversalExecutionEngine`.

    Compares three arms on IDENTICAL recorded snapshots, IDENTICAL books, IDENTICAL chronological
    `k >= 2` public `SIDE_BUY` `rfq_trades` prints, and ONE `$155.45` gross-collateral bankroll:
      1. `single_use_taker`: upfront API taker (`0.0695`) parent acquisition + standalone-floor-only quoting.
      2. `multiwave_taker`: upfront API taker (`0.0695`) parent acquisition + general `k >= 2`
         `signed_parent_residual_bounds` / `retained_payout_strip` multi-wave carry.
      3. `pillar9_passive_maker_dealership`: Theorem 9.1 multi-wave state-price parent selection +
         lawful `0%`-maker shared-BP resting orders (`execute_passive_shared_bp_policy`) filling
         STRICTLY on genuine later cross-throughs (`later_ask <= bid` / `later_bid >= ask`, ZERO
         fantasy fills!) via `fill_resting_passive_order` + PMUS shared-BP auto-cancel cascade +
         Theorem 9.3 `OnlineDealershipDualTracker` + general `k >= 2` multi-wave residual quoting!

    Enforces `full_denominator_bankroll_conservation_invariant` (`free_bp + locked_bp == B_0 + realized_pnl`)
    at EVERY transition and counts ALL acquired lots (paired + unpaired) in the denominator!
    """
    import sqlite3
    from semarb.growth.coverable_policy import (
        ConcreteOrderLeg,
        FundedPolicy,
        PartialFillContingency,
        compute_lot_encumbrance_and_proceeds,
        price_covered_rfq_two_sided,
        signed_parent_residual_bounds,
    )
    from semarb.universe.models import LiveRFQLeg, LiveRFQObservation

    db_path = Path(tape_db_path)
    if not db_path.exists():
        raise FileNotFoundError(f"Shadow tape DB not found: {db_path}")

    conn = sqlite3.connect(str(db_path))
    try:
        tables = {r[0] for r in conn.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall()}
        completion_expr = _tape_publication_clock(conn)
        executable_expr = _tape_executable_market(conn)
        snaps_meta = conn.execute(
            f"""SELECT snapshot_id, captured_at_ms, {completion_expr} AS published
                FROM snapshots WHERE {completion_expr} >= captured_at_ms
                AND snapshot_id IN (SELECT DISTINCT snapshot_id FROM markets WHERE venue='pmus')
                ORDER BY published, captured_at_ms, snapshot_id"""
        ).fetchall()
        if len(snaps_meta) < 2:
            raise ValueError(f"Need two PMUS market captures with known publication times for causal replay in {db_path}")

        full_coverage_count = 0
        if "coverage_json" in {col[1] for col in conn.execute("PRAGMA table_info(snapshots)")}:
            complete_ids = {r[0] for r in conn.execute(
                "SELECT snapshot_id FROM snapshots WHERE json_extract(coverage_json,'$.pmus_catalog_complete')=1"
            )}
            full_coverage_count = sum(sid in complete_ids for sid, _, _ in snaps_meta)
        n_snaps = len(snaps_meta)
        n_train = max(1, min(n_snaps - 2, int(round(n_snaps * float(train_snapshot_fraction))))) if n_snaps >= 3 else 1
        eval_snaps = snaps_meta[n_train:]
        eval_start_ms = eval_snaps[0][2]
        eval_end_ms = eval_snaps[-1][2]

        # Build combo_symbol -> signed legs map strictly from non-future metadata (`combo_symbols` + `rfqs` + `rfq_trades`)
        def _parse_signed_legs_json(raw_js: str | None) -> tuple[tuple[str, str], ...]:
            if not raw_js:
                return ()
            try:
                parsed = json.loads(raw_js)
            except Exception:
                return ()
            out_l: list[tuple[str, str]] = []
            for item in parsed:
                if isinstance(item, dict):
                    sym_i = str(item.get("symbol") or "")
                    sd_i = str(item.get("side") or "")
                    if sym_i and sd_i in ("SIDE_BUY", "SIDE_SELL"):
                        out_l.append((sym_i, sd_i))
            return tuple(out_l)

        combo_legs_map: dict[str, tuple[tuple[str, str], ...]] = {}
        if "combo_symbols" in tables:
            for sym_c, js_c in conn.execute("SELECT combo_symbol, legs_json FROM combo_symbols WHERE legs_json IS NOT NULL"):
                l_c = _parse_signed_legs_json(js_c)
                if sym_c and l_c:
                    combo_legs_map[str(sym_c)] = l_c
        if "rfqs" in tables:
            for sym_r, js_r in conn.execute("SELECT combo_symbol, legs_json FROM rfqs WHERE legs_json IS NOT NULL"):
                if sym_r and str(sym_r) not in combo_legs_map:
                    l_r = _parse_signed_legs_json(js_r)
                    if l_r:
                        combo_legs_map[str(sym_r)] = l_r

        # Load ALL unique public `SIDE_BUY` rfq_trades ordered chronologically by `executed_at_ms`
        # tuple: (trade_id, combo_symbol, price, qty_decimal, executed_at_ms, signed_legs)
        train_trades: list[tuple[str, str, float, float, int, tuple[tuple[str, str], ...]]] = []
        eval_trades: list[tuple[str, str, float, float, int, tuple[tuple[str, str], ...]]] = []
        eval_buy_total = 0
        eval_buy_signed = 0
        eval_buy_k3 = 0
        if "rfq_trades" in tables:
            tcols = {r[1] for r in conn.execute("PRAGMA table_info(rfq_trades)").fetchall()}
            mcol = "matched_legs_json" if "matched_legs_json" in tcols else "NULL"
            seen_tids: set[str] = set()
            for tid, sym, px, qty, ex_ts, agg_s, m_js in conn.execute(
                f"SELECT trade_id, combo_symbol, price, qty_decimal, executed_at_ms, aggressor_side, {mcol} "
                "FROM rfq_trades WHERE executed_at_ms IS NOT NULL AND price > 0 AND price < 1 AND qty_decimal > 0 "
                "ORDER BY executed_at_ms ASC, rowid ASC"
            ):
                agg_u = str(agg_s or "").upper()
                if "SELL" in agg_u and "BUY" not in agg_u:
                    continue
                tid_s = str(tid or f"{sym}:{ex_ts}:{px}:{qty}")
                if tid_s in seen_tids:
                    continue
                seen_tids.add(tid_s)
                ex_i = int(ex_ts)
                s_legs = _parse_signed_legs_json(m_js) or combo_legs_map.get(str(sym), ())
                if ex_i < eval_start_ms:
                    if len(s_legs) >= 2:
                        train_trades.append((tid_s, str(sym), float(px), float(qty), ex_i, s_legs))
                elif eval_start_ms <= ex_i <= max(eval_end_ms, eval_start_ms) + 600_000:
                    eval_buy_total += 1
                    if len(s_legs) >= 2:
                        eval_buy_signed += 1
                        if len(s_legs) >= 3:
                            eval_buy_k3 += 1
                        eval_trades.append((tid_s, str(sym), float(px), float(qty), ex_i, s_legs))

        # Strictly causal training-window parent ranking (ZERO future leakage!):
        # Collect per signed parent `(mid, side)` all strictly historical `SIDE_BUY` claims
        train_claims_by_parent: dict[tuple[str, str], dict[str, tuple[tuple[tuple[str, str], ...], float, float, float]]] = {}
        train_freq_by_parent: dict[tuple[str, str], int] = {}
        for _, sym, px, qty, _, s_legs in train_trades:
            c_fee = float(
                PMUS_EMPIRICAL_FEES.maker_fee(
                    Fraction(min(0.9999, max(0.0001, px))).limit_denominator(10_000),
                    Fraction(1),
                    is_combo=True,
                )
            )
            for lit in s_legs:
                train_freq_by_parent[lit] = train_freq_by_parent.get(lit, 0) + 1
                pm = train_claims_by_parent.setdefault(lit, {})
                prev = pm.get(sym)
                if prev is None:
                    pm[sym] = (s_legs, px * qty, qty, c_fee * qty)
                else:
                    pm[sym] = (prev[0], prev[1] + px * qty, prev[2] + qty, prev[3] + c_fee * qty)

        # Also count strictly historical RFQs (`s.captured_at_ms < eval_start_ms`) when `train_trades` is sparse
        if "rfqs" in tables:
            for js_r in conn.execute(
                "SELECT r.legs_json FROM rfqs r JOIN snapshots s USING(snapshot_id) "
                "WHERE r.legs_json IS NOT NULL AND s.captured_at_ms < ?",
                (eval_start_ms,),
            ):
                for lit in _parse_signed_legs_json(js_r[0]):
                    train_freq_by_parent[lit] = train_freq_by_parent.get(lit, 0) + 1

        # Load PMUS books per eval snapshot ONLY for markets touched by candidate parents OR eval trades
        needed_mids: set[str] = {m for m, _ in train_freq_by_parent.keys()}
        for _, _, _, _, _, s_legs in eval_trades:
            for m, _ in s_legs:
                needed_mids.add(m)

        books_by_snap_id: dict[str, dict[str, tuple[Fraction, Fraction, Fraction, Fraction, str]]] = {}
        if needed_mids:
            conn.execute("CREATE TEMP TABLE IF NOT EXISTS replay_mids(id TEXT PRIMARY KEY)")
            conn.execute("DELETE FROM replay_mids")
            conn.executemany("INSERT OR IGNORE INTO replay_mids VALUES (?)", ((m,) for m in needed_mids))
            eval_sids = tuple(s[0] for s in eval_snaps)
            placeholders = ",".join("?" for _ in eval_sids)
            for sid_m, mid_m, ev_m, bid_m, ask_m, bq_m, aq_m in conn.execute(
                f"""
                SELECT m.snapshot_id, m.market_id, m.event_id, m.bid, m.ask, m.bid_qty, m.ask_qty
                FROM markets m
                JOIN replay_mids r ON r.id = m.market_id
                WHERE m.venue = 'pmus' AND m.snapshot_id IN ({placeholders}) AND {executable_expr}
                  AND m.bid IS NOT NULL AND m.ask IS NOT NULL AND m.bid > 0 AND m.bid < m.ask AND m.ask < 1
                """,
                eval_sids,
            ):
                books_by_snap_id.setdefault(str(sid_m), {})[str(mid_m)] = (
                    Fraction(str(bid_m)),
                    Fraction(str(ask_m)),
                    max(Fraction(0), Fraction(str(bq_m or 0))),
                    max(Fraction(0), Fraction(str(aq_m or 0))),
                    str(ev_m or mid_m),
                )
    finally:
        conn.close()

    def _ladder_from_tuple(mid: str, bt: tuple[Fraction, Fraction, Fraction, Fraction, str]) -> OrderBookLadder:
        bb, ba, bq, aq, _ = bt
        return OrderBookLadder(
            bids=(PriceLevel(price=bb, quantity=bq),),
            asks=(PriceLevel(price=ba, quantity=aq),),
        )

    # Strictly causal parent ranking at `eval_snaps[0]`:
    snap0_id, _, snap0_avail = eval_snaps[0]
    snap0_books = books_by_snap_id.get(snap0_id, {})

    # Rank taker targets by causal training frequency (preferring parents with live displayed acquisition depth at S0)
    ranked_taker_parents: list[tuple[str, str]] = []
    for (mid, side), _ in sorted(train_freq_by_parent.items(), key=lambda kv: kv[1], reverse=True):
        bt = snap0_books.get(mid)
        if bt is None:
            continue
        bb, ba, bq, aq, _ = bt
        disp_q = aq if side == "SIDE_BUY" else bq
        if disp_q >= Fraction(1, 100):
            ranked_taker_parents.append((mid, side))
            if len(ranked_taker_parents) >= max_parents_to_target:
                break

    # Rank Pillar 9 passive 0%-maker targets strictly via Theorem 9.1 multi-wave state-price surplus!
    scored_p9_parents: list[tuple[tuple[float, int], tuple[str, str], float, int, int]] = []
    for (mid, side), freq in sorted(train_freq_by_parent.items(), key=lambda kv: kv[1], reverse=True)[:80]:
        bt = snap0_books.get(mid)
        if bt is None:
            continue
        bb, ba, _, _, _ = bt
        passive_cost = float(bb) if side == "SIDE_BUY" else float(Fraction(1) - ba)
        claims_map = train_claims_by_parent.get((mid, side), {})
        claim_specs = [
            DealershipClaimSpec(
                claim_id=sym_k,
                signed_legs=legs_k,
                price=px_q / max(1e-9, q_sum),
                fee=fee_q / max(1e-9, q_sum),
                max_qty=1.0,
            )
            for sym_k, (legs_k, px_q, q_sum, fee_q) in claims_map.items()
        ]
        mw_val = evaluate_parent_multiwave_state_price_demand(
            parent_literal=(mid, side),
            parent_unit_cost=passive_cost,
            observed_claims=claim_specs,
        )
        # Prefer genuine Theorem 9.1 positive multi-wave surplus, breaking ties by causal demand frequency
        scored_p9_parents.append(
            (
                (mw_val.multiwave_net_surplus_per_unit, freq),
                (mid, side),
                mw_val.state_price_value_per_unit,
                int(mw_val.packed_claim_count),
                len(claim_specs),
            )
        )

    scored_p9_parents.sort(key=lambda item: item[0], reverse=True)
    ranked_p9_parents: list[tuple[tuple[str, str], float, float, int, int]] = [
        (lit, score[0], st_val, pk_cnt, tot_cnt)
        for score, lit, st_val, pk_cnt, tot_cnt in scored_p9_parents[:max_parents_to_target]
    ]

    # Run ONE canonical arm strictly through `UniversalExecutionEngine`
    def _run_arm(
        arm_name: str,
        *,
        use_passive_maker: bool,
        use_multiwave_residual: bool,
    ) -> CausalSingleBankrollArmReport:
        b0 = float(starting_bankroll_usd)
        simulated_quotes = QuoteExploration(
            Fraction(str(max(per_parent_notional_cap_usd, max_standalone_drawdown_usd))), Fraction(1),
        )
        eng = UniversalExecutionEngine(
            execution_mode=ExecutionMode.PAPER_ONLY,
            starting_pmus_cash_usd=b0,
            starting_kalshi_cash_usd=0.0,
            reserve_floor_fraction=Fraction(0),  # Full bankroll visible in paper conservation benchmark
            max_single_trade_fraction=Fraction(1),
            ledger_path=":memory:",
            quote_exploration=simulated_quotes,
        )
        max_drift = 0.0

        def _check_conservation() -> None:
            nonlocal max_drift
            lhs = eng.free_bp_by_venue.get(VenueKind.PMUS, 0.0) + eng.scoreboard.open_locked_bp_usd
            rhs = b0 + eng.scoreboard.completed_position_realized_pnl_usd - eng.scoreboard.incomplete_partial_fill_loss_usd
            max_drift = max(max_drift, abs(lhs - rhs))

        passive_rested = 0
        passive_filled = 0
        passive_auto_canceled = 0
        passive_exits_rested = 0
        passive_exits_filled = 0
        passive_exit_realized_pnl = 0.0
        passive_exit_bp_released = 0.0
        exited_cost_basis = 0.0
        acq_cost_basis = 0.0
        acq_fees = 0.0
        parent_lots_meta: dict[str, tuple[tuple[str, str], float]] = {}  # lot_id -> ((mid, side), cost+fee)
        parent_waves_count: dict[str, int] = {}
        parent_net_proceeds_ask: dict[str, float] = {}
        lot_snap_index: dict[str, int] = {}
        mw_edge_by_lit: dict[tuple[str, str], float] = {
            lit: mw_edge for lit, mw_edge, _, _, _ in ranked_p9_parents
        }

        if not use_passive_maker:
            # Arms A & B: Acquire ranked recurring parents at S0 displayed ask + exact 0.0695 upfront taker fee
            used_evs: set[str] = set()
            for mid, side in ranked_taker_parents:
                bt = snap0_books.get(mid)
                if bt is None:
                    continue
                bb, ba, bq, aq, ev_id = bt
                if ev_id in used_evs:
                    continue
                exec_px = ba if side == "SIDE_BUY" else bb
                unit_cost = exec_px if side == "SIDE_BUY" else (Fraction(1) - exec_px)
                disp_q = aq if side == "SIDE_BUY" else bq
                if unit_cost <= 0 or disp_q < Fraction(1, 100):
                    continue
                avail_bp = eng.free_bp_by_venue.get(VenueKind.PMUS, 0.0)
                # Keep >= 40% of bankroll reserved for gross RFQ short collateral!
                spend_cap = min(per_parent_notional_cap_usd, max(0.0, avail_bp - 0.40 * b0))
                if spend_cap < 0.50:
                    break
                unit_fee = PMUS_EMPIRICAL_FEES.taker_fee_upfront(exec_px, Fraction(1))
                q_raw = min(float(disp_q), spend_cap / max(1e-6, float(unit_cost + unit_fee)))
                q_step = Fraction(int(math.floor(q_raw * 100.0 + 1e-9)), 100)
                if q_step < Fraction(1, 100):
                    continue
                fee_tot = PMUS_EMPIRICAL_FEES.taker_fee_upfront(exec_px, q_step)
                basis_tot = q_step * unit_cost
                bp_need = float(basis_tot + fee_tot)
                if bp_need > avail_bp + 1e-6:
                    continue
                eng.free_bp_by_venue[VenueKind.PMUS] = max(0.0, avail_bp - bp_need)
                lot = InventoryLot(
                    venue=VenueKind.PMUS,
                    instrument_id=mid,
                    net_qty=(q_step if side == "SIDE_BUY" else -q_step),
                    avg_entry_price=exec_px,
                    is_combo=False,
                    lot_id=f"taker_{arm_name}_{mid}_{side}",
                    acquired_at_ms=snap0_avail,
                )
                eng.owned_inventory.append(lot)
                eng.scoreboard.record_open_locked_position(
                    position_id=lot.lot_id,
                    policy_id=f"taker_acquire:{mid}",
                    strategy_family=arm_name,
                    guaranteed_floor_pnl_usd=-bp_need,
                    upfront_fee_usd=float(fee_tot),
                    buying_power_locked_usd=bp_need,
                    opened_at_ms=snap0_avail,
                    is_paper_simulation=True,
                    note="causal_taker_parent_acquisition",
                )
                acq_cost_basis += float(basis_tot)
                acq_fees += float(fee_tot)
                parent_lots_meta[lot.lot_id] = ((mid, side), bp_need)
                used_evs.add(ev_id)
                _check_conservation()
        else:
            # Arm C (Pillar 9): Rest lawful 0%-maker shared-BP orders on Theorem 9.1 ranked parents at S0!
            # Remember: PMUS shared-BP rests ALL orthogonal instruments simultaneously at $0 aggregate BP lockup!
            def _post_passive_orders_for_snap(
                snap_books_cur: Mapping[str, tuple[Fraction, Fraction, Fraction, Fraction, str]],
                ts_ms: int,
                skip_mids: set[str] | None = None,
            ) -> None:
                nonlocal passive_rested
                owned_lits = {
                    (l.instrument_id, "SIDE_BUY" if l.net_qty > 0 else "SIDE_SELL")
                    for l in eng.owned_inventory
                    if not l.is_combo and l.net_qty != 0
                }
                resting_mids = {ro.instrument_id for ro in eng.resting_passive_orders.values()}
                restricted = eng.compliance.restricted_constituent_instruments
                skip_set = skip_mids or set()
                used_evs: set[str] = set()
                for (mid, side), mw_edge, st_val, pk_cnt, tot_cnt in ranked_p9_parents:
                    if (mid, side) in owned_lits or mid in resting_mids or mid in restricted or mid in skip_set:
                        continue
                    bt = snap_books_cur.get(mid)
                    if bt is None:
                        continue
                    bb, ba, _, _, ev_id = bt
                    if ev_id in used_evs:
                        continue
                    q_side = "buy_yes" if side == "SIDE_BUY" else "sell_yes"
                    lim_px = bb if side == "SIDE_BUY" else ba
                    unit_bp = lim_px if side == "SIDE_BUY" else (Fraction(1) - lim_px)
                    avail_bp = eng.free_bp_by_venue.get(VenueKind.PMUS, 0.0)
                    if unit_bp <= 0 or avail_bp < 1.0:
                        continue
                    # Re-check Theorem 9.1 reduced margin against CURRENT live passive cost `unit_bp` + online dual `λ_t`
                    lam_now = eng.online_dealership_dual.theta.get("capital", 0.0)
                    cur_mw_edge = st_val - (1.0 + lam_now) * float(unit_bp)
                    if cur_mw_edge <= 0.0:
                        continue
                    # Cap passive parent notional so filling 1..N parents preserves gross RFQ collateral headroom
                    target_notional = min(per_parent_notional_cap_usd, max(0.0, avail_bp - 0.35 * b0))
                    if target_notional < 0.50:
                        continue
                    q_step = Fraction(int(math.floor((target_notional / max(1e-6, float(unit_bp))) * 100.0 + 1e-9)), 100)
                    if q_step < Fraction(1, 100):
                        continue
                    bp_leg = q_step * unit_bp
                    leg = ConcreteOrderLeg(
                        venue=VenueKind.PMUS,
                        instrument_id=mid,
                        side=q_side,
                        quantity=q_step,
                        limit_price=lim_px,
                        post_only=True,
                        is_combo=False,
                        upfront_fee_usd=Fraction(0),
                        net_fee_usd=Fraction(0),
                        buying_power_usd=bp_leg,
                        min_trade_qty=Fraction(1, 100),
                    )
                    pol = FundedPolicy.from_scenario_payoffs(
                        policy_id=f"p9_passive:{mid}:{side}:{ts_ms}",
                        strategy_family="pillar9_passive_maker_dealership",
                        category="dealership_cover",
                        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
                        existing_lots=(),
                        order_legs=(leg,),
                        partial_fill_plan=PartialFillContingency(
                            mode="single_leg_atomic",
                            max_unhedged_loss_usd=round(float(bp_leg), 4),
                            description="Pillar 9 0%-maker shared-BP passive cover order",
                        ),
                        scenario_net_pnls_usd=(0.0, -float(bp_leg), float(q_step - bp_leg)),
                        reference_law=None,
                        initial_wealth_usd=b0,
                        kl_radius=0.0,
                        quote_exploration=simulated_quotes,
                        diagnostics={
                            "state_price_value": st_val,
                            "multiwave_edge": cur_mw_edge,
                            "packed_claim_count": pk_cnt,
                            "observed_claim_count": tot_cnt,
                        },
                    )
                    rec = eng.execute_passive_shared_bp_policy(pol, dry_run=True, now_ms=ts_ms)
                    if rec.accepted:
                        passive_rested += len(rec.order_ids)
                        resting_mids.add(mid)
                        used_evs.add(ev_id)
                        _check_conservation()

            _post_passive_orders_for_snap(snap0_books, snap0_avail)

        # Chronological replay across eval snapshots & real `k >= 2` public `SIDE_BUY` prints!
        clearing_total = 0
        wave1_fills = 0
        wave2_fills = 0
        k2_fills = 0
        k3_fills = 0
        net_proceeds_ask = 0.0
        net_proceeds_pub = 0.0
        combo_fees_tot = 0.0
        gross_rfq_bp_tot = 0.0
        be_probs: list[float] = []

        trade_ptr = 0
        n_eval_trades = len(eval_trades)

        for s_idx, (sid_cur, _, avail_cur) in enumerate(eval_snaps):
            cur_books_raw = books_by_snap_id.get(sid_cur, {})
            cur_ladders_cache: dict[str, OrderBookLadder] = {}

            def _get_ladders_for(mids_req: Iterable[str]) -> dict[str, OrderBookLadder]:
                out_l: dict[str, OrderBookLadder] = {}
                for m_r in mids_req:
                    lad = cur_ladders_cache.get(m_r)
                    if lad is None:
                        bt_r = cur_books_raw.get(m_r)
                        if bt_r is not None:
                            lad = _ladder_from_tuple(m_r, bt_r)
                            cur_ladders_cache[m_r] = lad
                    if lad is not None:
                        out_l[m_r] = lad
                return out_l

            # 1) On snapshot `s_idx >= 1`, process Arm C resting passive EXITS first (freeing cash!),
            #    then resting passive ENTRIES (strict cross-throughs ONLY — zero fantasy fills!),
            #    then Theorem 9.4 + S1.4a/b disjoint passive-exit resting on idle unpaired lots,
            #    then redeploy freed BP into fresh passive entry orders on the SAME bankroll!
            if use_passive_maker and s_idx >= 1:
                just_exited_mids: set[str] = set()
                # 1a) Check resting passive EXIT orders (`is_exit=True`) for strict cross-through fills
                for oid_r in list(eng.resting_passive_orders.keys()):
                    ro = eng.resting_passive_orders.get(oid_r)
                    if ro is None or not ro.is_exit:
                        continue
                    bt = cur_books_raw.get(ro.instrument_id)
                    if bt is None:
                        continue
                    bb, ba, bq, aq, _ = bt
                    crossed = False
                    avail_cross_q = Fraction(0)
                    if ro.side == "sell_yes" and bb >= ro.limit_price and bq >= Fraction(1, 100):
                        crossed = True
                        avail_cross_q = bq
                    elif ro.side == "buy_yes" and ba <= ro.limit_price and aq >= Fraction(1, 100):
                        crossed = True
                        avail_cross_q = aq
                    if crossed:
                        fill_q = min(ro.quantity, avail_cross_q)
                        closed_q, r_pnl, bp_rel = eng.fill_resting_passive_exit_order(
                            oid_r,
                            filled_qty=fill_q,
                            fill_price=ro.limit_price,
                            filled_at_ms=avail_cur,
                            dry_run=True,
                        )
                        if closed_q > 0.0:
                            passive_exits_filled += 1
                            passive_exit_realized_pnl += r_pnl
                            passive_exit_bp_released += bp_rel
                            exited_cost_basis += max(0.0, bp_rel - r_pnl)
                            just_exited_mids.add(ro.instrument_id)
                        _check_conservation()

                # 1b) Check resting passive ENTRY orders (`is_exit=False`) for strict cross-through fills
                for oid_r in list(eng.resting_passive_orders.keys()):
                    ro = eng.resting_passive_orders.get(oid_r)
                    if ro is None or ro.is_exit:
                        continue
                    bt = cur_books_raw.get(ro.instrument_id)
                    if bt is None:
                        continue
                    bb, ba, bq, aq, _ = bt
                    crossed = False
                    avail_cross_q = Fraction(0)
                    if ro.side == "buy_yes" and ba <= ro.limit_price and aq >= Fraction(1, 100):
                        crossed = True
                        avail_cross_q = aq
                    elif ro.side == "sell_yes" and bb >= ro.limit_price and bq >= Fraction(1, 100):
                        crossed = True
                        avail_cross_q = bq
                    if crossed:
                        fill_q = min(ro.quantity, avail_cross_q)
                        lot_f, auto_canc = eng.fill_resting_passive_order(
                            oid_r,
                            filled_qty=fill_q,
                            fill_price=ro.limit_price,
                            filled_at_ms=avail_cur,
                            dry_run=True,
                        )
                        passive_auto_canceled += len(auto_canc)
                        if lot_f is not None:
                            passive_filled += 1
                            unit_bp_f = ro.limit_price if ro.side == "buy_yes" else (Fraction(1) - ro.limit_price)
                            lot_bp = float(fill_q * unit_bp_f)
                            acq_cost_basis += lot_bp
                            parent_lots_meta[lot_f.lot_id] = (
                                (ro.instrument_id, "SIDE_BUY" if ro.side == "buy_yes" else "SIDE_SELL"),
                                lot_bp,
                            )
                            lot_snap_index[lot_f.lot_id] = s_idx
                        _check_conservation()

                # 1c) Theorem 9.4 + Theorem S1.4a/b: rest CFTC-safe disjoint `0%`-maker passive exits
                #     on slow-moving / idle unencumbered parent lots (NEVER canceling exits on RFQ arrival!)
                restricted_now = eng.compliance.restricted_constituent_instruments
                active_exit_lot_ids = {
                    r.target_lot_id for r in eng.resting_passive_orders.values() if r.is_exit and r.target_lot_id
                }
                for lot in list(eng.owned_inventory):
                    if lot.is_combo or lot.net_qty == 0:
                        continue
                    if lot.instrument_id in restricted_now or lot.lot_id in active_exit_lot_ids:
                        continue
                    snaps_held = s_idx - lot_snap_index.get(lot.lot_id, s_idx)
                    if snaps_held < 1:
                        continue
                    waves = parent_waves_count.get(lot.lot_id, 0)
                    if waves >= 2:
                        continue
                    bt_ex = cur_books_raw.get(lot.instrument_id)
                    if bt_ex is None:
                        continue
                    bb_e, ba_e, _, _, _ = bt_ex
                    enc = compute_lot_encumbrance_and_proceeds(
                        lot,
                        owned_inventory=eng.owned_inventory,
                        committed_obligations=eng.all_committed_obligations(),
                        pmus_fees=PMUS_EMPIRICAL_FEES,
                    )
                    free_q = max(0.0, float(enc.free_exitable_qty))
                    if free_q < 0.01:
                        continue
                    # Disjoint partition (`Q_rfq + Q_exit <= Q`): 50% after 1 idle snapshot (leaving 50% live
                    # for concurrent Wave-1/2 RFQs!), 100% after >= 2 idle snapshots with 0 customer waves.
                    target_exit_q = free_q if (waves == 0 and snaps_held >= 2) else (0.5 * free_q)
                    if target_exit_q < 0.01:
                        continue
                    if lot.net_qty > 0:
                        exit_lim = min(Fraction(9999, 10000), max(ba_e, lot.avg_entry_price))
                        if exit_lim <= bb_e:
                            continue
                        unit_basis = float(lot.avg_entry_price)
                        unit_exit_cash = float(exit_lim)
                    else:
                        exit_lim = max(Fraction(1, 10000), min(bb_e, lot.avg_entry_price))
                        if exit_lim >= ba_e:
                            continue
                        unit_basis = 1.0 - float(lot.avg_entry_price)
                        unit_exit_cash = 1.0 - float(exit_lim)
                    imm_rel = target_exit_q * unit_exit_cash
                    v_ext = target_exit_q * (unit_exit_cash - unit_basis)
                    wait_hrs = max(0.1, (avail_cur - lot.acquired_at_ms) / 3_600_000.0)
                    lam_now = eng.online_dealership_dual.theta.get("capital", 0.0)
                    rho_hr = max(0.035 / 8760.0, lam_now / max(1.0, wait_hrs))
                    lot_lit = (lot.instrument_id, "SIDE_BUY" if lot.net_qty > 0 else "SIDE_SELL")
                    exp_rfq = max(0.0, mw_edge_by_lit.get(lot_lit, 0.0)) * target_exit_q * (float(waves) / float(waves + 1))
                    intern_wins, _ = internalization_dominates_externalization(
                        v_inv=0.0,
                        v_ext=v_ext,
                        expected_rfq_surplus=exp_rfq,
                        rho_per_dollar_hour=rho_hr,
                        wait_hours=wait_hrs,
                        immediate_bp_release=imm_rel,
                    )
                    if not intern_wins:
                        rec_ex = eng.rest_passive_exit_order(
                            lot,
                            limit_price=exit_lim,
                            exit_qty=target_exit_q,
                            rested_at_ms=avail_cur,
                            dry_run=True,
                        )
                        if rec_ex.accepted:
                            passive_exits_rested += 1
                            active_exit_lot_ids.add(lot.lot_id)
                            _check_conservation()

                # 1d) Refresh resting passive entry orders so BP released by passive exits redeploys immediately!
                _post_passive_orders_for_snap(cur_books_raw, avail_cur, skip_mids=just_exited_mids)

            # Determine upper time bound of trades belonging to snapshot `s_idx`
            next_avail = eval_snaps[s_idx + 1][2] if (s_idx + 1 < len(eval_snaps)) else (avail_cur + 600_000)

            # 2) Process every real chronological public `SIDE_BUY` `rfq_trade` arriving in `[avail_cur, next_avail)`
            while trade_ptr < n_eval_trades and eval_trades[trade_ptr][4] < next_avail:
                tid, sym, pub_px, pub_qty, ex_ts, s_legs = eval_trades[trade_ptr]
                trade_ptr += 1
                if ex_ts < avail_cur:
                    continue
                if not eng.owned_inventory:
                    continue

                # Check fast whether any owned pre-existing lot touches a signed leg in `s_legs`
                s_leg_set = frozenset(s_legs)
                matching_parents = [
                    l
                    for l in eng.owned_inventory
                    if l.venue is VenueKind.PMUS
                    and not l.is_combo
                    and l.acquired_at_ms < ex_ts
                    and ((l.instrument_id, "SIDE_BUY" if l.net_qty > 0 else "SIDE_SELL") in s_leg_set)
                ]
                if not matching_parents:
                    continue

                rfq_legs_q = []
                for m_id, m_sd in s_legs:
                    bt_l = cur_books_raw.get(m_id)
                    rfq_legs_q.append(
                        LiveRFQLeg(
                            market_id=m_id,
                            side=m_sd,
                            best_bid=(bt_l[0] if bt_l else None),
                            best_ask=(bt_l[1] if bt_l else None),
                            bid_qty=(bt_l[2] if bt_l else Fraction(0)),
                            ask_qty=(bt_l[3] if bt_l else Fraction(0)),
                        )
                    )
                rfq_obs = LiveRFQObservation(
                    rfq_id=f"replay_{arm_name}_{tid}",
                    combo_symbol=sym,
                    cash_order_qty_usd=None,
                    legs=tuple(rfq_legs_q),
                    status="RFQ_STATUS_OPEN",
                    tick_size=Fraction(1, 10_000),
                    existing_quote_count=0,
                    best_existing_quote=None,
                    created_at_ms=ex_ts,
                    observed_at_ms=ex_ts,
                    order_qty_contracts=Fraction(str(pub_qty)).limit_denominator(10_000),
                )

                # Compute general k-leg `signed_parent_residual_bounds` for multi-wave arms (ZERO `len == 2` cap!)
                # Exact lossless pre-check: `lower = max(0, lo(P) - min_{r in rest} hi(r))` must be > 0 before running
                # fractional bisection, since `signed_parent_residual_bounds` returns `(0.0, ...)` whenever `lower == 0`.
                succ_bounds: tuple[float, float] | None = None
                if use_multiwave_residual and max_standalone_drawdown_usd > 0.0:
                    best_sb: tuple[float, float] | None = None
                    sub_ladders: dict[str, OrderBookLadder] | None = None
                    for p_lot in matching_parents:
                        p_lit = (p_lot.instrument_id, "SIDE_BUY" if p_lot.net_qty > 0 else "SIDE_SELL")
                        bt_p = cur_books_raw.get(p_lit[0])
                        lo_p = (
                            (float(bt_p[0]) if p_lit[1] == "SIDE_BUY" else (1.0 - float(bt_p[1])))
                            if bt_p is not None
                            else 0.0
                        )
                        min_hi_rest = 1.0
                        for m_r, s_r in s_legs:
                            if (m_r, s_r) == p_lit:
                                continue
                            bt_r = cur_books_raw.get(m_r)
                            if bt_r is not None:
                                hi_r = float(bt_r[1]) if s_r == "SIDE_BUY" else (1.0 - float(bt_r[0]))
                                if hi_r < min_hi_rest:
                                    min_hi_rest = hi_r
                        if lo_p - min_hi_rest <= 1e-9:
                            continue
                        if sub_ladders is None:
                            sub_ladders = _get_ladders_for(m_id for m_id, _ in s_legs)
                        res_b = signed_parent_residual_bounds(
                            [p_lot],
                            s_legs,
                            pub_qty,
                            sub_ladders,
                            owned_inventory=eng.owned_inventory,
                            committed_obligations=eng.all_committed_obligations(),
                        )
                        if res_b is not None and res_b[2] > 1e-6 and res_b[0] > 0.0:
                            if best_sb is None or res_b[0] > best_sb[0]:
                                best_sb = (res_b[0], res_b[1])
                    succ_bounds = best_sb

                lam_dual = eng.online_dealership_dual.theta.get("capital", 0.0) if use_passive_maker else 0.0
                plan = price_covered_rfq_two_sided(
                    rfq_obs,
                    owned_inventory=eng.owned_inventory,
                    committed_obligations=eng.all_committed_obligations(),
                    pmus_fees=PMUS_EMPIRICAL_FEES,
                    initial_wealth_usd=b0,
                    capital_shadow_price_lambda=lam_dual,
                    successor_residual_bounds=succ_bounds,
                    max_standalone_drawdown_usd=(max_standalone_drawdown_usd if use_multiwave_residual else None),
                    quote_exploration=simulated_quotes if use_multiwave_residual else None,
                )
                if (
                    plan.policy is None
                    or not plan.policy.executable_ready
                    or plan.maker_ask_price is None
                    or plan.requested_qty_contracts is None
                ):
                    continue
                ask_px = float(plan.maker_ask_price)
                # Strict causal clearing condition: actual public `SIDE_BUY` print price must clear our ask!
                if pub_px + 1e-9 < ask_px:
                    continue
                q_fill = float(plan.requested_qty_contracts)
                c_fee = float(
                    PMUS_EMPIRICAL_FEES.maker_fee(
                        plan.maker_ask_price,
                        plan.requested_qty_contracts,
                        is_combo=True,
                    )
                )
                bp_rfq = q_fill * (1.0 - ask_px) + c_fee
                if bp_rfq > eng.free_bp_by_venue.get(VenueKind.PMUS, 0.0) + 1e-6:
                    continue

                # Execute through the ONE canonical `UniversalExecutionEngine` + `Rule53nComplianceGuard`!
                rec_q = eng.execute_covered_rfq_plan(
                    plan,
                    constituent_leg_ids=tuple(m for m, _ in s_legs),
                    rfq_seen_at_ms=ex_ts,
                    now_ms=ex_ts,
                    dry_run=True,
                )
                if not rec_q.accepted or not rec_q.order_ids:
                    continue
                qid = rec_q.order_ids[0]
                ok_ll, _ = eng.handle_rfq_acceptance_last_look(
                    quote_id=qid,
                    accepted_at_ms=ex_ts + 100,
                    now_ms=ex_ts + 100,
                    dry_run=True,
                )
                if not ok_ll:
                    continue
                cov_unit_cost = (
                    float(plan.best_preexisting_cover.cover_unit_cost_usd)
                    if plan.best_preexisting_cover is not None
                    else 0.0
                )
                eng.finalize_rfq_trade_execution(
                    quote_id=qid,
                    requester_side="buy",
                    execution_price=ask_px,
                    cover_unit_cost_usd=cov_unit_cost,
                    combo_fee_usd=c_fee,
                    executed_at_ms=ex_ts + 200,
                    is_paper_simulation=True,
                )
                # Update Theorem 9.3 online dealership dual on Arm C (scale-invariant bankroll fraction!)
                if use_passive_maker:
                    bp_frac = bp_rfq / max(1.0, b0)
                    rec_frac = max(0.0, q_fill * ask_px - c_fee) / max(1.0, b0)
                    eng.online_dealership_dual.decide_and_update(
                        resource_consumption={"capital": 1.0},
                        net_receipt=rec_frac / max(1e-9, bp_frac),
                        max_qty=bp_frac,
                        actual_executed_qty=bp_frac,
                    )
                _check_conservation()

                clearing_total += 1
                if len(s_legs) == 2:
                    k2_fills += 1
                else:
                    k3_fills += 1
                net_ask = q_fill * ask_px - c_fee
                net_pub = q_fill * pub_px - c_fee
                net_proceeds_ask += net_ask
                net_proceeds_pub += net_pub
                combo_fees_tot += c_fee
                gross_rfq_bp_tot += bp_rfq
                be_prob = (
                    plan.policy.diagnostics.get("breakeven_second_customer_acceptance_prob")
                    if plan.policy is not None
                    else None
                )
                if be_prob is None and plan.policy is not None:
                    be_prob = plan.policy.diagnostics.get("breakeven_requester_buy_prob")
                if be_prob is not None:
                    be_probs.append(float(be_prob))

                # Attribute wave count to backing parent lot cleanly using CoverCandidate.cover_legs
                cov_legs_set = (
                    frozenset(plan.best_preexisting_cover.cover_legs)
                    if plan.best_preexisting_cover is not None
                    else frozenset()
                )
                matched_cov_lot = next(
                    (
                        l.lot_id
                        for l in matching_parents
                        if l.lot_id in parent_lots_meta
                        and (l.instrument_id, "SIDE_BUY" if l.net_qty > 0 else "SIDE_SELL") in cov_legs_set
                    ),
                    matching_parents[0].lot_id if matching_parents else "",
                )
                cov_lot_id = matched_cov_lot
                if cov_lot_id:
                    w_prev = parent_waves_count.get(cov_lot_id, 0)
                    parent_waves_count[cov_lot_id] = w_prev + 1
                    parent_net_proceeds_ask[cov_lot_id] = parent_net_proceeds_ask.get(cov_lot_id, 0.0) + net_ask
                    if w_prev == 0:
                        wave1_fills += 1
                    else:
                        wave2_fills += 1
                else:
                    wave1_fills += 1

        # End-of-window brutal honest full-denominator accounting!
        last_books = books_by_snap_id.get(eval_snaps[-1][0], {})
        unenc_exit_val = 0.0
        for lot in eng.owned_inventory:
            if lot.is_combo or lot.net_qty == 0:
                continue
            enc = compute_lot_encumbrance_and_proceeds(
                lot,
                owned_inventory=eng.owned_inventory,
                committed_obligations=eng.compliance.active_committed_obligations(),
                pmus_fees=PMUS_EMPIRICAL_FEES,
            )
            free_q = max(0.0, float(enc.free_exitable_qty))
            if free_q <= 1e-6:
                continue
            bt_end = last_books.get(lot.instrument_id)
            if bt_end is None:
                continue
            bb_e, ba_e, _, _, _ = bt_end
            q_f = Fraction(free_q).limit_denominator(10_000)
            if lot.net_qty > 0:
                fee_e = PMUS_EMPIRICAL_FEES.taker_fee_upfront(bb_e, q_f)
                unenc_exit_val += max(0.0, float(q_f * bb_e - fee_e))
            else:
                fee_e = PMUS_EMPIRICAL_FEES.taker_fee_upfront(ba_e, q_f)
                unenc_exit_val += max(0.0, float(q_f * (Fraction(1) - ba_e) - fee_e))

        mw_lots_cnt = 0
        mw_lots_floor = 0.0
        for lid, (_, tot_cost) in parent_lots_meta.items():
            if parent_waves_count.get(lid, 0) >= 2:
                mw_lots_cnt += 1
                mw_lots_floor += parent_net_proceeds_ask.get(lid, 0.0) - tot_cost

        total_acq_spend = acq_cost_basis + acq_fees
        active_open_acq_spend = max(0.0, total_acq_spend - exited_cost_basis)
        full_denom_floor = passive_exit_realized_pnl + net_proceeds_ask - active_open_acq_spend
        full_denom_marked = full_denom_floor + unenc_exit_val
        reg_act, reg_bnd = eng.online_dealership_dual.regret_against_reference({"capital": 0.0})

        return CausalSingleBankrollArmReport(
            arm_name=arm_name,
            starting_bankroll_usd=round(b0, 4),
            ending_free_bp_usd=round(eng.free_bp_by_venue.get(VenueKind.PMUS, 0.0), 4),
            ending_locked_bp_usd=round(eng.scoreboard.open_locked_bp_usd, 4),
            max_conservation_drift_usd=round(max_drift, 8),
            passive_orders_rested=passive_rested,
            passive_orders_filled=passive_filled,
            passive_orders_auto_canceled=passive_auto_canceled,
            acquired_lots_count=len(parent_lots_meta),
            acquired_cost_basis_usd=round(acq_cost_basis, 4),
            acquisition_upfront_fees_usd=round(acq_fees, 4),
            clearing_prints_total=clearing_total,
            wave1_fills=wave1_fills,
            wave2_plus_fills=wave2_fills,
            k2_fills=k2_fills,
            k3_plus_fills=k3_fills,
            customer_net_proceeds_at_our_ask_usd=round(net_proceeds_ask, 4),
            customer_net_proceeds_at_pub_print_usd=round(net_proceeds_pub, 4),
            combo_maker_fees_usd=round(combo_fees_tot, 4),
            gross_rfq_collateral_locked_usd=round(gross_rfq_bp_tot, 4),
            completed_multiwave_lots_count=mw_lots_cnt,
            completed_multiwave_guaranteed_floor_usd=round(mw_lots_floor, 4),
            full_denominator_unconditional_floor_usd=round(full_denom_floor, 4),
            unencumbered_end_liquidation_value_usd=round(unenc_exit_val, 4),
            full_denominator_marked_with_unencumbered_exit_usd=round(full_denom_marked, 4),
            breakeven_customer_acceptance_prob_avg=(
                round(sum(be_probs) / len(be_probs), 4) if be_probs else None
            ),
            online_dual_final_lambda=round(eng.online_dealership_dual.theta.get("capital", 0.0), 6),
            online_dual_regret_vs_zero_ref=round(reg_act, 6),
            online_dual_regret_theorem_bound=round(reg_bnd, 6),
            customer_acceptance_unobserved=True,
            passive_exits_rested=passive_exits_rested,
            passive_exits_filled=passive_exits_filled,
            passive_exit_realized_pnl_usd=round(passive_exit_realized_pnl, 4),
            passive_exit_bp_released_usd=round(passive_exit_bp_released, 4),
        )

    arms_out = {
        "single_use_taker": _run_arm("single_use_taker", use_passive_maker=False, use_multiwave_residual=False),
        "multiwave_taker": _run_arm("multiwave_taker", use_passive_maker=False, use_multiwave_residual=True),
        "pillar9_passive_maker_dealership": _run_arm(
            "pillar9_passive_maker_dealership", use_passive_maker=True, use_multiwave_residual=True
        ),
    }

    return CausalSingleBankrollReplayReport(
        tape_db_path=str(db_path),
        full_coverage_snapshots_count=full_coverage_count,
        market_snapshots_count=n_snaps,
        train_snapshots_count=n_train,
        eval_snapshots_count=len(eval_snaps),
        eval_window_start_ms=eval_start_ms,
        eval_window_end_ms=eval_end_ms,
        eval_duration_minutes=round(max(0.0, (eval_end_ms - eval_start_ms) / 60_000.0), 2),
        eval_public_buy_prints_total=eval_buy_total,
        eval_public_buy_prints_with_signed_legs=eval_buy_signed,
        eval_public_buy_prints_k3_plus=eval_buy_k3,
        starting_bankroll_usd=round(float(starting_bankroll_usd), 4),
        arms=arms_out,
    )


def _cli_main() -> None:
    from semarb.growth.s1_workspace_cash import WorkspaceCashReader

    """Stage 3 CLI & continuous daemon runner: `python -m semarb.live.universal_executor --mode paper [--cycles 0]`."""
    import argparse
    from semarb.live.auth import load_credentials
    from semarb.universe.ingestor import UniversalMarketIngestor

    parser = argparse.ArgumentParser(description="SemArb Stage 3 Universal Execution Engine (PAPER_ONLY default)")
    parser.add_argument("--mode", choices=("paper", "live"), default="paper")
    parser.add_argument("--arm-token", default="", help="Required ONLY with --mode live (CONFIRM_LIVE_CAPITAL)")
    parser.add_argument("--cycles", type=int, default=1, help="Number of cycles to run (0 = continuous daemon)")
    parser.add_argument("--interval-sec", type=float, default=30.0, help="Sleep seconds between daemon cycles")
    parser.add_argument("--replay-tape", type=Path, action="append", help="Price a recorded SQLite tape in receipt order. Repeat for multiple tapes.")
    parser.add_argument("--replay-ledger", type=Path, help="Write replay decisions to this ledger (defaults to in-memory)")
    parser.add_argument("--replay-pmus-cash", type=float, default=None, help="PMUS buying power used to price recorded decisions")
    parser.add_argument("--replay-kalshi-cash", type=float, default=None, help="Kalshi buying power used to price recorded decisions")
    parser.add_argument("--public-trades-since-ms", type=int, default=None, help="Inclusive start of the first closed RFQ trade cursor window")
    parser.add_argument("--settlement-bindings", type=Path, default=None, help="Reviewed listing-scoped payout bounds JSON with SHA-256 verified artifacts")
    parser.add_argument(
        "--s1-derivations",
        type=Path,
        default=None,
        help="Optional s1-lab PublishedDerivation / CredalState JSON bundle feeding the automated S1SettlementInquiryConsumer",
    )
    parser.add_argument(
        "--s1-publications", type=Path,
        help="Versioned joint cash judgments published by System One",
    )
    parser.add_argument("--s1-research-cache", type=Path, help="Enable the shared S1 cash workspace")
    parser.add_argument("--s1-research-scope", action="append", default=[], help="Select an event for S1 cash research. Repeat for multiple events.")
    parser.add_argument("--s1-valuation-seconds", type=float, default=10.0, help="Time for exact cash counterexample queries per replayed scope")
    parser.add_argument("--tape-db", type=Path, default=Path("data/tapes/universal_shadow_24h.sqlite"), help="Shadow SQLite DB for public /v1/rfqs/trades attribution")
    parser.add_argument("--record-tape", type=Path, help="Save the published decision inputs to a replayable tape")
    parser.add_argument("--state-out", type=Path, default=Path("data/universal_executor_state.json"))
    parser.add_argument("--checkpoint-path", type=Path, default=Path("data/universal_executor_checkpoint.json"))
    parser.add_argument("--equity-history", type=Path, default=Path("data/universal_equity_history.jsonl"))
    parser.add_argument("--pmus-max-events", type=int, default=0, help="0 syncs the full PMUS catalog")
    parser.add_argument("--kalshi-max-events", type=int, default=0, help="0 syncs the full Kalshi catalog")
    parser.add_argument(
        "--max-standalone-drawdown-usd",
        type=float,
        default=0.0,
        help="Optional bounded standalone drawdown USD for incremental successor-residual RFQ delivery (0 = settlement-floor-only)",
    )
    parser.add_argument("--quote-exploration-loss-usd", type=Fraction)
    parser.add_argument("--quote-exploration-probability", type=Fraction)
    args = parser.parse_args()
    if (args.quote_exploration_loss_usd is None) != (args.quote_exploration_probability is None):
        parser.error("quote exploration requires both a loss budget and a quote probability")
    probe = (QuoteExploration(args.quote_exploration_loss_usd, args.quote_exploration_probability)
             if args.quote_exploration_loss_usd is not None else None)
    bounds = {}
    if args.settlement_bindings is not None:
        from semarb.universe.settlement_bindings import load_settlement_bounds
        bounds = load_settlement_bounds(args.settlement_bindings)
    s1_certs = load_s1_settlement_certificates(args.s1_derivations) if args.s1_derivations is not None else {}
    publications = S1PublicationStore(args.s1_publications) if args.s1_publications is not None else None
    s1_consumer = (S1SettlementInquiryConsumer(certificate_store=s1_certs, publication_store=publications)
                   if s1_certs or publications is not None else None)
    drawdown = args.max_standalone_drawdown_usd if args.max_standalone_drawdown_usd > 0.0 else None
    ctrl = UniversalBothSidesController()

    if args.replay_tape:
        from semarb.live.decision_replay import replay_funded_decisions

        if args.mode != "paper":
            parser.error("replay prices historical decisions in paper mode")
        for tape in args.replay_tape:
            if not tape.is_file():
                parser.error(f"replay tape does not exist: {tape}")
        replay_engine = UniversalExecutionEngine(
            ledger_path=args.replay_ledger or ":memory:", starting_pmus_cash_usd=args.replay_pmus_cash,
            starting_kalshi_cash_usd=args.replay_kalshi_cash, quote_exploration=probe,
        )
        s1_client = None
        try:
            cash_reader = None
            if args.s1_research_cache is not None:
                from s1lab.client import Client

                s1_client = Client(cache_path=args.s1_research_cache)
                cash_reader = WorkspaceCashReader(s1_client, timeout_ms=int(1000 * args.s1_valuation_seconds))
            report = replay_funded_decisions(args.replay_tape, replay_engine, ctrl,
                                             s1_inquiry_consumer=s1_consumer, max_standalone_drawdown_usd=drawdown,
                                             s1_cash_reader=cash_reader, s1_research_scopes=frozenset(args.s1_research_scope),
                                             s1_valuation_seconds=args.s1_valuation_seconds)
            print(json.dumps(report, indent=2, default=str))
        finally:
            replay_engine.close()
            if s1_client is not None:
                s1_client.http.close()
                s1_client.db.close()
        return

    mode = ExecutionMode.LIVE_ARMED if (args.mode == "live" and args.arm_token == LIVE_ARM_TOKEN) else ExecutionMode.PAPER_ONLY
    dry_run = mode is not ExecutionMode.LIVE_ARMED
    creds = load_credentials(execution_mode=mode)
    eng = UniversalExecutionEngine(creds=creds, execution_mode=mode, arm_token=args.arm_token, quote_exploration=probe)
    if args.checkpoint_path is not None:
        eng.load_checkpoint(args.checkpoint_path, now_ms=int(time.time() * 1000))

    ing = UniversalMarketIngestor(
        creds=creds,
        rulebook_cache_dir=Path("data/rulebook_cache"),
        settlement_bounds=bounds,
        public_trades_since_ms=args.public_trades_since_ms,
        execution_ledger_path=eng.execution_ledger.path,
    )
    from semarb.universe.shadow_runner import UniversalShadowTapeStore

    executor = ThreadPoolExecutor(max_workers=1, thread_name_prefix="semarb-market")
    researcher = UniversalLatentWorldModel()
    research_run: Future[SemanticSearchPublication] | None = None
    research_publication: SemanticSearchPublication | None = None
    cash_client = None
    cash_worker = None
    cash_run: Future[dict[str, Any]] | None = None
    cash_snapshot: tuple[str, int] | None = None

    def record_cash_research() -> None:
        if cash_run is None or cash_snapshot is None:
            return
        snapshot_id, inputs_as_of_ms = cash_snapshot
        try:
            report = cash_run.result()
        except (RuntimeError, ValueError, KeyError) as exc:
            report = {"error": str(exc), "error_kind": type(exc).__name__}
        eng.execution_ledger.record_decision(
            policy="s1_cash_research", commit_sha="", arm="observed_inputs", ts_ms=int(time.time() * 1000),
            action={}, state={"snapshot_id": snapshot_id, "inputs_as_of_ms": inputs_as_of_ms},
            alternatives=({"s1_cash_research": report},),
        )

    try:
        if args.s1_research_cache is not None:
            from s1lab.client import Client

            from semarb.live.s1_research import research_cash_snapshot

            cash_client = Client(cache_path=args.s1_research_cache)
            cash_reader = WorkspaceCashReader(cash_client, timeout_ms=int(1000 * args.s1_valuation_seconds))
            cash_worker = ThreadPoolExecutor(max_workers=1, thread_name_prefix="semarb-s1")
            cash_events = frozenset(args.s1_research_scope)
        if args.tape_db is not None and args.tape_db.exists():
            try:
                _seed_store = UniversalShadowTapeStore(args.tape_db, read_only=True)
                try:
                    ing.seed_known_combo_legs(_seed_store.load_known_combo_legs())
                finally:
                    _seed_store.close()
            except Exception:
                pass

        rfq_stream = ing.ensure_rfq_stream_started()
        rfq_transitions: dict[str, str] = {}
        previous_epoch = None
        active_entailment = None

        def service_quote_events(timeout: float = 0.0) -> None:
            if rfq_stream is None:
                return
            rfq_transitions.update(eng.service_rfq_quote_events(
                rfq_stream.wait_quote_events(timeout), dry_run=dry_run, entailment_graph=active_entailment,
            ))

        def run_market_work(work: Callable[[], _WorkResult]) -> _WorkResult:
            future = executor.submit(work)
            if rfq_stream is not None:
                future.add_done_callback(lambda _: rfq_stream.wake_quote_waiter())
                while not future.done():
                    service_quote_events(timeout=1.0)
                service_quote_events()
            return future.result()

        def search(snapshot: UniversalSnapshot, future: Future[SemanticSearchPublication]) -> None:
            try:
                future.set_result(researcher.search_market_proposals(snapshot))
            except Exception as exc:
                future.set_exception(exc)

        def record(snapshot: UniversalSnapshot, path: Path) -> None:
            store = UniversalShadowTapeStore(path)
            try:
                store.record_snapshot(snapshot)
            finally:
                store.close()

        cycle_num = 0
        while args.cycles == 0 or cycle_num < args.cycles:
            cycle_num += 1
            eng.cycle_index += 1
            rfq_transitions.clear()
            service_quote_events()
            previous_opening = (eng._baseline_anchored, eng.scoreboard.opening_rebate_amount)
            eng.reconcile_live_accounts_read_only()
            if args.checkpoint_path is not None and previous_opening != (eng._baseline_anchored, eng.scoreboard.opening_rebate_amount):
                eng.save_checkpoint(args.checkpoint_path)
            eng.resume_authorized_cancellations(dry_run=dry_run)
            service_quote_events()
            epoch = rfq_stream.connection_epoch if rfq_stream else None
            if cycle_num == 1 or epoch is None or epoch != previous_epoch or any(
                q.wire_instruction_id is not None and q.is_information_barrier_active
                and q.state is not RFQQuoteLifecycleState.QUOTED for q in eng.compliance.quotes.values()
            ):
                rfq_transitions.update(eng.recover_active_rfq_quotes(dry_run=dry_run, entailment_graph=active_entailment))
            previous_epoch = epoch

            recurring_hot_slugs = load_recurring_rfq_hot_slugs(args.tape_db, max_slugs=80)
            owned_pmus_slugs = [l.instrument_id for l in eng.owned_inventory if l.venue is VenueKind.PMUS and not l.is_combo]
            owned_kalshi_tickers = [l.instrument_id for l in eng.owned_inventory if l.venue is VenueKind.KALSHI]

            snap = run_market_work(lambda: ing.capture_snapshot(
                pmus_max_events=(None if args.pmus_max_events <= 0 else args.pmus_max_events),
                kalshi_max_events=(None if args.kalshi_max_events <= 0 else args.kalshi_max_events),
                max_pmus_pdfs=None,
                enrich_pmus_l2_max=None,
                rfq_limit=None,
                rfq_enrich_max=None,
                hot_pmus_slugs=owned_pmus_slugs + recurring_hot_slugs,
                hot_kalshi_tickers=owned_kalshi_tickers,
                use_ws_l2=True,
                enrich_kalshi_l2=True,
                promote_rfq_constituents=True,
            ))
            if args.record_tape is not None:
                run_market_work(lambda: record(snap, args.record_tape))
            if research_run is not None and research_run.done():
                try:
                    research_publication = research_run.result()
                except Exception as exc:
                    print(f"Semantic search awaits an updated publication: {exc}", file=sys.stderr)
                research_run = None
            if research_run is None and (args.cycles == 0 or cycle_num < args.cycles):
                research_run = Future()
                Thread(target=search, args=(snap, research_run), name="semarb-semantic-search", daemon=True).start()
            mids_observed = eng.observe_snapshot_midpoints_diagnostic(snap.all_markets)
            summary, books_by_inst, demand_count = eng.price_market_snapshot(
                ctrl, snap, s1_inquiry_consumer=s1_consumer, max_standalone_drawdown_usd=drawdown,
                demand_tape=args.tape_db, ingestor=ing, while_pricing=run_market_work,
                semantic_search=research_publication,
            )
            if cash_worker is not None:
                if cash_run is not None and cash_run.done():
                    record_cash_research()
                    cash_run = None
                if cash_run is None:
                    cash_snapshot = snap.snapshot_id, snap.as_of_ms
                    cash_run = cash_worker.submit(
                        research_cash_snapshot, snap, summary.decisions, cash_reader,
                        events=cash_events, valuation_seconds=args.s1_valuation_seconds,
                    )
            active_entailment = summary.discovery.entailment_graph
            rfq_constituents = {
                r.rfq_id: tuple(dict.fromkeys(l.market_id for l in r.legs if l.market_id))
                for r in snap.rfqs
            }
            receipts = eng.process_controller_cycle(
                summary,
                rfq_constituents_by_id=rfq_constituents,
                current_books_by_instrument=books_by_inst,
                dry_run=dry_run,
            )
            cov_dict = asdict(snap.coverage) if snap.coverage is not None else {}
            rho_clr = summary.endogenous_capital_rate.rho_clearing_per_dollar_hour if summary.endogenous_capital_rate else 0.0
            rho_src = summary.endogenous_capital_rate.source if summary.endogenous_capital_rate else "none"
            eng.last_cycle_telemetry = {
                "snapshot_id": snap.snapshot_id,
                "events_captured": len(snap.events),
                "markets_captured": len(snap.all_markets),
                "catalog_coverage": cov_dict,
                "rfqs_observed": len(snap.rfqs),
                "rfq_trades_observed": len(snap.rfq_trades),
                "public_demand_legs_matched": demand_count,
                "midpoints_observed_diagnostic": mids_observed,
                "fill_tilt_learners_calibrated": sum(1 for lr in eng.fill_tilt_learners.values() if lr.sample_count > 0),
                "endogenous_rho_clearing_per_dollar_hour": rho_clr,
                "endogenous_rho_source": rho_src,
                "entailment_edges_count": summary.entailment_edges_count,
                "cardinality_bounds_count": summary.cardinality_bounds_count,
                "sequence_selected_count": len(summary.sequence_allocation.selected_candidate_ids) if summary.sequence_allocation else 0,
                "sequence_lp_duality_gap_usd": summary.sequence_allocation.lp_duality_gap_usd if summary.sequence_allocation else 0.0,
                "ranked_voi_count": len(summary.ranked_information_actions),
                "s1_resolution": (
                    {
                        "queries_extracted": summary.s1_resolution_report.queries_extracted,
                        "certificates_validated": summary.s1_resolution_report.certificates_validated,
                        "certificates_rejected": summary.s1_resolution_report.certificates_rejected,
                        "applied_event_ids": list(summary.s1_resolution_report.applied_event_ids),
                    }
                    if summary.s1_resolution_report is not None
                    else None
                ),
                "subbasket_events_analyzed": summary.subbasket_events_analyzed,
                "subbasket_arb_hits": summary.subbasket_arb_hits,
                "decisions_count": len(summary.decisions),
                "receipts_this_cycle": len(receipts),
                "rfq_quote_transitions": dict(rfq_transitions),
                "semantic_search_publication_id": summary.discovery.search_publication_id,
                "semantic_search_running": research_run is not None and not research_run.done(),
                "s1_publication_error": publications.error if publications is not None else None,
            }
            out_path = eng.export_state_json(args.state_out)
            eng.append_equity_history(args.equity_history)
            if args.checkpoint_path is not None:
                eng.save_checkpoint(args.checkpoint_path)

            if args.cycles == 1:
                print(json.dumps({"state_path": str(out_path), **eng.export_state_dict()}, indent=2))
            else:
                drift = eng.last_reconciliation.unattributed_cash_drift_usd if eng.last_reconciliation else None
                drift_text = f"${drift:.4f}" if drift is not None else "unresolved"
                print(
                    f"[stage3 cycle={eng.cycle_index} mode={mode.value}] "
                    f"evs={len(snap.events)} mkts={len(snap.all_markets)} "
                    f"complete=(pmus:{cov_dict.get('pmus_catalog_complete')},kalshi:{cov_dict.get('kalshi_catalog_complete')}) "
                    f"cache={cov_dict.get('catalog_served_from_cache')} "
                    f"l2=(ws:{cov_dict.get('pmus_ws_l2_hydrated_count',0)},k:{cov_dict.get('kalshi_batch_l2_hydrated_count',0)}) "
                    f"rfqs={len(snap.rfqs)} pub_legs={demand_count} "
                    f"mids={mids_observed} sub_hits={summary.subbasket_arb_hits} receipts={len(receipts)} "
                    f"drift={drift_text}",
                    flush=True,
                )
            if args.cycles == 0 or cycle_num < args.cycles:
                interval = max(0.0, args.interval_sec)
                if rfq_stream is None:
                    time.sleep(interval)
                else:
                    next_capture = time.monotonic() + interval
                    while (remaining := next_capture - time.monotonic()) > 0:
                        service_quote_events(timeout=remaining)
    except KeyboardInterrupt:
        pass
    finally:
        if cash_worker is not None:
            cash_worker.shutdown(cancel_futures=True)
        if cash_run is not None and not cash_run.cancelled():
            record_cash_research()
        if cash_client is not None:
            cash_client.http.close()
            cash_client.db.close()
        executor.shutdown()
        ing.close()
        eng.close()


if __name__ == "__main__":
    _cli_main()
