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

from dataclasses import asdict, dataclass, field
from datetime import datetime, timezone
import enum
from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Any, Mapping, Sequence
import uuid

import httpx

from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.async_execution import FragilityLeg, sort_by_fragility_index
from semarb.growth.capacity_combo_voi import ActionConditionalEProcess
from semarb.growth.coverable_policy import (
    CalibrationKind,
    ConcreteOrderLeg,
    CoveredRFQQuotePlan,
    FundedPolicy,
    InventoryLot,
    LotActionKind,
    LotContinuationOption,
)
from semarb.latent.controller import (
    BothSidesDecision,
    ControllerCycleSummary,
    DecisionActionKind,
)
from semarb.live.auth import CredentialBundle, ExecutionMode
from semarb.live.execution_state import OrderLifecycleState
from semarb.live.feeds import KALSHI_BASE, PMUS_API, USER_AGENT, _frac
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    PMUS_EMPIRICAL_FEES,
    VenueFeeSchedule,
)


LIVE_ARM_TOKEN = "CONFIRM_LIVE_CAPITAL"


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
    if not (Fraction(0) < limit_price < Fraction(1)):
        raise ValueError(f"Kalshi limit_price must lie in (0, 1), got {limit_price}")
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
        "count": f"{float(quantity):.2f}",
        "price": f"{float(px):.4f}",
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
    last_look_deadline_ms: int | None = None
    crossing_timer_deadline_ms: int | None = None

    @property
    def is_information_barrier_active(self) -> bool:
        return self.state in (
            RFQQuoteLifecycleState.QUOTED,
            RFQQuoteLifecycleState.ACCEPTED_LAST_LOOK,
            RFQQuoteLifecycleState.CONFIRMED_CROSSING_TIMER,
        )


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

    def encumbered_qty_for_lot(self, lot_id: str, *, exclude_quote_id: str | None = None) -> float:
        """Total contracts of `lot_id` currently encumbered by active (non-terminal) RFQ quotes."""
        return sum(
            q.quantity_contracts
            for qid, q in self.quotes.items()
            if q.is_information_barrier_active and qid != exclude_quote_id and lot_id in q.cover_lot_ids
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
    ) -> None:
        """Validate Rule 5.3(n)(ii) two-sided quote, collateralization, and pre-existing cover."""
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
        for lot in cover_lots:
            if lot.acquired_at_ms > 0 and rfq_seen_at_ms > 0 and lot.acquired_at_ms >= rfq_seen_at_ms:
                msg = (
                    f"Rule 5.3(n)(vii): cover lot {lot.lot_id or lot.instrument_id} acquired_at_ms={lot.acquired_at_ms} "
                    f">= rfq_seen_at_ms={rfq_seen_at_ms} (looks like prohibited pre-hedging!)"
                )
                self.blocked_violations.append({"rule": "5.3(n)(vii)", "rfq_id": rfq_id, "reason": msg})
                raise Rule53nComplianceViolation(msg)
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

    def on_requester_acceptance(self, quote_id: str, *, accepted_at_ms: int) -> ActiveRFQQuoteState:
        st = self.quotes[quote_id]
        st.state = RFQQuoteLifecycleState.ACCEPTED_LAST_LOOK
        window_ms = 1_000 if st.is_accelerated else 30_000
        st.last_look_deadline_ms = accepted_at_ms + window_ms
        return st

    def can_confirm_last_look(
        self,
        quote_id: str,
        *,
        now_ms: int,
        current_owned_lots: Sequence[InventoryLot],
    ) -> tuple[bool, str]:
        """Verify last-look deadline AND that pre-existing covering inventory is still intact."""
        st = self.quotes.get(quote_id)
        if st is None:
            return False, "unknown_quote_id"
        if st.state is not RFQQuoteLifecycleState.ACCEPTED_LAST_LOOK:
            return False, f"invalid_state:{st.state.value}"
        if st.last_look_deadline_ms is not None and now_ms > st.last_look_deadline_ms:
            st.state = RFQQuoteLifecycleState.EXPIRED
            return False, "last_look_window_expired"
        owned_by_id = {
            (l.lot_id or f"{l.venue.value}:{l.instrument_id}"): l
            for l in current_owned_lots
            if abs(l.net_qty) > 0
        }
        for cid in st.cover_lot_ids:
            lot = owned_by_id.get(cid)
            other_enc = self.encumbered_qty_for_lot(cid, exclude_quote_id=quote_id)
            unencumbered = (float(abs(lot.net_qty)) - other_enc) if lot is not None else 0.0
            if lot is None or unencumbered + 1e-9 < st.quantity_contracts:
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


def _format_qty_decimal(qty: Fraction, min_step: Fraction = Fraction(1, 100)) -> str:
    """Format exact decimal quantity quantized down to `min_step` (e.g. '10.25' or '10')."""
    if qty <= 0 or min_step <= 0:
        raise ValueError(f"Invalid qty={qty} or min_step={min_step}")
    steps = int(qty // min_step)
    if steps <= 0:
        raise ValueError(f"Quantity {qty} is smaller than min_trade_qty {min_step}")
    q_quant = steps * min_step
    val = float(q_quant)
    s = f"{val:.6f}".rstrip("0").rstrip(".")
    return s or "0"


def _format_price_decimal(px: Fraction, decimals: int = 4) -> str:
    if not (Fraction(0) < px < Fraction(1)):
        raise ValueError(f"Contract price must lie strictly in (0, 1), got {px}")
    s = f"{float(px):.{decimals}f}".rstrip("0").rstrip(".")
    return s if "." in s else f"{s}.0"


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
    """Exact non-collapsing state parsed from a PMUS `POST /v2/orders` HTTP response."""

    order_id: str | None
    lifecycle_state: OrderLifecycleState
    filled_qty: Fraction
    leaves_qty: Fraction | None
    avg_fill_price: Fraction | None
    upfront_fee_usd: Fraction
    error_reason: str | None = None


def parse_pmus_v2_order_response(
    status_code: int,
    body: Mapping[str, Any],
    *,
    requested_qty: Fraction,
) -> ParsedV2OrderResponse:
    """Parse exact PMUS `/v2/orders` response without collapsing `UNKNOWN` into zero fills."""
    if status_code == 503:
        return ParsedV2OrderResponse(
            order_id=str(body.get("id") or "") or None,
            lifecycle_state=OrderLifecycleState.UNKNOWN,
            filled_qty=Fraction(0),
            leaves_qty=None,
            avg_fill_price=None,
            upfront_fee_usd=Fraction(0),
            error_reason="ORDER_OUTCOME_UNKNOWN",
        )
    if status_code == 400:
        msg = str(body.get("message") or body.get("error") or "BAD_REQUEST")
        return ParsedV2OrderResponse(
            order_id=None,
            lifecycle_state=OrderLifecycleState.REJECTED,
            filled_qty=Fraction(0),
            leaves_qty=Fraction(0),
            avg_fill_price=None,
            upfront_fee_usd=Fraction(0),
            error_reason=msg,
        )
    if status_code != 200:
        return ParsedV2OrderResponse(
            order_id=str(body.get("id") or "") or None,
            lifecycle_state=OrderLifecycleState.UNKNOWN,
            filled_qty=Fraction(0),
            leaves_qty=None,
            avg_fill_price=None,
            upfront_fee_usd=Fraction(0),
            error_reason=f"HTTP_{status_code}",
        )

    order_id = str(body.get("id") or body.get("orderId") or "") or None
    executions = body.get("executions") or []
    filled = Fraction(0)
    notional = Fraction(0)
    fee_tot = Fraction(0)
    saw_terminal_cancel = False

    if isinstance(executions, list):
        for ex in executions:
            if not isinstance(ex, Mapping):
                continue
            ex_type = str(ex.get("type") or ex.get("executionType") or "").upper()
            q = _frac(ex.get("lastShares") or ex.get("quantity") or ex.get("filledQuantity"))
            px = _frac(ex.get("lastPx") or (ex.get("price") or {}).get("value") if isinstance(ex.get("price"), Mapping) else ex.get("price"))
            fee = _frac(ex.get("fee") or ex.get("commission")) or Fraction(0)
            if q is not None and q > 0 and ("FILL" in ex_type or "TRADE" in ex_type or ex_type == ""):
                filled += q
                if px is not None and px > 0:
                    notional += q * px
                fee_tot += fee
            if any(tok in ex_type for tok in ("CANCEL", "EXPIRE", "REJECT")):
                saw_terminal_cancel = True

    leaves = max(Fraction(0), requested_qty - filled)
    avg_px = (notional / filled) if filled > 0 and notional > 0 else None
    if filled >= requested_qty and requested_qty > 0:
        state = OrderLifecycleState.FILLED
    elif filled > 0 and saw_terminal_cancel:
        state = OrderLifecycleState.EXPIRED
    elif filled > 0:
        state = OrderLifecycleState.PARTIALLY_FILLED
    elif saw_terminal_cancel:
        state = OrderLifecycleState.EXPIRED
    else:
        state = OrderLifecycleState.WORKING

    return ParsedV2OrderResponse(
        order_id=order_id,
        lifecycle_state=state,
        filled_qty=filled,
        leaves_qty=leaves,
        avg_fill_price=avg_px,
        upfront_fee_usd=fee_tot,
    )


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
    expected_cash_usd: float
    observed_exchange_cash_usd: float
    unattributed_cash_drift_usd: float
    locked_open_buying_power_usd: float
    rebate_activities_count: int
    rebates_credited_usd: float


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

        # Realized cash ledger (strictly separated from open locked positions so cash reconciliation is exact!)
        self.completed_trades_count: int = 0
        self.completed_position_realized_pnl_usd: float = 0.0
        self.open_locked_positions_count: int = 0
        self.open_locked_floor_pnl_usd: float = 0.0
        self.open_locked_bp_usd: float = 0.0
        self._open_positions: dict[str, dict[str, Any]] = {}
        self.incomplete_trades_count: int = 0
        self.incomplete_partial_fill_loss_usd: float = 0.0
        self.upfront_fees_paid_usd: float = 0.0
        self.rebates_credited_usd: float = 0.0
        self.seen_rebate_tx_ids: set[str] = set()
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
        else:
            self.real_exchange_fills_count += 1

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
        else:
            self.real_exchange_fills_count += 1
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

    def reconcile_exchange_rebate_activities(self, activities: Sequence[Mapping[str, Any]]) -> float:
        """Ingest PMUS `/v1/portfolio/activities` and credit `ACTIVITY_TYPE_TAKER_FEE_REBATE` idempotently."""
        newly_credited = 0.0
        for act in activities:
            act_type = str(act.get("type") or "")
            if act_type != "ACTIVITY_TYPE_TAKER_FEE_REBATE":
                continue
            abc = act.get("accountBalanceChange") if isinstance(act.get("accountBalanceChange"), Mapping) else {}
            tx_id = str(act.get("transactionId") or act.get("id") or abc.get("transactionId") or "")
            if not tx_id or tx_id in self.seen_rebate_tx_ids:
                continue
            amt: Fraction | None = None
            # Exact PMUS production schema: act["accountBalanceChange"]["amount"]["value"]
            if isinstance(abc.get("amount"), Mapping):
                amt = _frac(abc["amount"].get("value"))
            elif abc.get("amount") is not None:
                amt = _frac(abc.get("amount"))
            if amt is None:
                if isinstance(act.get("amount"), Mapping):
                    amt = _frac(act["amount"].get("value"))
                else:
                    amt = _frac(act.get("amount"))
            if amt is None and isinstance(act.get("cashAmount"), Mapping):
                amt = _frac(act["cashAmount"].get("value"))
            if amt is not None and amt > 0:
                self.seen_rebate_tx_ids.add(tx_id)
                self.rebates_credited_usd += float(amt)
                newly_credited += float(amt)
        return newly_credited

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
        observed_exchange_cash_usd: float,
        locked_open_buying_power_usd: float = 0.0,
    ) -> ExchangeReconciliationSnapshot:
        """Check 1-to-1 cash conservation against live exchange balances."""
        expected_cash = (
            self.starting_cash_usd
            + self.completed_position_realized_pnl_usd
            - self.incomplete_partial_fill_loss_usd
            + self.rebates_credited_usd
            - float(locked_open_buying_power_usd)
        )
        drift = float(observed_exchange_cash_usd) - expected_cash
        return ExchangeReconciliationSnapshot(
            reconciled_at_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            starting_cash_usd=round(self.starting_cash_usd, 6),
            expected_cash_usd=round(expected_cash, 6),
            observed_exchange_cash_usd=round(float(observed_exchange_cash_usd), 6),
            unattributed_cash_drift_usd=round(drift, 6),
            locked_open_buying_power_usd=round(float(locked_open_buying_power_usd), 6),
            rebate_activities_count=len(self.seen_rebate_tx_ids),
            rebates_credited_usd=round(self.rebates_credited_usd, 6),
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
            "upfront_fees_paid_usd": round(self.upfront_fees_paid_usd, 4),
            "rebates_credited_usd": round(self.rebates_credited_usd, 4),
            "rebate_tx_count": len(self.seen_rebate_tx_ids),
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
    accepted: bool
    dry_run: bool
    status: str
    order_ids: tuple[str, ...]
    submitted_payloads: tuple[dict[str, Any], ...]
    expected_settlement_floor_usd: float
    realized_or_simulated_pnl_usd: float
    upfront_fees_usd: float
    buying_power_used_usd: float
    carried_residual_note: str = ""
    block_reason: str | None = None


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
        starting_pmus_cash_usd: float = 155.4499,
        starting_kalshi_cash_usd: float = 22.6900,
        reserve_floor_fraction: Fraction = Fraction(25, 100),
        max_single_trade_fraction: Fraction = Fraction(35, 100),
        http_client: httpx.Client | None = None,
        timeout: float = 10.0,
    ) -> None:
        self.creds = creds
        self.execution_mode = execution_mode
        self._armed = (execution_mode is ExecutionMode.LIVE_ARMED and arm_token == LIVE_ARM_TOKEN)
        self._owns_client = http_client is None
        self.http = http_client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json", "Content-Type": "application/json"},
        )
        self.risk = LiveRiskController(
            starting_equity_by_venue={
                VenueKind.PMUS: Fraction(starting_pmus_cash_usd).limit_denominator(10_000),
                VenueKind.KALSHI: Fraction(starting_kalshi_cash_usd).limit_denominator(10_000),
            },
            reserve_floor_fraction=reserve_floor_fraction,
            max_single_trade_fraction=max_single_trade_fraction,
            min_order_notional_usd=Fraction(1, 100),  # Supports PMUS /v2/orders fractional 0.01 sizing!
        )
        self.compliance = Rule53nComplianceGuard()
        self.scoreboard = MonetaryScoreboard(
            starting_cash_usd=starting_pmus_cash_usd + starting_kalshi_cash_usd,
        )
        self.owned_inventory: list[InventoryLot] = []
        self.receipts: list[PolicyExecutionReceipt] = []
        self.free_bp_by_venue: dict[VenueKind, float] = {
            VenueKind.PMUS: float(starting_pmus_cash_usd),
            VenueKind.KALSHI: float(starting_kalshi_cash_usd),
        }
        self.last_reconciliation: ExchangeReconciliationSnapshot | None = None

    @property
    def is_live_armed(self) -> bool:
        return self._armed

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    # ------------------------------------------------------------------ #
    # Read-Only Exchange Balance & Activity Reconciliation
    # ------------------------------------------------------------------ #

    def reconcile_live_accounts_read_only(self) -> ExchangeReconciliationSnapshot:
        """Strictly read-only sync of live PMUS/Kalshi balances, open positions & rebate activities."""
        pmus_cash = self.free_bp_by_venue.get(VenueKind.PMUS, 0.0)
        kalshi_cash = self.free_bp_by_venue.get(VenueKind.KALSHI, 0.0)
        locked_bp = 0.0

        if self.creds is not None and self.creds.pmus is not None:
            p_bal = "/v1/account/balances"
            r = self.http.get(
                f"{PMUS_API}{p_bal}",
                headers={**self.creds.pmus.sign_headers("GET", p_bal), "User-Agent": USER_AGENT},
            )
            if r.status_code == 200:
                bals = r.json().get("balances") or []
                if bals:
                    bp = _frac(bals[0].get("buyingPower"))
                    margin = _frac(bals[0].get("marginRequirement")) or Fraction(0)
                    if bp is not None:
                        pmus_cash = float(bp)
                        self.free_bp_by_venue[VenueKind.PMUS] = pmus_cash
                        self.risk.update_venue_equity(VenueKind.PMUS, bp + margin)
                    locked_bp += float(margin)

            p_pos = "/v1/portfolio/positions"
            rp = self.http.get(
                f"{PMUS_API}{p_pos}",
                headers={**self.creds.pmus.sign_headers("GET", p_pos), "User-Agent": USER_AGENT},
            )
            if rp.status_code == 200:
                raw_pos = rp.json().get("positions") or {}
                if isinstance(raw_pos, Mapping):
                    hydrated_pmus: list[InventoryLot] = []
                    for slug, entry in raw_pos.items():
                        if not isinstance(entry, Mapping) or entry.get("expired"):
                            continue
                        nq = _frac(entry.get("netPosition") or entry.get("quantity"))
                        if nq is None or nq == 0:
                            continue
                        avg_px = _frac(entry.get("avgPx") or (entry.get("cost") or {}).get("value") if isinstance(entry.get("cost"), Mapping) else entry.get("avgPrice")) or Fraction(1, 2)
                        hydrated_pmus.append(
                            InventoryLot(
                                venue=VenueKind.PMUS,
                                instrument_id=str(slug),
                                net_qty=nq,
                                avg_entry_price=avg_px,
                                is_combo=str(slug).startswith("crossd-"),
                                lot_id=f"live_pmus:{slug}",
                                acquired_at_ms=1,  # Pre-existing live exchange position
                            )
                        )
                    self.owned_inventory = [l for l in self.owned_inventory if l.venue is not VenueKind.PMUS] + hydrated_pmus

            p_act = "/v1/portfolio/activities"
            ra = self.http.get(
                f"{PMUS_API}{p_act}",
                headers={**self.creds.pmus.sign_headers("GET", p_act), "User-Agent": USER_AGENT},
            )
            if ra.status_code == 200:
                acts = ra.json().get("activities") or []
                if isinstance(acts, list):
                    self.scoreboard.reconcile_exchange_rebate_activities(acts)

        if self.creds is not None and self.creds.kalshi is not None:
            p_kbal = "/trade-api/v2/portfolio/balance"
            rk = self.http.get(
                f"{KALSHI_BASE}{p_kbal}",
                headers={**self.creds.kalshi.sign_headers("GET", p_kbal), "User-Agent": USER_AGENT},
            )
            if rk.status_code == 200:
                data = rk.json()
                bal_cents = data.get("balance")
                if bal_cents is not None:
                    kalshi_cash = float(bal_cents) / 100.0
                    self.free_bp_by_venue[VenueKind.KALSHI] = kalshi_cash
                    self.risk.update_venue_equity(VenueKind.KALSHI, Fraction(int(bal_cents), 100))

            p_kpos = "/trade-api/v2/portfolio/positions"
            rkp = self.http.get(
                f"{KALSHI_BASE}{p_kpos}",
                headers={**self.creds.kalshi.sign_headers("GET", p_kpos), "User-Agent": USER_AGENT},
            )
            if rkp.status_code == 200:
                hydrated_ka: list[InventoryLot] = []
                for entry in rkp.json().get("market_positions") or []:
                    if not isinstance(entry, Mapping):
                        continue
                    nq = _frac(entry.get("position"))
                    ticker = str(entry.get("ticker") or "")
                    if not ticker or nq is None or nq == 0:
                        continue
                    exp_cents = _frac(entry.get("market_exposure")) or Fraction(0)
                    avg_px = (abs(exp_cents) / (Fraction(100) * abs(nq))) if nq != 0 else Fraction(1, 2)
                    avg_px = max(Fraction(1, 100), min(Fraction(99, 100), avg_px))
                    hydrated_ka.append(
                        InventoryLot(
                            venue=VenueKind.KALSHI,
                            instrument_id=ticker,
                            net_qty=nq,
                            avg_entry_price=avg_px,
                            is_combo=False,
                            lot_id=f"live_kalshi:{ticker}",
                            acquired_at_ms=1,
                        )
                    )
                self.owned_inventory = [l for l in self.owned_inventory if l.venue is not VenueKind.KALSHI] + hydrated_ka

        rec = self.scoreboard.reconcile_cash(
            observed_exchange_cash_usd=pmus_cash + kalshi_cash,
            locked_open_buying_power_usd=locked_bp,
        )
        self.last_reconciliation = rec
        return rec

    # ------------------------------------------------------------------ #
    # Hard Single-Policy Validation Gate
    # ------------------------------------------------------------------ #

    def validate_funded_policy(self, policy: FundedPolicy) -> tuple[bool, str | None]:
        """Verify EVERY Single-Policy Reconstruction, calibration, compliance & risk invariant."""
        if not policy.order_legs:
            return False, "empty_order_legs"
        for leg in policy.order_legs:
            if leg.venue is VenueKind.PM_INTL_SIGNAL:
                raise PermissionError("HARD BLOCK: PM_INTL_SIGNAL is strictly non-executable")
            if leg.quantity <= 0:
                return False, f"non_positive_leg_quantity:{leg.instrument_id}"

        halted, halt_reason = self.scoreboard.is_strategy_halted(policy.strategy_family)
        if halted:
            return False, f"strategy_halted:{halt_reason}"

        if not policy.executable_ready:
            return False, policy.block_reason or "policy_not_executable_ready"

        if (
            policy.calibration_kind is CalibrationKind.UNCALIBRATED_PRIOR
            and policy.settlement_floor_usd <= 0.0
        ):
            return False, "uncalibrated_prior_without_positive_settlement_floor"

        if self.risk.kill_switch_tripped:
            return False, f"kill_switch_active:{self.risk.kill_reason}"

        # Per-venue buying power, hard equity reserve floor headroom & single-trade cap check!
        bp_by_venue: dict[VenueKind, float] = {}
        for leg in policy.order_legs:
            bp_by_venue[leg.venue] = bp_by_venue.get(leg.venue, 0.0) + float(leg.buying_power_usd)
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

    def _submit_pmus_v2_order(
        self,
        leg: ConcreteOrderLeg,
        *,
        time_in_force: str,
        dry_run: bool,
        triggered_by_rfq_id: str | None = None,
    ) -> tuple[dict[str, Any], ParsedV2OrderResponse]:
        if leg.venue is VenueKind.PM_INTL_SIGNAL:
            raise PermissionError("HARD BLOCK: PM_INTL_SIGNAL is non-executable")
        # HARD Rule 5.3(n)(vii) information barrier check BEFORE any order leaves!
        self.compliance.check_order_action_allowed(
            action="create",
            instrument_id=leg.instrument_id,
            triggered_by_rfq_id=triggered_by_rfq_id,
        )
        payload = build_pmus_v2_order_payload(
            market_slug=leg.instrument_id,
            side=leg.side,
            limit_price=leg.limit_price,
            quantity=leg.quantity,
            min_trade_qty=leg.min_trade_qty,
            time_in_force=time_in_force,
            post_only=leg.post_only,
        )
        idem_key = f"semarb-{uuid.uuid4().hex[:20]}"

        if dry_run or not self._armed:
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
        hdrs = {
            **self.creds.pmus.sign_headers("POST", path),
            "Idempotency-Key": idem_key,
            "User-Agent": USER_AGENT,
        }
        resp = self.http.post(f"{PMUS_API}{path}", headers=hdrs, json=payload)
        try:
            body = resp.json()
        except Exception:
            body = {"raw": resp.text}
        return payload, parse_pmus_v2_order_response(resp.status_code, body, requested_qty=leg.quantity)

    def _submit_pmus_rfq_quote(
        self,
        *,
        rfq_id: str,
        our_ask_for_requester_buy: Fraction,
        our_bid_for_requester_sell: Fraction,
        dry_run: bool,
    ) -> tuple[dict[str, Any], str | None, str | None]:
        payload = build_pmus_rfq_quote_payload(
            rfq_id=rfq_id,
            our_ask_for_requester_buy=our_ask_for_requester_buy,
            our_bid_for_requester_sell=our_bid_for_requester_sell,
            rest_remainder=False,
            post_only=True,
        )
        if dry_run or not self._armed:
            return payload, f"paper-rfq-q-{uuid.uuid4().hex[:10]}", None

        if self.creds is None or self.creds.pmus is None:
            raise RuntimeError("PMUS credentials required for LIVE_ARMED RFQ quote submission")
        path = "/v1/rfqs/quotes"
        hdrs = {**self.creds.pmus.sign_headers("POST", path), "User-Agent": USER_AGENT}
        resp = self.http.post(f"{PMUS_API}{path}", headers=hdrs, json=payload)
        if resp.status_code != 200:
            return payload, None, f"HTTP_{resp.status_code}:{resp.text[:160]}"
        body = resp.json()
        return payload, str(body.get("quoteId") or ""), None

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
        path = f"/v1/rfqs/{rfq_id}/quotes/{quote_id}/confirm"
        hdrs = {**self.creds.pmus.sign_headers("PUT", path), "User-Agent": USER_AGENT}
        resp = self.http.put(f"{PMUS_API}{path}", headers=hdrs, json={})
        if resp.status_code != 200:
            return False, f"HTTP_{resp.status_code}:{resp.text[:160]}"
        return True, None

    def _submit_kalshi_v2_order(
        self,
        leg: ConcreteOrderLeg,
        *,
        time_in_force: str,
        dry_run: bool,
        reduce_only: bool = False,
    ) -> tuple[dict[str, Any], str | None, OrderLifecycleState]:
        cid = f"semarb-k-{uuid.uuid4().hex[:14]}"
        payload = build_kalshi_v2_order_payload(
            ticker=leg.instrument_id,
            side=leg.side,
            limit_price=leg.limit_price,
            quantity=leg.quantity,
            client_order_id=cid,
            time_in_force=time_in_force,
            post_only=leg.post_only,
            reduce_only=reduce_only,
        )
        if dry_run or not self._armed:
            st = OrderLifecycleState.FILLED if time_in_force == "ioc" else OrderLifecycleState.WORKING
            return payload, f"paper-kalshi-{uuid.uuid4().hex[:10]}", st

        if self.creds is None or self.creds.kalshi is None:
            raise RuntimeError("Kalshi credentials required for LIVE_ARMED order submission")
        path = "/trade-api/v2/portfolio/events/orders"
        hdrs = {**self.creds.kalshi.sign_headers("POST", path), "User-Agent": USER_AGENT}
        resp = self.http.post(f"{KALSHI_BASE}{path}", headers=hdrs, json=payload)
        if resp.status_code not in (200, 201):
            return payload, None, OrderLifecycleState.REJECTED
        body = resp.json()
        oid = str((body.get("order") or {}).get("order_id") or body.get("order_id") or "")
        return payload, oid or None, OrderLifecycleState.WORKING

    def cancel_all_open_orders(self, *, dry_run: bool = True) -> dict[str, Any]:
        """Emergency cancel-all across PMUS and Kalshi open resting orders (NEVER creates orders!)."""
        res: dict[str, Any] = {"dry_run": dry_run or not self._armed, "pmus": "skipped", "kalshi": "skipped"}
        if dry_run or not self._armed:
            return res
        if self.creds is not None and self.creds.pmus is not None:
            path = "/v1/orders/open/cancel"
            hdrs = {**self.creds.pmus.sign_headers("POST", path), "User-Agent": USER_AGENT}
            r = self.http.post(f"{PMUS_API}{path}", headers=hdrs, json={})
            res["pmus"] = {"status": r.status_code, "body": r.text[:200]}
        if self.creds is not None and self.creds.kalshi is not None:
            p_list = "/trade-api/v2/portfolio/orders"
            rl = self.http.get(
                f"{KALSHI_BASE}{p_list}",
                params={"status": "resting"},
                headers={**self.creds.kalshi.sign_headers("GET", p_list), "User-Agent": USER_AGENT},
            )
            canceled = 0
            if rl.status_code == 200:
                for o in rl.json().get("orders") or []:
                    oid = str(o.get("order_id") or "")
                    if oid:
                        p_del = f"/trade-api/v2/portfolio/orders/{oid}"
                        rd = self.http.delete(
                            f"{KALSHI_BASE}{p_del}",
                            headers={**self.creds.kalshi.sign_headers("DELETE", p_del), "User-Agent": USER_AGENT},
                        )
                        if rd.status_code in (200, 204):
                            canceled += 1
            res["kalshi"] = {"canceled_count": canceled}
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
        dry_run: bool = True,
    ) -> PolicyExecutionReceipt:
        """Quote a 2..50 leg customer RFQ strictly backed by pre-existing owned inventory."""
        now = now_ms if now_ms is not None else int(time.time() * 1000)
        pol = plan.policy
        if pol is None:
            rec = PolicyExecutionReceipt(
                policy_id=f"covered_rfq:{plan.rfq_id[:12]}",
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

        ok, reason = self.validate_funded_policy(pol)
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
        # Validate hard Rule 5.3(n)(ii) & (vii) compliance BEFORE submitting!
        # EXACT VERBATIM POLARITY: maker_ask_price -> PMUS `buyPrice`; maker_bid_price -> PMUS `sellPrice`!
        self.compliance.validate_two_sided_rfq_quote(
            rfq_id=plan.rfq_id,
            rfq_seen_at_ms=rfq_seen_at_ms,
            buy_price_requester=plan.maker_ask_price,
            sell_price_requester=plan.maker_bid_price,
            quantity_contracts=plan.requested_qty_contracts,
            cover_lots=pol.existing_lots,
            free_buying_power_usd=self.free_bp_by_venue.get(VenueKind.PMUS, 0.0),
            required_buying_power_usd=pol.incremental_buying_power_usd,
        )

        payload, quote_id, err = self._submit_pmus_rfq_quote(
            rfq_id=plan.rfq_id,
            our_ask_for_requester_buy=Fraction(plan.maker_ask_price).limit_denominator(10_000),
            our_bid_for_requester_sell=Fraction(plan.maker_bid_price).limit_denominator(10_000),
            dry_run=dry_run,
        )
        if err is not None or not quote_id:
            rec = PolicyExecutionReceipt(
                policy_id=pol.policy_id,
                strategy_family=pol.strategy_family,
                accepted=False,
                dry_run=dry_run or not self._armed,
                status="exchange_error",
                order_ids=(),
                submitted_payloads=(payload,),
                expected_settlement_floor_usd=pol.settlement_floor_usd,
                realized_or_simulated_pnl_usd=0.0,
                upfront_fees_usd=0.0,
                buying_power_used_usd=0.0,
                block_reason=err or "missing_quote_id",
            )
            self.receipts.append(rec)
            return rec

        # Activate hard Rule 5.3(n)(vii) information barrier across ALL constituent legs!
        cover_ids = frozenset(
            (l.lot_id or f"{l.venue.value}:{l.instrument_id}") for l in pol.existing_lots
        )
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
        dry_run: bool = True,
    ) -> tuple[bool, str]:
        """Execute Rule 5.3(n)(iii)-(iv) last-look verification & `PUT .../confirm`."""
        self.compliance.on_requester_acceptance(quote_id, accepted_at_ms=accepted_at_ms)
        ok, reason = self.compliance.can_confirm_last_look(
            quote_id,
            now_ms=now_ms,
            current_owned_lots=self.owned_inventory,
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
        self.scoreboard.record_open_locked_position(
            position_id=f"{lot_prefix}:{quote_id}",
            policy_id=f"covered_rfq:{st.rfq_id[:12]}",
            strategy_family="covered_liability_rfq",
            guaranteed_floor_pnl_usd=floor_net,
            upfront_fee_usd=combo_fee_usd,
            buying_power_locked_usd=bp,
            opened_at_ms=executed_at_ms,
            is_paper_simulation=is_paper_simulation,
            note=f"requester_{requester_side}_filled_combo_locked_until_settlement",
        )
        combo_lot = InventoryLot(
            venue=VenueKind.PMUS,
            instrument_id=st.combo_symbol,
            net_qty=signed_q,
            avg_entry_price=Fraction(execution_price).limit_denominator(10_000),
            is_combo=True,
            lot_id=f"{lot_prefix}:{quote_id}",
            acquired_at_ms=executed_at_ms,
        )
        self.owned_inventory.append(combo_lot)
        return combo_lot

    # ------------------------------------------------------------------ #
    # Priority Track 2: Variable-Quantity Fractional L2 Sub-Baskets & Lot Continuation
    # ------------------------------------------------------------------ #

    def execute_subbasket_or_structural_policy(
        self,
        policy: FundedPolicy,
        *,
        dry_run: bool = True,
        simulated_leg_fill_mask: Sequence[bool] | None = None,
        available_depth_by_instrument: Mapping[str, float] | None = None,
    ) -> PolicyExecutionReceipt:
        """Execute a verified Single-Policy sub-basket or structural arb in exact Pillar 2 Fragility Order.

        - Orders legs by ascending Execution Fragility Index using real `qty / available_l2_depth` ratios!
        - On partial miss: persists already-filled legs into `self.owned_inventory`, triggers live
          IOC unwind attempts if armed, and explicitly logs incomplete-trade loss in `MonetaryScoreboard`.
        - On full fill: records open locked position (`open_locked_floor_pnl_usd` + `open_locked_bp_usd`)
          rather than prematurely booking unrealized settlement profit as cash!
        """
        ok, reason = self.validate_funded_policy(policy)
        is_sim = dry_run or not self._armed
        if not ok:
            rec = PolicyExecutionReceipt(
                policy_id=policy.policy_id,
                strategy_family=policy.strategy_family,
                accepted=False,
                dry_run=is_sim,
                status="blocked",
                order_ids=(),
                submitted_payloads=(),
                expected_settlement_floor_usd=policy.settlement_floor_usd,
                realized_or_simulated_pnl_usd=0.0,
                upfront_fees_usd=0.0,
                buying_power_used_usd=0.0,
                block_reason=reason,
            )
            self.receipts.append(rec)
            return rec

        # Order legs by Pillar 2 global n!-optimal Execution Fragility Index (real L2 depth-ratio fill prob!)
        depth_map = available_depth_by_instrument or {}
        max_leg_q = max((float(l.quantity) for l in policy.order_legs), default=1.0)
        frag_legs: list[FragilityLeg] = []
        for i, leg in enumerate(policy.order_legs):
            avail_d = depth_map.get(leg.instrument_id)
            if avail_d is not None and avail_d > 0.0:
                # Higher ratio of book depth to our requested qty -> higher fill probability
                p_est = min(0.95, max(0.05, 1.0 - 0.5 * min(1.0, float(leg.quantity) / avail_d)))
            else:
                p_est = min(0.95, max(0.05, 1.0 - 0.5 * (float(leg.quantity) / max(1e-9, max_leg_q))))
            frag_legs.append(
                FragilityLeg(
                    leg_id=str(i),
                    fill_prob=Fraction(int(round(p_est * 100)), 100),
                    unwind_cost=max(Fraction(1, 1000), leg.upfront_fee_usd + Fraction(1, 100)),
                )
            )
        ordered_indices = [int(fl.leg_id) for fl in sort_by_fragility_index(frag_legs)]

        order_ids: list[str] = []
        payloads: list[dict[str, Any]] = []
        filled_legs: list[ConcreteOrderLeg] = []
        total_fees = 0.0
        total_bp = 0.0
        missed = False

        for step_idx, leg_idx in enumerate(ordered_indices):
            leg = policy.order_legs[leg_idx]
            force_miss = (
                is_sim
                and simulated_leg_fill_mask is not None
                and leg_idx < len(simulated_leg_fill_mask)
                and not simulated_leg_fill_mask[leg_idx]
            )
            if leg.venue is VenueKind.PMUS:
                payload, parsed = self._submit_pmus_v2_order(
                    leg,
                    time_in_force="gtc" if leg.post_only else "ioc",
                    dry_run=dry_run,
                )
                payloads.append(payload)
                if force_miss or parsed.lifecycle_state in (OrderLifecycleState.REJECTED, OrderLifecycleState.EXPIRED, OrderLifecycleState.UNKNOWN):
                    missed = True
                    break
                if parsed.order_id:
                    order_ids.append(parsed.order_id)
                filled_legs.append(leg)
                total_fees += float(parsed.upfront_fee_usd if parsed.upfront_fee_usd > 0 else leg.upfront_fee_usd)
                total_bp += float(leg.buying_power_usd)
            elif leg.venue is VenueKind.KALSHI:
                payload, oid, st = self._submit_kalshi_v2_order(
                    leg,
                    time_in_force="gtc" if leg.post_only else "ioc",
                    dry_run=dry_run,
                )
                payloads.append(payload)
                if force_miss or st is OrderLifecycleState.REJECTED:
                    missed = True
                    break
                if oid:
                    order_ids.append(oid)
                filled_legs.append(leg)
                total_fees += float(leg.upfront_fee_usd)
                total_bp += float(leg.buying_power_usd)

        now_ms = int(time.time() * 1000)
        if missed:
            # Persist EVERY already-filled leg into `self.owned_inventory` & decrement BP (NEVER lose track of live fills!)
            for leg in filled_legs:
                q_signed = leg.quantity if leg.side == "buy_yes" else -leg.quantity
                self.owned_inventory.append(
                    InventoryLot(
                        venue=leg.venue,
                        instrument_id=leg.instrument_id,
                        net_qty=q_signed,
                        avg_entry_price=leg.limit_price,
                        is_combo=leg.is_combo,
                        lot_id=f"partial_unhedged:{policy.policy_id}:{leg.instrument_id}",
                        acquired_at_ms=now_ms,
                    )
                )
                self.free_bp_by_venue[leg.venue] = max(0.0, self.free_bp_by_venue.get(leg.venue, 0.0) - float(leg.buying_power_usd))
                # In LIVE_ARMED mode, immediately submit risk-reducing IOC unwind on the unhedged filled leg!
                if not is_sim:
                    unwind_side = "sell_yes" if leg.side == "buy_yes" else "buy_yes"
                    unwind_leg = ConcreteOrderLeg(
                        venue=leg.venue,
                        instrument_id=leg.instrument_id,
                        side=unwind_side,
                        quantity=leg.quantity,
                        limit_price=leg.limit_price,
                        post_only=False,
                        is_combo=leg.is_combo,
                        min_trade_qty=leg.min_trade_qty,
                    )
                    if leg.venue is VenueKind.PMUS:
                        self._submit_pmus_v2_order(unwind_leg, time_in_force="ioc", dry_run=False)
                    elif leg.venue is VenueKind.KALSHI:
                        self._submit_kalshi_v2_order(unwind_leg, time_in_force="ioc", dry_run=False, reduce_only=True)

            unwind_loss = sum(float(l.upfront_fee_usd) * 2.0 for l in filled_legs)
            self.scoreboard.record_incomplete_partial_fill(
                policy_id=policy.policy_id,
                strategy_family=policy.strategy_family,
                realized_loss_usd=unwind_loss,
                upfront_fee_usd=total_fees,
                buying_power_usd=max(total_bp, 1.0),
                hours_exposed=0.01,
                is_paper_simulation=is_sim,
                reason=f"partial_fill_aborted_after_{len(filled_legs)}_of_{len(policy.order_legs)}_legs",
            )
            rec = PolicyExecutionReceipt(
                policy_id=policy.policy_id,
                strategy_family=policy.strategy_family,
                accepted=False,
                dry_run=is_sim,
                status="aborted_partial_fill",
                order_ids=tuple(order_ids),
                submitted_payloads=tuple(payloads),
                expected_settlement_floor_usd=policy.settlement_floor_usd,
                realized_or_simulated_pnl_usd=-(unwind_loss + total_fees),
                upfront_fees_usd=total_fees,
                buying_power_used_usd=total_bp,
                block_reason="partial_fill_contingency_triggered",
            )
            self.receipts.append(rec)
            return rec

        # Full basket filled -> carry lots, decrement BP, and record OPEN LOCKED position (settled later!)
        for leg in filled_legs:
            q_signed = leg.quantity if leg.side == "buy_yes" else -leg.quantity
            self.owned_inventory.append(
                InventoryLot(
                    venue=leg.venue,
                    instrument_id=leg.instrument_id,
                    net_qty=q_signed,
                    avg_entry_price=leg.limit_price,
                    is_combo=leg.is_combo,
                    lot_id=f"{policy.policy_id}:{leg.instrument_id}",
                    acquired_at_ms=now_ms,
                )
            )
            self.free_bp_by_venue[leg.venue] = max(0.0, self.free_bp_by_venue.get(leg.venue, 0.0) - float(leg.buying_power_usd))

        self.scoreboard.record_open_locked_position(
            position_id=f"basket:{policy.policy_id}:{now_ms}",
            policy_id=policy.policy_id,
            strategy_family=policy.strategy_family,
            guaranteed_floor_pnl_usd=policy.settlement_floor_usd,
            upfront_fee_usd=total_fees,
            buying_power_locked_usd=total_bp,
            opened_at_ms=now_ms,
            is_paper_simulation=is_sim,
            note="paper_full_basket_open_locked" if is_sim else "live_full_basket_open_locked",
        )
        rec = PolicyExecutionReceipt(
            policy_id=policy.policy_id,
            strategy_family=policy.strategy_family,
            accepted=True,
            dry_run=is_sim,
            status="completed_full_basket_open_locked",
            order_ids=tuple(order_ids),
            submitted_payloads=tuple(payloads),
            expected_settlement_floor_usd=policy.settlement_floor_usd,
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
        dry_run: bool = True,
        min_trade_qty: Fraction = Fraction(1, 100),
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
        px_frac = Fraction(option.limit_price).limit_denominator(10_000)
        q_abs = abs(lot.net_qty)
        close_side = "sell_yes" if lot.net_qty > 0 else "buy_yes"
        is_passive = option.action is LotActionKind.PASSIVE_EXIT
        fee_u = sched.maker_fee(px_frac, q_abs, is_combo=lot.is_combo) if is_passive else sched.taker_fee_upfront(px_frac, q_abs)
        leg = ConcreteOrderLeg(
            venue=lot.venue,
            instrument_id=lot.instrument_id,
            side=close_side,
            quantity=q_abs,
            limit_price=px_frac,
            post_only=is_passive,
            is_combo=lot.is_combo,
            upfront_fee_usd=fee_u,
            net_fee_usd=fee_u,
            buying_power_usd=Fraction(0),  # Risk-reducing exit releases capital!
            min_trade_qty=min_trade_qty,
        )

        if lot.venue is VenueKind.PMUS:
            payload, parsed = self._submit_pmus_v2_order(
                leg,
                time_in_force="gtc" if is_passive else "ioc",
                dry_run=dry_run,
            )
            oid = parsed.order_id
            accepted = parsed.lifecycle_state not in (OrderLifecycleState.REJECTED, OrderLifecycleState.UNKNOWN)
        else:
            payload, oid, st = self._submit_kalshi_v2_order(
                leg,
                time_in_force="gtc" if is_passive else "ioc",
                dry_run=dry_run,
                reduce_only=not is_passive,
            )
            accepted = st is not OrderLifecycleState.REJECTED

        if accepted and not is_passive:
            # Remove closed lot from `self.owned_inventory` so subsequent cycles NEVER double-exit it!
            self.owned_inventory = [
                l for l in self.owned_inventory
                if not (
                    l is lot
                    or (lot.lot_id and l.lot_id == lot.lot_id)
                    or (not lot.lot_id and l.venue == lot.venue and l.instrument_id == lot.instrument_id and l.net_qty == lot.net_qty)
                )
            ]
            self.free_bp_by_venue[lot.venue] = self.free_bp_by_venue.get(lot.venue, 0.0) + option.net_cash_release_usd
            hrs_held = max(0.0, (int(time.time() * 1000) - lot.acquired_at_ms) / 3_600_000.0) if lot.acquired_at_ms > 0 else 0.0
            self.scoreboard.record_completed_trade(
                policy_id=f"lot_exit:{lot.lot_id or lot.instrument_id}",
                strategy_family="lot_continuation",
                gross_pnl_usd=option.guaranteed_floor_vs_entry_usd + float(fee_u),
                upfront_fee_usd=float(fee_u),
                predicted_edge_usd=option.guaranteed_floor_vs_entry_usd,
                buying_power_usd=float(lot.cost_basis_usd),
                hours_to_cash_recovery=hrs_held,
                is_paper_simulation=is_sim,
                fill_assumption_note="paper_cross_exit" if is_sim else "live_cross_exit",
                exchange_trade_ids=(oid,) if oid else (),
            )

        rec = PolicyExecutionReceipt(
            policy_id=f"lot:{lot.lot_id or lot.instrument_id}:{option.action.value}",
            strategy_family="lot_continuation",
            accepted=accepted,
            dry_run=is_sim,
            status="lot_exit_submitted" if is_passive else "lot_cross_exited",
            order_ids=(oid,) if oid else (),
            submitted_payloads=(payload,),
            expected_settlement_floor_usd=option.guaranteed_floor_vs_entry_usd,
            realized_or_simulated_pnl_usd=option.guaranteed_floor_vs_entry_usd if (accepted and not is_passive) else 0.0,
            upfront_fees_usd=float(fee_u),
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
        dry_run: bool = True,
    ) -> PolicyExecutionReceipt:
        """Rest a lawful 0%-maker `post_only=True` quote using shared per-instrument buying power.

        Strictly requires `CalibrationKind.EMPIRICAL_CALIBRATED` (or positive floor), `post_only=True`,
        and full clearance through `Rule53nComplianceGuard` (never touches any leg of an active RFQ!).
        """
        ok, reason = self.validate_funded_policy(policy)
        is_sim = dry_run or not self._armed
        if not ok:
            rec = PolicyExecutionReceipt(
                policy_id=policy.policy_id,
                strategy_family=policy.strategy_family,
                accepted=False,
                dry_run=is_sim,
                status="blocked",
                order_ids=(),
                submitted_payloads=(),
                expected_settlement_floor_usd=policy.settlement_floor_usd,
                realized_or_simulated_pnl_usd=0.0,
                upfront_fees_usd=0.0,
                buying_power_used_usd=0.0,
                block_reason=reason,
            )
            self.receipts.append(rec)
            return rec

        order_ids: list[str] = []
        payloads: list[dict[str, Any]] = []
        for leg in policy.order_legs:
            if not leg.post_only:
                raise ValueError(f"Passive shared-BP policy {policy.policy_id} requires post_only=True")
            if leg.venue is VenueKind.PMUS:
                payload, parsed = self._submit_pmus_v2_order(leg, time_in_force="gtc", dry_run=dry_run)
                payloads.append(payload)
                if parsed.order_id:
                    order_ids.append(parsed.order_id)
            elif leg.venue is VenueKind.KALSHI:
                payload, oid, _ = self._submit_kalshi_v2_order(leg, time_in_force="gtc", dry_run=dry_run)
                payloads.append(payload)
                if oid:
                    order_ids.append(oid)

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
            buying_power_used_usd=policy.incremental_buying_power_usd,
        )
        self.receipts.append(rec)
        return rec

    # ------------------------------------------------------------------ #
    # End-to-End Cycle Execution Over Stage 2 `ControllerCycleSummary`
    # ------------------------------------------------------------------ #

    def process_controller_cycle(
        self,
        summary: ControllerCycleSummary,
        *,
        rfq_constituents_by_id: Mapping[str, Sequence[str]] = (),
        dry_run: bool = True,
    ) -> list[PolicyExecutionReceipt]:
        """Consume a Stage 2 `ControllerCycleSummary` strictly via Single-Policy Reconstruction."""
        cycle_receipts: list[PolicyExecutionReceipt] = []

        # Track 1: Executable Covered-Liability RFQ plans (pre-existing cover + positive ask floor + bounded bid!)
        for plan in summary.covered_rfq_plans:
            ask_floor = float(plan.policy.diagnostics.get("ask_side_floor_usd", 0.0)) if plan.policy else 0.0
            if plan.policy is not None and plan.policy.executable_ready and ask_floor > 1e-6:
                c_legs = rfq_constituents_by_id.get(plan.rfq_id) or (
                    [m for m, _ in plan.best_preexisting_cover.cover_legs] if plan.best_preexisting_cover else []
                )
                cycle_receipts.append(
                    self.execute_covered_rfq_plan(
                        plan,
                        constituent_leg_ids=c_legs,
                        rfq_seen_at_ms=summary.captured_at_ms,
                        now_ms=summary.captured_at_ms,
                        dry_run=dry_run,
                    )
                )

        # Track 2A: Executable Verified Variable-Quantity Sub-Baskets & Single-Venue Structural Arbs
        for dec in summary.decisions:
            if dec.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB and dec.funded_policy is not None:
                cycle_receipts.append(
                    self.execute_subbasket_or_structural_policy(dec.funded_policy, dry_run=dry_run)
                )

        # Track 2B: Dominating Carried-Lot Continuation Actions (strictly dominating HOLD with certified floor!)
        lot_by_key = {(l.lot_id or f"{l.venue.value}:{l.instrument_id}"): l for l in self.owned_inventory}
        for lot_key, opts in summary.lot_continuations.items():
            lot = lot_by_key.get(lot_key)
            if lot is None or not opts:
                continue
            best = opts[0]
            hold = next((o for o in opts if o.action is LotActionKind.HOLD_TO_SETTLEMENT), None)
            if (
                best.action is LotActionKind.CROSS_EXIT
                and best.calibration_kind is CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED
                and hold is not None
                and best.guaranteed_floor_vs_entry_usd > hold.expected_incremental_pnl_vs_entry_usd + 1e-4
            ):
                cycle_receipts.append(self.execute_lot_continuation_action(lot, best, dry_run=dry_run))

        # Track 3: Lawful Empirically-Calibrated / Public-Demand Shared-BP Passive Maker Quotes (orthogonal events!)
        for dec in summary.decisions:
            if dec.action_kind is DecisionActionKind.PASSIVE_SHARED_BP_QUOTE and dec.funded_policy is not None:
                try:
                    cycle_receipts.append(
                        self.execute_passive_shared_bp_policy(dec.funded_policy, dry_run=dry_run)
                    )
                except Rule53nComplianceViolation:
                    # Strictly honor Rule 5.3(n)(vii): skip any leg currently under an active RFQ barrier!
                    continue

        return cycle_receipts

    # ------------------------------------------------------------------ #
    # Dashboard / Telemetry Export (`data/universal_executor_state.json`)
    # ------------------------------------------------------------------ #

    def export_state_dict(self) -> dict[str, Any]:
        return {
            "updated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "execution_mode": self.execution_mode.value,
            "is_live_armed": self._armed,
            "free_bp_by_venue": {v.value: round(val, 4) for v, val in self.free_bp_by_venue.items()},
            "owned_inventory_count": len(self.owned_inventory),
            "active_rfq_quotes_count": sum(1 for q in self.compliance.quotes.values() if q.is_information_barrier_active),
            "rule_5_3_n_blocked_violations": len(self.compliance.blocked_violations),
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
                    "buying_power_used_usd": r.buying_power_used_usd,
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


def _cli_main() -> None:
    """Thin CLI runner: `python -m semarb.live.universal_executor --mode paper [--replay-tape PATH]`."""
    import argparse
    import sqlite3
    from semarb.latent.controller import UniversalBothSidesController
    from semarb.live.auth import load_credentials
    from semarb.universe.ingestor import UniversalMarketIngestor

    parser = argparse.ArgumentParser(description="SemArb Stage 3 Universal Execution Engine (PAPER_ONLY default)")
    parser.add_argument("--mode", choices=("paper", "live"), default="paper")
    parser.add_argument("--arm-token", default="", help="Required ONLY with --mode live (CONFIRM_LIVE_CAPITAL)")
    parser.add_argument("--replay-tape", type=Path, default=None, help="Optional SQLite shadow tape for deduplicated capacity replay")
    parser.add_argument("--state-out", type=Path, default=Path("data/universal_executor_state.json"))
    parser.add_argument("--pmus-max-events", type=int, default=250)
    parser.add_argument("--kalshi-max-events", type=int, default=150)
    args = parser.parse_args()

    mode = ExecutionMode.LIVE_ARMED if (args.mode == "live" and args.arm_token == LIVE_ARM_TOKEN) else ExecutionMode.PAPER_ONLY
    dry_run = mode is not ExecutionMode.LIVE_ARMED
    creds = load_credentials(execution_mode=mode)
    eng = UniversalExecutionEngine(creds=creds, execution_mode=mode, arm_token=args.arm_token)
    try:
        if args.replay_tape is not None and args.replay_tape.exists():
            conn = sqlite3.connect(str(args.replay_tape))
            for venue_s, mid, bid, bq, ask, aq in conn.execute(
                "SELECT venue, market_id, bid, bid_qty, ask, ask_qty FROM markets ORDER BY rowid ASC"
            ):
                v = VenueKind.PMUS if venue_s == "pmus" else VenueKind.KALSHI
                if bid is not None and bq and bq > 0 and 0.0 < bid < 1.0:
                    eng.scoreboard.record_executable_level_observation(
                        venue=v, instrument_id=mid, side="sell_yes", price=float(bid), available_qty=float(bq)
                    )
                if ask is not None and aq and aq > 0 and 0.0 < ask < 1.0:
                    eng.scoreboard.record_executable_level_observation(
                        venue=v, instrument_id=mid, side="buy_yes", price=float(ask), available_qty=float(aq)
                    )
            conn.close()

        eng.reconcile_live_accounts_read_only()
        ing = UniversalMarketIngestor(creds=creds)
        try:
            snap = ing.capture_snapshot(
                pmus_max_events=args.pmus_max_events,
                kalshi_max_events=args.kalshi_max_events,
                max_pmus_pdfs=20,
                enrich_pmus_l2_max=25,
                rfq_limit=40,
                rfq_enrich_max=20,
            )
        finally:
            ing.close()

        ctrl = UniversalBothSidesController()
        summary = ctrl.run_cycle(
            snap,
            owned_inventory=eng.owned_inventory,
            pmus_budget_usd=eng.free_bp_by_venue.get(VenueKind.PMUS, 0.0),
            kalshi_budget_usd=eng.free_bp_by_venue.get(VenueKind.KALSHI, 0.0),
        )
        eng.process_controller_cycle(summary, dry_run=dry_run)
        out_path = eng.export_state_json(args.state_out)
        print(json.dumps({"state_path": str(out_path), **eng.export_state_dict()}, indent=2))
    finally:
        eng.close()


if __name__ == "__main__":
    _cli_main()
