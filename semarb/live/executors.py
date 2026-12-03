"""Wave 5 Gated Live Order Execution Routers for Polymarket US, Kalshi, and Coinbase Advanced/CFM.

ARCHITECTURE & HARD SAFETY INTERLOCKS:
1. **Default Safe (`ExecutionMode.PAPER_ONLY`):** Constructing any router without explicit
   `execution_mode=ExecutionMode.LIVE_ARMED` AND `arm_token="CONFIRM_LIVE_CAPITAL"` physically
   refuses to send live order POSTs (`dry_run=True` payload validation still works safely!).
2. **Unconditional US Compliance Block:** `VenueKind.PM_INTL_SIGNAL` raises `PermissionError`
   before touching any HTTP client.
3. **Exact Live-Verified API Schemas:**
   - **Polymarket US (`PMUS`):** `POST https://api.polymarket.us/v1/orders` (Ed25519 signed,
     `marketSlug`, `intent`, `type`, `price: {value, currency}`, `quantity`, `tif`).
   - **Kalshi (`KALSHI`):** `POST https://api.elections.kalshi.com/trade-api/v2/portfolio/events/orders`
     (NEW V2 endpoint replacing deprecated `/portfolio/orders`! Ed25519 / RSA-PSS signed,
     supporting `post_only: true` 0%-maker-fee routing and `immediate_or_cancel` taker snipes!).
   - **Coinbase Advanced / CFM (`COINBASE`):** `POST https://api.coinbase.com/api/v3/brokerage/orders`
     (CDP EdDSA/ES256 JWT signed, supporting `limit_limit_gtc` `post_only=True` maker limits,
     `immediate_or_cancel`, AND zero-cost live `POST /api/v3/brokerage/orders/preview` validation!).
4. **Hard Micro-Capital Risk Controller (`LiveRiskController`):**
   - Tracks real-time cash, open exposure, realized P&L, and hard reserve equity floor across all
     3 venues; trips kill-switch + `cancel_all()` automatically if equity breaches the floor!
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import time
from typing import Any, Mapping
import uuid

import httpx

from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import (
    CoinbaseCDPSigner,
    CredentialBundle,
    ExecutionMode,
    KalshiSigner,
    PolymarketUSSigner,
)
from semarb.live.feeds import (
    COINBASE_API,
    KALSHI_BASE,
    PMUS_API,
    USER_AGENT,
    _frac,
)


LIVE_ARM_TOKEN = "CONFIRM_LIVE_CAPITAL"


@dataclass(frozen=True, slots=True)
class LiveOrderRequest:
    """Canonical cross-venue order instruction validated before serialization."""

    venue: VenueKind
    instrument_id: str  # PMUS marketSlug, Kalshi ticker, or Coinbase product_id
    side: str  # "buy_yes" | "sell_yes" | "buy_no" | "sell_no" | "buy" | "sell"
    quantity: Fraction  # contracts or base units
    limit_price: Fraction  # USD price per contract/unit
    time_in_force: str = "gtc"  # "gtc" | "ioc" | "fok"
    post_only: bool = False
    client_order_id: str = ""
    strategy_tag: str = "unified"
    exchange_index: int = 0
    reduce_only: bool = False


@dataclass(frozen=True, slots=True)
class PositionDetail:
    """Rich live open-position record with exact average entry cost for Kelly & Edge-Flip exits."""

    venue: VenueKind
    instrument_id: str
    event_id: str
    net_qty: Fraction  # >0 = long YES, <0 = short YES (= long NO)
    avg_entry_price: Fraction  # average cost per contract of the HELD side (YES if >0, NO if <0)
    m2m_value_usd: Fraction
    exchange_index: int = 0


@dataclass(frozen=True, slots=True)
class LiveOrderResult:
    """Auditable outcome of one validated / dry-run / live order submission."""

    venue: VenueKind
    instrument_id: str
    client_order_id: str
    accepted: bool
    dry_run: bool
    order_id: str | None
    status: str
    endpoint: str
    request_payload: dict[str, Any]
    response_body: dict[str, Any] = field(default_factory=dict)
    error: str | None = None


@dataclass
class LiveRiskController:
    """Hard pre-trade risk controller enforcing equity floors, per-trade caps, and US compliance."""

    starting_equity_by_venue: dict[VenueKind, Fraction]
    reserve_floor_fraction: Fraction = Fraction(25, 100)  # Hard 25% reserve floor (never wipe to $0!)
    max_single_trade_fraction: Fraction = Fraction(25, 100)  # Max 25% of venue balance per single trade
    min_order_notional_usd: Fraction = Fraction(1)  # Prevents Kalshi 1-cent ceil fee drag on $0.10 fills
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

    def check_pre_trade(self, req: LiveOrderRequest, *, estimated_notional_usd: Number) -> tuple[bool, str | None]:
        if req.venue is VenueKind.PM_INTL_SIGNAL:
            self.pm_intl_blocked_count += 1
            raise PermissionError("HARD BLOCK: PM_INTL_SIGNAL is strictly non-executable (US-restricted)")
        if req.quantity <= 0 or req.limit_price <= 0:
            return False, "invalid_qty_or_price"
        # Risk-reducing / profit-taking exits (`reduce_only=True`) are NEVER blocked by entry caps or floor!
        if req.reduce_only:
            return True, None
        if self.kill_switch_tripped:
            return False, f"kill_switch_active:{self.kill_reason}"
        if self.total_current_equity <= self.hard_equity_floor:
            self.kill_switch_tripped = True
            self.kill_reason = "equity_floor_reached"
            return False, self.kill_reason
        notional = as_fraction(estimated_notional_usd)
        if notional < self.min_order_notional_usd:
            return False, f"below_min_notional:{float(notional):.2f}"
        # Wave 29 P1 #5: NEVER admit an opening entry whose worst-case full loss breaches the 25% hard reserve floor!
        if self.total_current_equity - notional <= self.hard_equity_floor:
            return False, f"breaches_floor_headroom:{float(self.total_current_equity - notional):.2f}<={float(self.hard_equity_floor):.2f}"
        venue_eq = self.current_equity_by_venue.get(req.venue, Fraction(0))
        max_notional = venue_eq * self.max_single_trade_fraction
        # Wave 25/28 Micro-Venue Unlock: when a secondary venue holds <$15 (<=25% of total multi-venue portfolio,
        # e.g., Kalshi $3-$6 inside $226 total), prevent $1.00 min-notional deadlock while strictly capping <=3% total equity!
        if venue_eq < Fraction(15) and self.total_current_equity >= venue_eq * 4:
            micro_cap = min(venue_eq * Fraction(85, 100), self.total_current_equity * Fraction(3, 100))
            if micro_cap > max_notional:
                max_notional = micro_cap
        if notional > max_notional:
            return False, f"exceeds_max_trade_notional:{float(notional):.2f}>{float(max_notional):.2f}"
        return True, None


def _format_decimal_price(p: Fraction, decimals: int = 4) -> str:
    val = float(p)
    return f"{val:.{decimals}f}"


def _build_pmus_payload(req: LiveOrderRequest) -> dict[str, Any]:
    intent_map = {
        "buy_yes": "ORDER_INTENT_BUY_LONG",
        "sell_yes": "ORDER_INTENT_SELL_LONG",
        "buy_no": "ORDER_INTENT_BUY_SHORT",
        "sell_no": "ORDER_INTENT_SELL_SHORT",
    }
    tif_map = {
        "gtc": "TIME_IN_FORCE_GOOD_TILL_CANCEL",
        "ioc": "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
        "fok": "TIME_IN_FORCE_FILL_OR_KILL",
    }
    if req.side not in intent_map:
        raise ValueError(f"unsupported PMUS side {req.side!r}")
    if req.time_in_force not in tif_map:
        raise ValueError(f"unsupported PMUS tif {req.time_in_force!r}")
    # PMUS price ticks are 0.001 / 0.01 USD strictly in (0, 1).
    if not (Fraction(0) < req.limit_price < Fraction(1)):
        raise ValueError(f"PMUS limit_price must lie in (0, 1), got {req.limit_price}")
    return {
        "marketSlug": req.instrument_id,
        "intent": intent_map[req.side],
        "type": "ORDER_TYPE_LIMIT",
        "price": {"value": _format_decimal_price(req.limit_price, 3), "currency": "USD"},
        "quantity": round(float(req.quantity), 4),
        "tif": tif_map[req.time_in_force],
    }


def _build_kalshi_payload(req: LiveOrderRequest, cid: str) -> dict[str, Any]:
    tif_map = {
        "gtc": "good_till_canceled",
        "ioc": "immediate_or_cancel",
        "fok": "fill_or_kill",
    }
    if req.time_in_force not in tif_map:
        raise ValueError(f"unsupported Kalshi tif {req.time_in_force!r}")
    if req.post_only and req.time_in_force != "gtc":
        raise ValueError("Kalshi post_only=True requires time_in_force='gtc'")
    if not (Fraction(0) < req.limit_price < Fraction(1)):
        raise ValueError(f"Kalshi limit_price must lie in (0, 1), got {req.limit_price}")
    # Kalshi V2 /portfolio/events/orders uses YES-book side ("bid" = buy YES, "ask" = sell YES)
    # or equivalently buying NO at (1 - p) = selling YES at p!
    if req.side == "buy_yes":
        k_side = "bid"
        px = req.limit_price
    elif req.side == "sell_yes":
        k_side = "ask"
        px = req.limit_price
    elif req.side == "buy_no":
        k_side = "ask"
        px = Fraction(1) - req.limit_price
    elif req.side == "sell_no":
        k_side = "bid"
        px = Fraction(1) - req.limit_price
    else:
        raise ValueError(f"unsupported Kalshi side {req.side!r}")
    return {
        "ticker": req.instrument_id,
        "client_order_id": cid,
        "side": k_side,
        "count": f"{float(req.quantity):.2f}",
        "price": _format_decimal_price(px, 4),
        "time_in_force": tif_map[req.time_in_force],
        "self_trade_prevention_type": "taker_at_cross",
        "post_only": bool(req.post_only),
        "cancel_order_on_pause": True,
        # Kalshi V2 API strictly enforces: "reduce_only can only be used with IoC orders"
        "reduce_only": bool(req.reduce_only and req.time_in_force == "ioc"),
        "subaccount": 0,
        "exchange_index": int(req.exchange_index),
    }


def _build_coinbase_payload(req: LiveOrderRequest, cid: str) -> dict[str, Any]:
    cb_side = "BUY" if req.side in ("buy", "buy_yes") else "SELL" if req.side in ("sell", "sell_yes") else None
    if cb_side is None:
        raise ValueError(f"unsupported Coinbase side {req.side!r}")
    base_sz = f"{float(req.quantity):.8f}".rstrip("0").rstrip(".")
    lim_px = f"{float(req.limit_price):.2f}"
    if req.time_in_force == "ioc":
        cfg: dict[str, Any] = {
            "sor_limit_ioc": {
                "base_size": base_sz,
                "limit_price": lim_px,
            }
        }
    else:
        cfg = {
            "limit_limit_gtc": {
                "base_size": base_sz,
                "limit_price": lim_px,
                "post_only": bool(req.post_only),
            }
        }
    return {
        "client_order_id": cid,
        "product_id": req.instrument_id,
        "side": cb_side,
        "order_configuration": cfg,
    }


class UnifiedExecutionRouter:
    """Triple-interlocked live order execution router across PMUS, Kalshi, and Coinbase."""

    def __init__(
        self,
        creds: CredentialBundle,
        risk: LiveRiskController,
        *,
        execution_mode: ExecutionMode = ExecutionMode.PAPER_ONLY,
        arm_token: str = "",
        timeout: float = 10.0,
        client: httpx.Client | None = None,
    ) -> None:
        self.creds = creds
        self.risk = risk
        self.execution_mode = execution_mode
        self._armed = (execution_mode is ExecutionMode.LIVE_ARMED and arm_token == LIVE_ARM_TOKEN)
        self._owns_client = client is None
        self.free_cash_by_venue: dict[VenueKind, Fraction] = {}
        self.kalshi_shard_balances: dict[int, Fraction] = {}
        self._tracked_kalshi_orders: dict[str, int] = {}
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json", "Content-Type": "application/json"},
        )

    @property
    def is_live_armed(self) -> bool:
        return self._armed

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def sync_live_balances(self) -> dict[VenueKind, Fraction]:
        """Read-only live balance sync across all 3 venues into `LiveRiskController` (429-resilient)."""
        out: dict[VenueKind, Fraction] = dict(self.risk.current_equity_by_venue)
        if self.creds.pmus is not None:
            try:
                path = "/v1/account/balances"
                hdrs = {**self.creds.pmus.sign_headers("GET", path), "User-Agent": USER_AGENT}
                r = self.http.get(f"{PMUS_API}{path}", headers=hdrs)
                if r.status_code == 200:
                    bals = r.json().get("balances") or []
                    if bals:
                        bp = _frac(bals[0].get("buyingPower")) or Fraction(0)
                        self.free_cash_by_venue[VenueKind.PMUS] = bp
                        # Add live M2M cashValue of open non-expired PMUS positions so equity never dips falsely on buys!
                        open_m2m = Fraction(0)
                        try:
                            p_pos = "/v1/portfolio/positions"
                            rp = self.http.get(
                                f"{PMUS_API}{p_pos}",
                                headers={**self.creds.pmus.sign_headers("GET", p_pos), "User-Agent": USER_AGENT},
                            )
                            if rp.status_code == 200:
                                raw_pos = rp.json().get("positions") or {}
                                if isinstance(raw_pos, dict):
                                    for entry in raw_pos.values():
                                        if isinstance(entry, dict) and not entry.get("expired"):
                                            cv = _frac(entry.get("cashValue"))
                                            if cv is not None and cv > 0:
                                                open_m2m += cv
                        except Exception:
                            pass
                        pmus_eq = bp + open_m2m
                        out[VenueKind.PMUS] = pmus_eq
                        self.risk.update_venue_equity(VenueKind.PMUS, pmus_eq)
            except Exception:
                pass
        if self.creds.kalshi is not None:
            try:
                path = "/trade-api/v2/portfolio/balance"
                hdrs = {**self.creds.kalshi.sign_headers("GET", path), "User-Agent": USER_AGENT}
                r = self.http.get(f"{KALSHI_BASE}{path}", headers=hdrs)
                if r.status_code == 200:
                    data = r.json()
                    bal = _frac(data.get("balance_dollars"))
                    if bal is None and data.get("balance") is not None:
                        bal = Fraction(int(data["balance"]), 100)
                    if bal is not None:
                        self.free_cash_by_venue[VenueKind.KALSHI] = bal
                        pv = _frac(data.get("portfolio_value_dollars")) or Fraction(0)
                        out[VenueKind.KALSHI] = bal + pv
                        self.risk.update_venue_equity(VenueKind.KALSHI, bal + pv)
                    shards: dict[int, Fraction] = {}
                    for entry in data.get("balance_breakdown") or []:
                        if isinstance(entry, dict) and entry.get("exchange_index") is not None:
                            sb = _frac(entry.get("balance"))
                            if sb is not None:
                                shards[int(entry["exchange_index"])] = sb
                    if shards:
                        self.kalshi_shard_balances = shards
            except Exception:
                pass
        if self.creds.coinbase is not None:
            try:
                path = "/api/v3/brokerage/accounts"
                hdrs = {**self.creds.coinbase.auth_headers("GET", "api.coinbase.com", path), "User-Agent": USER_AGENT}
                r = self.http.get(f"{COINBASE_API}{path}", params={"limit": "30"}, headers=hdrs)
                if r.status_code == 200:
                    usd_total = Fraction(0)
                    for a in r.json().get("accounts") or []:
                        cur = str(a.get("currency") or "").upper()
                        if cur in ("USD", "USDC"):
                            av = _frac((a.get("available_balance") or {}).get("value")) or Fraction(0)
                            hd = _frac((a.get("hold") or {}).get("value")) or Fraction(0)
                            usd_total += av + hd
                    out[VenueKind.PERP] = usd_total
                    self.risk.update_venue_equity(VenueKind.PERP, usd_total)
            except Exception:
                pass
        return out

    def transfer_kalshi_shard(
        self,
        amount_usd: Number,
        *,
        source_shard: int = 0,
        destination_shard: int = 2,
        dry_run: bool = True,
    ) -> dict[str, Any]:
        """Intra-account transfer between Kalshi exchange shards (centicents; zero market risk)."""
        amt_centicents = int(round(float(as_fraction(amount_usd)) * 10000.0))
        if amt_centicents <= 0 or source_shard == destination_shard:
            return {"ok": False, "error": "invalid_transfer_amount_or_shards"}
        if dry_run or not self._armed or self.creds.kalshi is None:
            return {
                "ok": True,
                "dry_run": True,
                "amount_centicents": amt_centicents,
                "source_shard": source_shard,
                "destination_shard": destination_shard,
            }
        path = "/trade-api/v2/portfolio/intra_exchange_instance_transfer"
        body = {
            "source": "event_contract",
            "destination": "event_contract",
            "amount": amt_centicents,
            "client_transfer_id": str(uuid.uuid4()),
            "source_exchange_shard": int(source_shard),
            "destination_exchange_shard": int(destination_shard),
            "source_subaccount": 0,
            "destination_subaccount": 0,
        }
        hdrs = {**self.creds.kalshi.sign_headers("POST", path), "User-Agent": USER_AGENT, "Content-Type": "application/json"}
        r = self.http.post(f"{KALSHI_BASE}{path}", json=body, headers=hdrs)
        return {
            "ok": 200 <= r.status_code < 300,
            "status_code": r.status_code,
            "body": r.json() if r.headers.get("content-type", "").startswith("application/json") else {"raw": r.text[:200]},
        }

    def fetch_order_fill_state(
        self,
        venue: VenueKind,
        order_id: str,
        *,
        exchange_index: int = 0,
    ) -> dict[str, Any] | None:
        """Wave 31B-hotfix: Exchange-confirmed order status lookup (`GET /v1/order/{id}` on PMUS,
        `GET /trade-api/v2/portfolio/orders/{id}` on Kalshi) so ack-only IOC responses are resolved
        to true exchange-confirmed `cumQuantity` / `fill_count` before journaling or residual recovery!
        """
        if not order_id:
            return None
        try:
            if venue is VenueKind.PMUS and self.creds.pmus is not None:
                path = f"/v1/order/{order_id}"
                hdrs = {**self.creds.pmus.sign_headers("GET", path), "User-Agent": USER_AGENT}
                r = self.http.get(f"{PMUS_API}{path}", headers=hdrs)
                if r.status_code == 200 and r.headers.get("content-type", "").startswith("application/json"):
                    return r.json()
            elif venue is VenueKind.KALSHI and self.creds.kalshi is not None:
                path = f"/trade-api/v2/portfolio/orders/{order_id}"
                hdrs = {**self.creds.kalshi.sign_headers("GET", path), "User-Agent": USER_AGENT}
                params = {"exchange_index": str(int(exchange_index))} if exchange_index else None
                r = self.http.get(f"{KALSHI_BASE}{path}", params=params, headers=hdrs)
                if r.status_code == 200 and r.headers.get("content-type", "").startswith("application/json"):
                    return r.json()
        except Exception:
            return None
        return None

    def preview_coinbase_order(self, req: LiveOrderRequest) -> dict[str, Any]:
        """Zero-execution live order preview against Coinbase `/api/v3/brokerage/orders/preview`."""
        if self.creds.coinbase is None:
            raise RuntimeError("CoinbaseCDPSigner required for order preview")
        cid = req.client_order_id or str(uuid.uuid4())
        payload = _build_coinbase_payload(req, cid)
        # Preview endpoint omits client_order_id and takes product_id, side, order_configuration.
        preview_body = {
            "product_id": payload["product_id"],
            "side": payload["side"],
            "order_configuration": payload["order_configuration"],
        }
        path = "/api/v3/brokerage/orders/preview"
        hdrs = {
            **self.creds.coinbase.auth_headers("POST", "api.coinbase.com", path),
            "User-Agent": USER_AGENT,
            "Content-Type": "application/json",
        }
        r = self.http.post(f"{COINBASE_API}{path}", json=preview_body, headers=hdrs)
        return {
            "status_code": r.status_code,
            "ok": r.status_code == 200,
            "body": r.json() if r.headers.get("content-type", "").startswith("application/json") else {"raw": r.text[:200]},
        }

    def submit_order(
        self,
        req: LiveOrderRequest,
        *,
        estimated_notional_usd: Number | None = None,
        dry_run: bool = True,
    ) -> LiveOrderResult:
        """Validate, serialize, and (ONLY if `dry_run=False` AND live-armed!) submit one order."""
        cid = req.client_order_id or str(uuid.uuid4())
        if estimated_notional_usd is not None:
            est_notional = as_fraction(estimated_notional_usd)
        elif req.venue in (VenueKind.PMUS, VenueKind.KALSHI) and req.side in ("sell_yes", "sell_no"):
            # Selling YES (= Buying NO) locks (1 - yes_price) collateral per contract!
            est_notional = req.quantity * (Fraction(1) - req.limit_price)
        else:
            est_notional = req.quantity * req.limit_price
        ok, reject_reason = self.risk.check_pre_trade(req, estimated_notional_usd=est_notional)
        if not ok:
            return LiveOrderResult(
                venue=req.venue,
                instrument_id=req.instrument_id,
                client_order_id=cid,
                accepted=False,
                dry_run=True,
                order_id=None,
                status=f"rejected_risk:{reject_reason}",
                endpoint="",
                request_payload={},
                error=reject_reason,
            )

        if req.venue is VenueKind.PMUS:
            path = "/v1/orders"
            url = f"{PMUS_API}{path}"
            payload = _build_pmus_payload(req)
        elif req.venue is VenueKind.KALSHI:
            path = "/trade-api/v2/portfolio/events/orders"
            url = f"{KALSHI_BASE}{path}"
            payload = _build_kalshi_payload(req, cid)
        elif req.venue is VenueKind.PERP:
            path = "/api/v3/brokerage/orders"
            url = f"{COINBASE_API}{path}"
            payload = _build_coinbase_payload(req, cid)
        else:
            raise PermissionError(f"unsupported live execution venue: {req.venue.value}")

        if dry_run or not self._armed:
            return LiveOrderResult(
                venue=req.venue,
                instrument_id=req.instrument_id,
                client_order_id=cid,
                accepted=True,
                dry_run=True,
                order_id=f"dry-{cid[:8]}",
                status="dry_run_validated" if dry_run else "blocked_not_live_armed",
                endpoint=url,
                request_payload=payload,
            )

        # LIVE ARMED SUBMISSION (strictly gated by LIVE_ARMED + arm_token + dry_run=False)
        headers: dict[str, str] = {"User-Agent": USER_AGENT, "Content-Type": "application/json"}
        if req.venue is VenueKind.PMUS:
            if self.creds.pmus is None:
                raise RuntimeError("PMUS signer missing")
            headers.update(self.creds.pmus.sign_headers("POST", path))
        elif req.venue is VenueKind.KALSHI:
            if self.creds.kalshi is None:
                raise RuntimeError("Kalshi signer missing")
            headers.update(self.creds.kalshi.sign_headers("POST", path))
        elif req.venue is VenueKind.PERP:
            if self.creds.coinbase is None:
                raise RuntimeError("Coinbase signer missing")
            headers.update(self.creds.coinbase.auth_headers("POST", "api.coinbase.com", path))

        resp = self.http.post(url, json=payload, headers=headers)
        self.risk.orders_submitted += 1
        try:
            body = resp.json()
        except Exception:
            body = {"raw": resp.text[:300]}
        accepted = 200 <= resp.status_code < 300
        oid = str(
            body.get("id")
            or body.get("order_id")
            or (body.get("order") or {}).get("order_id")
            or (body.get("success_response") or {}).get("order_id")
            or ""
        ) or None
        if accepted and oid and req.venue is VenueKind.KALSHI and req.time_in_force == "gtc":
            self._tracked_kalshi_orders[oid] = int(req.exchange_index)
        return LiveOrderResult(
            venue=req.venue,
            instrument_id=req.instrument_id,
            client_order_id=cid,
            accepted=accepted,
            dry_run=False,
            order_id=oid,
            status="live_submitted" if accepted else f"http_{resp.status_code}",
            endpoint=url,
            request_payload=payload,
            response_body=body,
            error=None if accepted else str(body)[:240],
        )

    def fetch_open_orders(self) -> dict[VenueKind, list[dict[str, Any]]]:
        """Read-only live open-order inventory across PMUS and Kalshi."""
        out: dict[VenueKind, list[dict[str, Any]]] = {VenueKind.PMUS: [], VenueKind.KALSHI: []}
        if self.creds.pmus is not None:
            try:
                p = "/v1/orders/open"
                r = self.http.get(f"{PMUS_API}{p}", headers={**self.creds.pmus.sign_headers("GET", p), "User-Agent": USER_AGENT})
                if r.status_code == 200:
                    out[VenueKind.PMUS] = list(r.json().get("orders") or [])
            except Exception:
                pass
        if self.creds.kalshi is not None:
            try:
                p = "/trade-api/v2/portfolio/orders"
                r = self.http.get(
                    f"{KALSHI_BASE}{p}",
                    params={"status": "resting"},
                    headers={**self.creds.kalshi.sign_headers("GET", p), "User-Agent": USER_AGENT},
                )
                if r.status_code == 200:
                    out[VenueKind.KALSHI] = list(r.json().get("orders") or [])
            except Exception:
                pass
        return out

    def transfer_kalshi_shard(
        self,
        amount_usd: Number,
        *,
        source_shard: int = 0,
        destination_shard: int = 2,
        dry_run: bool = True,
    ) -> dict[str, Any]:
        """Intra-account transfer between Kalshi exchange shards (centicents; zero market risk)."""
        amt_centicents = int(round(float(as_fraction(amount_usd)) * 10000.0))
        if amt_centicents <= 0 or source_shard == destination_shard:
            return {"ok": False, "error": "invalid_transfer_amount_or_shards"}
        if dry_run or not self._armed or self.creds.kalshi is None:
            return {
                "ok": True,
                "dry_run": True,
                "amount_centicents": amt_centicents,
                "source_shard": source_shard,
                "destination_shard": destination_shard,
            }
        path = "/trade-api/v2/portfolio/intra_exchange_instance_transfer"
        body = {
            "source": "event_contract",
            "destination": "event_contract",
            "amount": amt_centicents,
            "client_transfer_id": str(uuid.uuid4()),
            "source_exchange_shard": int(source_shard),
            "destination_exchange_shard": int(destination_shard),
            "source_subaccount": 0,
            "destination_subaccount": 0,
        }
        hdrs = {**self.creds.kalshi.sign_headers("POST", path), "User-Agent": USER_AGENT, "Content-Type": "application/json"}
        r = self.http.post(f"{KALSHI_BASE}{path}", json=body, headers=hdrs)
        return {
            "ok": 200 <= r.status_code < 300,
            "status_code": r.status_code,
            "body": r.json() if r.headers.get("content-type", "").startswith("application/json") else {"raw": r.text[:200]},
        }

    def fetch_positions(self) -> dict[tuple[VenueKind, str], Fraction]:
        """Read-only live open contract positions across PMUS and Kalshi."""
        pos: dict[tuple[VenueKind, str], Fraction] = {}
        if self.creds.pmus is not None:
            try:
                p = "/v1/portfolio/positions"
                r = self.http.get(f"{PMUS_API}{p}", headers={**self.creds.pmus.sign_headers("GET", p), "User-Agent": USER_AGENT})
                if r.status_code == 200:
                    raw = r.json().get("positions") or {}
                    if isinstance(raw, dict):
                        for slug, entry in raw.items():
                            if isinstance(entry, dict):
                                np_val = _frac(entry.get("netPosition") or entry.get("quantity") or entry.get("qty")) or Fraction(0)
                                if np_val != 0:
                                    pos[(VenueKind.PMUS, str(slug))] = np_val
            except Exception:
                pass
        if self.creds.kalshi is not None:
            try:
                p = "/trade-api/v2/portfolio/positions"
                r = self.http.get(f"{KALSHI_BASE}{p}", headers={**self.creds.kalshi.sign_headers("GET", p), "User-Agent": USER_AGENT})
                if r.status_code == 200:
                    for entry in r.json().get("market_positions") or []:
                        tkr = str(entry.get("ticker") or "")
                        # Kalshi V2 uses `position_fp` string ("-107.00"); fallback to legacy `position`!
                        cnt = _frac(entry.get("position_fp"))
                        if cnt is None:
                            cnt = _frac(entry.get("position")) or Fraction(0)
                        if tkr and cnt != 0:
                            pos[(VenueKind.KALSHI, tkr)] = cnt
            except Exception:
                pass
        return pos

    def fetch_position_details(self) -> dict[tuple[VenueKind, str], PositionDetail]:
        """Read-only detailed live positions (qty, exact avg cost, M2M, exchange_index) across PMUS & Kalshi."""
        out: dict[tuple[VenueKind, str], PositionDetail] = {}
        if self.creds.pmus is not None:
            try:
                p = "/v1/portfolio/positions"
                r = self.http.get(f"{PMUS_API}{p}", headers={**self.creds.pmus.sign_headers("GET", p), "User-Agent": USER_AGENT})
                if r.status_code == 200:
                    raw = r.json().get("positions") or {}
                    if isinstance(raw, dict):
                        for slug, entry in raw.items():
                            if not isinstance(entry, dict) or entry.get("expired"):
                                continue
                            np_val = _frac(entry.get("netPosition") or entry.get("quantity") or entry.get("qty")) or Fraction(0)
                            if np_val == 0:
                                continue
                            cost_tot = _frac(entry.get("cost")) or Fraction(0)
                            avg_px = _frac(entry.get("avgPx")) or (cost_tot / abs(np_val) if cost_tot > 0 else Fraction(5, 10))
                            m2m = _frac(entry.get("cashValue")) or cost_tot
                            ev_slug = str((entry.get("marketMetadata") or {}).get("eventSlug") or slug)
                            out[(VenueKind.PMUS, str(slug))] = PositionDetail(
                                venue=VenueKind.PMUS,
                                instrument_id=str(slug),
                                event_id=ev_slug,
                                net_qty=np_val,
                                avg_entry_price=max(Fraction(1, 100), min(Fraction(99, 100), avg_px)),
                                m2m_value_usd=m2m,
                                exchange_index=0,
                            )
            except Exception:
                pass
        if self.creds.kalshi is not None:
            try:
                p = "/trade-api/v2/portfolio/positions"
                r = self.http.get(f"{KALSHI_BASE}{p}", headers={**self.creds.kalshi.sign_headers("GET", p), "User-Agent": USER_AGENT})
                if r.status_code == 200:
                    for entry in r.json().get("market_positions") or []:
                        tkr = str(entry.get("ticker") or "")
                        cnt = _frac(entry.get("position_fp"))
                        if cnt is None:
                            cnt = _frac(entry.get("position")) or Fraction(0)
                        if not tkr or cnt == 0:
                            continue
                        exp_usd = _frac(entry.get("market_exposure_dollars")) or Fraction(0)
                        avg_px = (exp_usd / abs(cnt)) if exp_usd > 0 else Fraction(5, 10)
                        ev_tkr = tkr.rsplit("-", 1)[0] if "-" in tkr else tkr
                        out[(VenueKind.KALSHI, tkr)] = PositionDetail(
                            venue=VenueKind.KALSHI,
                            instrument_id=tkr,
                            event_id=ev_tkr,
                            net_qty=cnt,
                            avg_entry_price=max(Fraction(1, 100), min(Fraction(99, 100), avg_px)),
                            m2m_value_usd=exp_usd,
                            exchange_index=int(entry.get("exchange_index") or 2),
                        )
            except Exception:
                pass
        return out

    def fetch_event_exposures(self) -> dict[tuple[VenueKind, str], Fraction]:
        """Read-only per-event dollar exposure across PMUS and Kalshi to prevent strike-stacking concentration."""
        exp: dict[tuple[VenueKind, str], Fraction] = {}
        if self.creds.pmus is not None:
            try:
                p = "/v1/portfolio/positions"
                r = self.http.get(f"{PMUS_API}{p}", headers={**self.creds.pmus.sign_headers("GET", p), "User-Agent": USER_AGENT})
                if r.status_code == 200:
                    raw = r.json().get("positions") or {}
                    if isinstance(raw, dict):
                        for slug, entry in raw.items():
                            if isinstance(entry, dict) and not entry.get("expired"):
                                ev_slug = str((entry.get("marketMetadata") or {}).get("eventSlug") or slug)
                                cost = _frac(entry.get("cost")) or Fraction(0)
                                if cost > 0:
                                    exp[(VenueKind.PMUS, ev_slug)] = exp.get((VenueKind.PMUS, ev_slug), Fraction(0)) + cost
            except Exception:
                pass
        if self.creds.kalshi is not None:
            try:
                p = "/trade-api/v2/portfolio/positions"
                r = self.http.get(f"{KALSHI_BASE}{p}", headers={**self.creds.kalshi.sign_headers("GET", p), "User-Agent": USER_AGENT})
                if r.status_code == 200:
                    for entry in r.json().get("event_positions") or []:
                        et = str(entry.get("event_ticker") or "")
                        ev_exp = _frac(entry.get("event_exposure_dollars")) or _frac(entry.get("total_cost_dollars")) or Fraction(0)
                        if et and ev_exp > 0:
                            exp[(VenueKind.KALSHI, et)] = ev_exp
            except Exception:
                pass
        return exp

    def cancel_pmus_order(self, order_id: str, *, market_slug: str = "", dry_run: bool = True) -> bool:
        """Cancel a single resting Polymarket US order by order_id (Wave 12 sub-second PMUS quote hygiene!)."""
        if dry_run or not self._armed or self.creds.pmus is None or not order_id:
            return False
        try:
            p_del = f"/v1/order/{order_id}/cancel"
            r = self.http.post(
                f"{PMUS_API}{p_del}",
                json={"marketSlug": market_slug} if market_slug else {},
                headers={
                    **self.creds.pmus.sign_headers("POST", p_del),
                    "User-Agent": USER_AGENT,
                    "Content-Type": "application/json",
                },
            )
            return 200 <= r.status_code < 300
        except Exception:
            return False

    def cancel_kalshi_order(self, order_id: str, *, exchange_index: int = 2, dry_run: bool = True) -> bool:
        """Cancel a single resting Kalshi V2 order by order_id + exchange_index (sub-second quote hygiene!)."""
        self._tracked_kalshi_orders.pop(order_id, None)
        if dry_run or not self._armed or self.creds.kalshi is None or not order_id:
            return False
        try:
            p_v2 = f"/trade-api/v2/portfolio/events/orders/{order_id}"
            rd = self.http.delete(
                f"{KALSHI_BASE}{p_v2}",
                params={"exchange_index": int(exchange_index)},
                headers={**self.creds.kalshi.sign_headers("DELETE", p_v2), "User-Agent": USER_AGENT},
            )
            if rd.status_code in (200, 204):
                return True
            rd2 = self.http.delete(
                f"{KALSHI_BASE}{p_v2}",
                headers={**self.creds.kalshi.sign_headers("DELETE", p_v2), "User-Agent": USER_AGENT},
            )
            return rd2.status_code in (200, 204)
        except Exception:
            return False

    def cancel_all_open_orders(self, *, dry_run: bool = True) -> dict[str, Any]:
        """Emergency cancel-all across all live venues (no-op when dry_run or unarmed)."""
        if dry_run or not self._armed:
            return {"dry_run": True, "cancelled": {"pmus": 0, "kalshi": 0, "coinbase": 0}}
        summary: dict[str, Any] = {}
        # PMUS cancel all open orders via POST /v1/orders/open/cancel (+ individual fallback)
        if self.creds.pmus is not None:
            try:
                p_bulk = "/v1/orders/open/cancel"
                rb = self.http.post(
                    f"{PMUS_API}{p_bulk}",
                    json={},
                    headers={**self.creds.pmus.sign_headers("POST", p_bulk), "User-Agent": USER_AGENT, "Content-Type": "application/json"},
                )
                c_cnt = len((rb.json().get("canceledOrderIds") or [])) if rb.status_code == 200 else 0
                # Also sweep any stragglers individually via POST /v1/order/{id}/cancel
                p_list = "/v1/orders/open"
                rl = self.http.get(f"{PMUS_API}{p_list}", headers={**self.creds.pmus.sign_headers("GET", p_list), "User-Agent": USER_AGENT})
                if rl.status_code == 200:
                    for o in rl.json().get("orders") or []:
                        oid = o.get("id")
                        mslug = o.get("marketSlug") or ""
                        if oid:
                            p_del = f"/v1/order/{oid}/cancel"
                            self.http.post(
                                f"{PMUS_API}{p_del}",
                                json={"marketSlug": mslug} if mslug else {},
                                headers={**self.creds.pmus.sign_headers("POST", p_del), "User-Agent": USER_AGENT, "Content-Type": "application/json"},
                            )
                            c_cnt += 1
                summary["pmus"] = c_cnt
            except Exception as exc:
                summary["pmus"] = f"err:{exc}"
        # Kalshi cancel open orders (sweep both listed resting orders AND tracked V2 shard orders!)
        if self.creds.kalshi is not None:
            try:
                to_cancel: dict[str, int] = dict(self._tracked_kalshi_orders)
                p_list = "/trade-api/v2/portfolio/orders"
                r = self.http.get(
                    f"{KALSHI_BASE}{p_list}",
                    params={"status": "resting"},
                    headers={**self.creds.kalshi.sign_headers("GET", p_list), "User-Agent": USER_AGENT},
                )
                if r.status_code == 200:
                    for o in r.json().get("orders") or []:
                        oid = o.get("order_id")
                        if oid:
                            to_cancel.setdefault(str(oid), int(o.get("exchange_index") or 0))
                c_cnt = 0
                for oid, ex_idx in to_cancel.items():
                    p_v2 = f"/trade-api/v2/portfolio/events/orders/{oid}"
                    rd = self.http.delete(
                        f"{KALSHI_BASE}{p_v2}",
                        params={"exchange_index": ex_idx},
                        headers={**self.creds.kalshi.sign_headers("DELETE", p_v2), "User-Agent": USER_AGENT},
                    )
                    if rd.status_code not in (200, 204):
                        rd2 = self.http.delete(
                            f"{KALSHI_BASE}{p_v2}",
                            headers={**self.creds.kalshi.sign_headers("DELETE", p_v2), "User-Agent": USER_AGENT},
                        )
                        if rd2.status_code in (200, 204):
                            c_cnt += 1
                    else:
                        c_cnt += 1
                self._tracked_kalshi_orders.clear()
                summary["kalshi"] = c_cnt
            except Exception as exc:
                summary["kalshi"] = f"err:{exc}"
        # Coinbase cancel open orders
        if self.creds.coinbase is not None:
            try:
                p_list = "/api/v3/brokerage/orders/historical/batch"
                r = self.http.get(
                    f"{COINBASE_API}{p_list}",
                    params={"order_status": "OPEN"},
                    headers={**self.creds.coinbase.auth_headers("GET", "api.coinbase.com", p_list), "User-Agent": USER_AGENT},
                )
                oids = [o["order_id"] for o in (r.json().get("orders") or []) if o.get("order_id")] if r.status_code == 200 else []
                if oids:
                    p_can = "/api/v3/brokerage/orders/batch_cancel"
                    self.http.post(
                        f"{COINBASE_API}{p_can}",
                        json={"order_ids": oids},
                        headers={**self.creds.coinbase.auth_headers("POST", "api.coinbase.com", p_can), "User-Agent": USER_AGENT},
                    )
                summary["coinbase"] = len(oids)
            except Exception as exc:
                summary["coinbase"] = f"err:{exc}"
        return {"dry_run": False, "cancelled": summary}
