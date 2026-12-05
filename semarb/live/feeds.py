"""Unified Multi-Venue Read-Only Live REST + WebSocket Feeds (Wave 4A).

Connects strictly in READ-ONLY mode (zero order submission POSTs!) to:
1. **Polymarket US (`PMUS`, US-executable)** — Ed25519 authenticated REST & WS
   (`api.polymarket.us`, `wss://api.polymarket.us/v1/ws/markets`) + public gateway
   (`gateway.polymarket.us/v1`), exact `assetPriceTerms`, `marketSides`, and `feeCoefficient`.
2. **Kalshi (`KALSHI`, US-executable)** — RSA-PSS authenticated REST & WS
   (`api.elections.kalshi.com/trade-api/v2`, `wss://api.elections.kalshi.com/trade-api/ws/v2`):
   batch 100-ticker orderbooks, exact taker fees, 3.50% APY carry, Perps discovery, and
   live **CF Benchmarks 5Hz real-time settlement index** (`cfbenchmarks_value_5hz` + REST).
3. **Coinbase Advanced / CFM (`COINBASE`)** — CDP Ed25519 JWT authenticated REST & WS
   (`api.coinbase.com/api/v3/brokerage`, `wss://advanced-trade-ws.coinbase.com`):
   crypto spot + US-regulated CFM nano futures/perps L2 books.
4. **Polymarket International (`PM_INTL_SIGNAL`, HARD-LOCKED `executable=False`)** —
   public batch CLOB (`clob.polymarket.com/books`) + live `/market-clarifications`
   governance feed.
"""

from __future__ import annotations

import asyncio
from dataclasses import dataclass, field
from datetime import datetime, timezone
from decimal import Decimal
from fractions import Fraction
import json
import math
from pathlib import Path
import threading
import time
from typing import TYPE_CHECKING, Any, AsyncIterator, Mapping, Sequence

import httpx
import websockets

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.core.epistemic import Number, as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import CoinbaseCDPSigner, KalshiSigner, PolymarketUSSigner

if TYPE_CHECKING:
    from semarb.live.execution_state import ExecutionLedger


USER_AGENT = "semarb-research/0.4 (+https://github.com/semarb)"
KALSHI_BASE = "https://api.elections.kalshi.com"
KALSHI_WS = "wss://api.elections.kalshi.com/trade-api/ws/v2"
PMUS_GATEWAY = "https://gateway.polymarket.us/v1"
PMUS_API = "https://api.polymarket.us"
PMUS_WS_MARKETS = "wss://api.polymarket.us/v1/ws/markets"
PMUS_WS_PRIVATE = "wss://api.polymarket.us/v1/ws/private"
PM_INTL_CLOB = "https://clob.polymarket.com"
PM_INTL_GAMMA = "https://gamma-api.polymarket.com"
COINBASE_API = "https://api.coinbase.com"
COINBASE_EXCHANGE = "https://api.exchange.coinbase.com"
COINBASE_WS = "wss://advanced-trade-ws.coinbase.com"

KALSHI_CARRY_APY = Fraction(35, 1000)  # 3.50% APY paid on cash & open positions (>= $250 avg)
PMUS_CARRY_APY = Fraction(0)


def _now_ms() -> int:
    return int(time.time() * 1000)


def _parse_iso_ms(raw: Any) -> int | None:
    if raw is None:
        return None
    if isinstance(raw, (int, float)):
        val = int(raw)
        return val if val > 10**11 else val * 1000
    s = str(raw).strip()
    if not s:
        return None
    if s.isdigit():
        val = int(s)
        return val if val > 10**11 else val * 1000
    try:
        dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
        if dt.tzinfo is None:
            dt = dt.replace(tzinfo=timezone.utc)
        return int(dt.timestamp() * 1000)
    except ValueError:
        return None


def _frac(raw: Any) -> Fraction | None:
    if raw is None or raw == "":
        return None
    if isinstance(raw, dict) and "value" in raw:
        raw = raw["value"]
    try:
        return Fraction(Decimal(str(raw).strip()))
    except Exception:
        return None


# --------------------------------------------------------------------------- #
# Canonical Exact-Fraction Live Market Data Models
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class AssetPriceTerms:
    """Exact numeric strike/range contract specification (zero prose ambiguity)."""

    kind: str  # "range" | "above" | "below" | "between" | "up_or_down"
    lower: Fraction | None = None
    upper: Fraction | None = None
    lower_inclusive: bool = True
    upper_inclusive: bool = True
    asset: str = ""
    index_symbol: str = ""
    price_decimals: int = 2
    expiry_iso: str = ""

    def pays_yes(self, price: Fraction) -> bool:
        if self.kind in ("above", "up_or_down"):
            assert self.lower is not None
            return price >= self.lower if self.lower_inclusive else price > self.lower
        if self.kind == "below":
            assert self.upper is not None
            return price <= self.upper if self.upper_inclusive else price < self.upper
        if self.kind in ("range", "between"):
            ok_lo = True if self.lower is None else (price >= self.lower if self.lower_inclusive else price > self.lower)
            ok_hi = True if self.upper is None else (price <= self.upper if self.upper_inclusive else price < self.upper)
            return ok_lo and ok_hi
        raise ValueError(f"unknown price term kind {self.kind!r}")


@dataclass(frozen=True, slots=True)
class LiveBookSnapshot:
    """Canonical L2 order-book snapshot carrying exact rational raw + fee-adjusted ladders."""

    venue: VenueKind
    market_id: str
    event_id: str
    title: str
    raw_ladder: OrderBookLadder
    fee_adjusted_ladder: OrderBookLadder
    venue_ts_ms: int | None
    recv_ts_ms: int
    mono_ns: int
    executable: bool
    last_trade_price: Fraction | None = None
    carry_apy: Fraction = Fraction(0)
    fee_coeff: Fraction = Fraction(0)
    price_terms: AssetPriceTerms | None = None
    exchange_index: int = 0
    metadata: Mapping[str, Any] = field(default_factory=dict)

    @property
    def best_bid(self) -> Fraction | None:
        return self.raw_ladder.bids[0].price if self.raw_ladder.bids else None

    @property
    def best_ask(self) -> Fraction | None:
        return self.raw_ladder.asks[0].price if self.raw_ladder.asks else None

    @property
    def mid_price(self) -> Fraction | None:
        if self.best_bid is not None and self.best_ask is not None:
            return (self.best_bid + self.best_ask) / 2
        return self.best_bid or self.best_ask or self.last_trade_price


@dataclass(frozen=True, slots=True)
class LiveIndexTick:
    """Real-time reference index tick (e.g., Kalshi CF Benchmarks 5Hz BRTI or Coinbase spot)."""

    source: str
    index_id: str
    value: Fraction
    trailing_60s_avg: Fraction | None
    venue_ts_ms: int | None
    recv_ts_ms: int
    mono_ns: int


@dataclass(frozen=True, slots=True)
class LiveTradePrint:
    """Observed live trade execution for FIFO queue-ahead passive fill simulation."""

    venue: VenueKind
    market_id: str
    price: Fraction
    size: Fraction
    taker_side: str  # "buy" | "sell" | "yes" | "no" | "unknown"
    venue_ts_ms: int | None
    recv_ts_ms: int
    mono_ns: int


@dataclass(frozen=True, slots=True)
class LiveClarification:
    """Live venue governance clarification / rulebook amendment notice."""

    venue: VenueKind
    market_id: str
    event_id: str
    clarification_id: str
    content: str
    timestamp_ms: int | None


# --------------------------------------------------------------------------- #
# Exact Venue Fee-Adjustment Functions (Zero Floating-Point Rounding)
# --------------------------------------------------------------------------- #


def pmus_fee_adjusted_ladder(
    raw_ladder: OrderBookLadder,
    fee_coeff: Number = Fraction(695, 10_000),
) -> OrderBookLadder:
    """Adjust PMUS YES order book by exact upfront taker fee `0.0695 * p * (1 - p)` per contract."""
    theta = as_fraction(fee_coeff)
    if theta == 0:
        return raw_ladder
    asks = tuple(
        PriceLevel(
            min(Fraction(1), lvl.price + theta * lvl.price * (Fraction(1) - lvl.price)),
            lvl.quantity,
        )
        for lvl in raw_ladder.asks
    )
    bids = tuple(
        PriceLevel(
            max(Fraction(0), lvl.price - theta * lvl.price * (Fraction(1) - lvl.price)),
            lvl.quantity,
        )
        for lvl in raw_ladder.bids
    )
    return OrderBookLadder(asks=asks, bids=bids)


def kalshi_taker_fee_per_contract(
    price: Number,
    fee_multiplier: Number = Fraction(7, 100),
) -> Fraction:
    """Exact conservative per-contract Kalshi taker fee `m * p * (1 - p)` rounded up to $0.0001."""
    p = as_fraction(price)
    m = as_fraction(fee_multiplier)
    if m <= 0 or p <= 0 or p >= 1:
        return Fraction(0)
    exact = m * p * (Fraction(1) - p)
    # Round up conservatively to 0.01 cents ($0.0001) so per-contract fee never understates actual ceil($0.01) rounding on 100-lot orders.
    scaled = exact * 10_000
    ceil_units = (scaled.numerator + scaled.denominator - 1) // scaled.denominator
    return Fraction(ceil_units, 10_000)


def kalshi_fee_adjusted_ladder(
    raw_ladder: OrderBookLadder,
    fee_multiplier: Number = Fraction(7, 100),
) -> OrderBookLadder:
    """Adjust Kalshi YES order book by exact per-contract taker fee."""
    m = as_fraction(fee_multiplier)
    if m <= 0:
        return raw_ladder
    asks = tuple(
        PriceLevel(min(Fraction(1), lvl.price + kalshi_taker_fee_per_contract(lvl.price, m)), lvl.quantity)
        for lvl in raw_ladder.asks
    )
    bids = tuple(
        PriceLevel(max(Fraction(0), lvl.price - kalshi_taker_fee_per_contract(lvl.price, m)), lvl.quantity)
        for lvl in raw_ladder.bids
    )
    return OrderBookLadder(asks=asks, bids=bids)


def _normalize_ladder(
    asks: Sequence[tuple[Fraction, Fraction]],
    bids: Sequence[tuple[Fraction, Fraction]],
) -> OrderBookLadder:
    """Build a valid non-crossed `OrderBookLadder` (asks ascending, bids descending, qty > 0)."""
    a_agg: dict[Fraction, Fraction] = {}
    for p, q in asks:
        if q > 0 and Fraction(0) <= p <= Fraction(1):
            a_agg[p] = a_agg.get(p, Fraction(0)) + q
    b_agg: dict[Fraction, Fraction] = {}
    for p, q in bids:
        if q > 0 and Fraction(0) <= p <= Fraction(1):
            b_agg[p] = b_agg.get(p, Fraction(0)) + q
    a_sorted = sorted(a_agg.items(), key=lambda kv: kv[0])
    b_sorted = sorted(b_agg.items(), key=lambda kv: -kv[0])
    # Guard against transient crossed snapshots by discarding crossed bid levels conservatively.
    if a_sorted and b_sorted and b_sorted[0][0] > a_sorted[0][0]:
        best_a = a_sorted[0][0]
        b_sorted = [(p, q) for p, q in b_sorted if p <= best_a]
    return OrderBookLadder(
        asks=tuple(PriceLevel(p, q) for p, q in a_sorted),
        bids=tuple(PriceLevel(p, q) for p, q in b_sorted),
    )


def _infer_pmus_price_terms(market: Mapping[str, Any], event_expiry: str = "") -> AssetPriceTerms | None:
    """Extract exact numeric `AssetPriceTerms` from a Polymarket US market record."""
    apt = market.get("assetPriceTerms") or {}
    slug = str(market.get("slug") or "").lower()
    asset = ""
    for sym in ("btc", "eth", "sol", "xrp", "doge"):
        if slug.startswith(f"{sym}-") or f"-{sym}-" in slug:
            asset = sym.upper()
            break
    exp = str(market.get("endDate") or event_expiry or "")
    if isinstance(apt, dict) and apt:
        lo = _frac(apt.get("rangeLower"))
        hi = _frac(apt.get("rangeUpper"))
        strike = _frac(apt.get("strike"))
        ptb = _frac(apt.get("priceToBeat"))
        idx_sym = str(apt.get("indexSymbol") or "")
        decimals = int(apt.get("priceDecimals") or 2)
        if not asset and isinstance(apt.get("asset"), dict):
            asset = str(apt["asset"].get("symbol") or "").upper()
        exp = str(apt.get("windowEnd") or exp)
        if lo is not None or hi is not None:
            return AssetPriceTerms(
                kind="range",
                lower=lo,
                upper=hi,
                lower_inclusive=True,
                upper_inclusive=True,
                asset=asset,
                index_symbol=idx_sym,
                price_decimals=decimals,
                expiry_iso=exp,
            )
        if strike is not None:
            kind = "below" if "-below-" in slug else "above"
            return AssetPriceTerms(
                kind=kind,
                lower=strike if kind == "above" else None,
                upper=strike if kind == "below" else None,
                lower_inclusive=True,
                upper_inclusive=True,
                asset=asset,
                index_symbol=idx_sym,
                price_decimals=decimals,
                expiry_iso=exp,
            )
        if ptb is not None:
            return AssetPriceTerms(
                kind="up_or_down",
                lower=ptb,
                lower_inclusive=True,
                asset=asset,
                index_symbol=idx_sym,
                price_decimals=decimals,
                expiry_iso=exp,
            )
    return None


def _pmus_is_long_yes(market: Mapping[str, Any]) -> bool:
    """Verify whether the traded PMUS instrument's long side corresponds to YES (never blind outcomes[0])."""
    sides = market.get("marketSides")
    if isinstance(sides, list):
        for side in sides:
            if isinstance(side, dict) and side.get("long") is True:
                desc = str(side.get("description") or side.get("label") or "").strip().lower()
                if desc in ("no", "short", "false"):
                    return False
                return True
    return True


def _infer_kalshi_price_terms(market: Mapping[str, Any]) -> AssetPriceTerms | None:
    """Extract exact numeric `AssetPriceTerms` from a Kalshi market record."""
    st = str(market.get("strike_type") or "").strip().lower()
    lo = _frac(market.get("floor_strike"))
    hi = _frac(market.get("cap_strike"))
    ticker = str(market.get("ticker") or "").upper()
    asset = ""
    for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE"):
        if f"KX{sym}" in ticker:
            asset = sym
            break
    exp = str(market.get("close_time") or market.get("expiration_time") or "")
    if st in ("greater", "greater_or_equal") and lo is not None:
        return AssetPriceTerms(
            kind="above",
            lower=lo,
            lower_inclusive=(st == "greater_or_equal"),
            asset=asset,
            expiry_iso=exp,
        )
    if st in ("less", "less_or_equal") and hi is not None:
        return AssetPriceTerms(
            kind="below",
            upper=hi,
            upper_inclusive=(st == "less_or_equal"),
            asset=asset,
            expiry_iso=exp,
        )
    if st == "between" and (lo is not None or hi is not None):
        return AssetPriceTerms(
            kind="between",
            lower=lo,
            upper=hi,
            lower_inclusive=True,
            upper_inclusive=True,
            asset=asset,
            expiry_iso=exp,
        )
    return None


# --------------------------------------------------------------------------- #
# 1. Polymarket US Read-Only Feed (Public Gateway + Authenticated Ed25519 API/WS)
# --------------------------------------------------------------------------- #


class PolymarketUSFeed:
    """Read-only Polymarket US REST + Ed25519 authenticated WebSocket connector."""

    def __init__(
        self,
        signer: PolymarketUSSigner | None = None,
        *,
        timeout: float = 12.0,
        client: httpx.Client | None = None,
    ) -> None:
        self.signer = signer
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def _auth_get(self, path: str, params: Mapping[str, Any] | None = None) -> dict[str, Any]:
        if self.signer is None:
            raise RuntimeError("PolymarketUSFeed authenticated GET requires PolymarketUSSigner")
        headers = self.signer.sign_headers("GET", path)
        headers["User-Agent"] = USER_AGENT
        resp = self.http.get(f"{PMUS_API}{path}", params=params, headers=headers)
        resp.raise_for_status()
        return resp.json()

    def verify_auth(self) -> dict[str, Any]:
        """Verify Ed25519 authentication via read-only GET on account/balances or positions."""
        last_err: Exception | None = None
        for path in ("/v1/account/balances", "/v1/portfolio/positions"):
            try:
                data = self._auth_get(path)
                return {"ok": True, "endpoint": path, "keys": sorted(data.keys()) if isinstance(data, dict) else []}
            except httpx.HTTPStatusError as exc:
                last_err = exc
                if exc.response.status_code in (401, 403):
                    return {"ok": False, "endpoint": path, "status": exc.response.status_code}
        return {"ok": False, "error": str(last_err)}

    def search_events(self, query: str, *, limit: int = 20) -> list[dict[str, Any]]:
        """Search live open PMUS events via public gateway."""
        resp = self.http.get(f"{PMUS_GATEWAY}/search", params={"query": query, "limit": str(limit)})
        resp.raise_for_status()
        return list(resp.json().get("events") or [])

    def fetch_event(self, slug: str) -> dict[str, Any]:
        """Fetch an open PMUS event with nested markets (public gateway)."""
        resp = self.http.get(f"{PMUS_GATEWAY}/events/slug/{slug}")
        resp.raise_for_status()
        data = resp.json()
        if isinstance(data, dict) and "event" in data and isinstance(data["event"], dict):
            return data["event"]
        return data

    def fetch_market_book(
        self,
        slug: str,
        *,
        event_id: str = "",
        title: str = "",
        fee_coeff: Number = Fraction(0),
        price_terms: AssetPriceTerms | None = None,
        long_is_yes: bool = True,
        metadata: Mapping[str, Any] | None = None,
    ) -> LiveBookSnapshot:
        """Fetch live L2 order book for one PMUS market slug."""
        resp = self.http.get(f"{PMUS_GATEWAY}/markets/{slug}/book")
        resp.raise_for_status()
        mono = time.monotonic_ns()
        recv_ms = _now_ms()
        payload = resp.json()
        md = payload.get("marketData") or payload
        bids_raw: list[tuple[Fraction, Fraction]] = []
        asks_raw: list[tuple[Fraction, Fraction]] = []
        for lvl in md.get("bids") or []:
            p = _frac(lvl.get("px"))
            q = _frac(lvl.get("qty"))
            if p is not None and q is not None and q > 0:
                if long_is_yes:
                    bids_raw.append((p, q))
                else:
                    asks_raw.append((Fraction(1) - p, q))
        for lvl in md.get("offers") or md.get("asks") or []:
            p = _frac(lvl.get("px"))
            q = _frac(lvl.get("qty"))
            if p is not None and q is not None and q > 0:
                if long_is_yes:
                    asks_raw.append((p, q))
                else:
                    bids_raw.append((Fraction(1) - p, q))
        raw_ladder = _normalize_ladder(asks_raw, bids_raw)
        fc = as_fraction(fee_coeff)
        fee_ladder = pmus_fee_adjusted_ladder(raw_ladder, fc)
        stats = md.get("stats") or {}
        last_px = _frac(stats.get("lastTradePx"))
        if last_px is not None and not long_is_yes:
            last_px = Fraction(1) - last_px
        v_ts = _parse_iso_ms(md.get("transactTime")) or _parse_iso_ms(stats.get("lastTradeSetTime"))
        return LiveBookSnapshot(
            venue=VenueKind.PMUS,
            market_id=slug,
            event_id=event_id,
            title=title or slug,
            raw_ladder=raw_ladder,
            fee_adjusted_ladder=fee_ladder,
            venue_ts_ms=v_ts,
            recv_ts_ms=recv_ms,
            mono_ns=mono,
            executable=True,
            last_trade_price=last_px,
            carry_apy=PMUS_CARRY_APY,
            fee_coeff=fc,
            price_terms=price_terms,
            metadata=dict(metadata or {}),
        )

    def fetch_event_books(self, event_slug: str, *, max_markets: int = 40) -> list[LiveBookSnapshot]:
        """Fetch live books + exact `AssetPriceTerms` for all open markets in a PMUS event."""
        ev = self.fetch_event(event_slug)
        ev_id = str(ev.get("slug") or ev.get("id") or event_slug)
        ev_exp = str(ev.get("endDate") or "")
        markets = ev.get("markets") or []
        out: list[LiveBookSnapshot] = []
        for m in markets[:max_markets]:
            if m.get("closed") is True or m.get("active") is False:
                continue
            mslug = str(m.get("slug") or "")
            if not mslug:
                continue
            fc = _frac(m.get("feeCoefficient")) or Fraction(0)
            terms = _infer_pmus_price_terms(m, ev_exp)
            long_yes = _pmus_is_long_yes(m)
            try:
                snap = self.fetch_market_book(
                    mslug,
                    event_id=ev_id,
                    title=str(m.get("title") or m.get("question") or mslug),
                    fee_coeff=fc,
                    price_terms=terms,
                    long_is_yes=long_yes,
                    metadata={"end_date": str(m.get("endDate") or ev_exp)},
                )
                out.append(snap)
            except httpx.HTTPError:
                continue
        return out

    async def fetch_ws_book_snapshots(
        self,
        markets: Sequence[Mapping[str, Any]],
        *,
        event_id: str = "",
        event_expiry: str = "",
        timeout_seconds: float = 3.5,
    ) -> list[LiveBookSnapshot]:
        """Fetch full L2 snapshots for many PMUS markets in ONE authenticated WS round trip."""
        if self.signer is None:
            raise RuntimeError("PolymarketUSFeed.fetch_ws_book_snapshots requires PolymarketUSSigner")
        meta_by_slug: dict[str, tuple[Mapping[str, Any], AssetPriceTerms | None, Fraction, bool]] = {}
        slugs: list[str] = []
        for m in markets:
            if m.get("closed") is True or m.get("active") is False:
                continue
            slug = str(m.get("slug") or "")
            if not slug:
                continue
            slugs.append(slug)
            meta_by_slug[slug] = (
                m,
                _infer_pmus_price_terms(m, event_expiry),
                _frac(m.get("feeCoefficient")) or Fraction(0),
                _pmus_is_long_yes(m),
            )
        if not slugs:
            return []

        headers = self.signer.sign_headers("GET", "/v1/ws/markets")
        headers["User-Agent"] = USER_AGENT
        snaps: dict[str, LiveBookSnapshot] = {}
        deadline = time.monotonic() + timeout_seconds
        async with websockets.connect(PMUS_WS_MARKETS, additional_headers=headers, open_timeout=10.0) as ws:
            # Subscribe in chunks of 100 slugs (exact documented PMUS per-subscription limit).
            for idx, start in enumerate(range(0, len(slugs), 100), start=1):
                req = {
                    "subscribe": {
                        "request_id": f"snap-{idx}-{_now_ms()}",
                        "subscription_type": 1,
                        "market_slugs": slugs[start : start + 100],
                    }
                }
                await ws.send(json.dumps(req))
            while len(snaps) < len(slugs) and time.monotonic() < deadline:
                rem = max(0.05, deadline - time.monotonic())
                idle_wait = 0.35 if snaps else 0.8
                try:
                    raw_msg = await asyncio.wait_for(ws.recv(), timeout=min(idle_wait, rem))
                except asyncio.TimeoutError:
                    if snaps:
                        break
                    continue
                mono = time.monotonic_ns()
                recv_ms = _now_ms()
                try:
                    data = json.loads(raw_msg)
                except json.JSONDecodeError:
                    continue
                md = data.get("marketData")
                if not isinstance(md, dict):
                    continue
                slug = str(md.get("marketSlug") or md.get("slug") or "")
                if slug not in meta_by_slug:
                    continue
                m, terms, fc, long_yes = meta_by_slug[slug]
                bids_r: list[tuple[Fraction, Fraction]] = []
                asks_r: list[tuple[Fraction, Fraction]] = []
                for lvl in md.get("bids") or []:
                    p, q = _frac(lvl.get("px")), _frac(lvl.get("qty"))
                    if p is not None and q is not None and q > 0:
                        if long_yes:
                            bids_r.append((p, q))
                        else:
                            asks_r.append((Fraction(1) - p, q))
                for lvl in md.get("offers") or md.get("asks") or []:
                    p, q = _frac(lvl.get("px")), _frac(lvl.get("qty"))
                    if p is not None and q is not None and q > 0:
                        if long_yes:
                            asks_r.append((p, q))
                        else:
                            bids_r.append((Fraction(1) - p, q))
                raw_l = _normalize_ladder(asks_r, bids_r)
                fee_l = pmus_fee_adjusted_ladder(raw_l, fc)
                stats = md.get("stats") or {}
                last_px = _frac(stats.get("lastTradePx"))
                if last_px is not None and not long_yes:
                    last_px = Fraction(1) - last_px
                snaps[slug] = LiveBookSnapshot(
                    venue=VenueKind.PMUS,
                    market_id=slug,
                    event_id=event_id,
                    title=str(m.get("title") or m.get("question") or slug),
                    raw_ladder=raw_l,
                    fee_adjusted_ladder=fee_l,
                    venue_ts_ms=_parse_iso_ms(md.get("transactTime")) or _parse_iso_ms(stats.get("lastTradeSetTime")),
                    recv_ts_ms=recv_ms,
                    mono_ns=mono,
                    executable=True,
                    last_trade_price=last_px,
                    carry_apy=PMUS_CARRY_APY,
                    fee_coeff=fc,
                    price_terms=terms,
                    metadata={"end_date": str(m.get("endDate") or event_expiry)},
                )
        return [snaps[s] for s in slugs if s in snaps]

    async def stream_markets_ws(
        self,
        market_slugs: Sequence[str],
        *,
        duration_seconds: float = 10.0,
        subscription_types: Sequence[int] = (1, 3),
    ) -> AsyncIterator[LiveBookSnapshot | LiveTradePrint]:
        """Stream real-time PMUS L2 books (`type=1`) and trades (`type=3`) via authenticated Ed25519 WS."""
        if self.signer is None:
            raise RuntimeError("PolymarketUSFeed.stream_markets_ws requires PolymarketUSSigner")
        headers = self.signer.sign_headers("GET", "/v1/ws/markets")
        headers["User-Agent"] = USER_AGENT
        deadline = time.monotonic() + duration_seconds
        async with websockets.connect(PMUS_WS_MARKETS, additional_headers=headers, open_timeout=10.0) as ws:
            for idx, sub_type in enumerate(subscription_types, start=1):
                req = {
                    "subscribe": {
                        "request_id": f"semarb-{idx}-{_now_ms()}",
                        "subscription_type": int(sub_type),
                        "market_slugs": list(market_slugs),
                    }
                }
                await ws.send(json.dumps(req))
            while time.monotonic() < deadline:
                rem = max(0.05, deadline - time.monotonic())
                try:
                    raw_msg = await asyncio.wait_for(ws.recv(), timeout=min(1.5, rem))
                except asyncio.TimeoutError:
                    continue
                mono = time.monotonic_ns()
                recv_ms = _now_ms()
                try:
                    data = json.loads(raw_msg)
                except json.JSONDecodeError:
                    continue
                if "marketData" in data and isinstance(data["marketData"], dict):
                    md = data["marketData"]
                    slug = str(md.get("marketSlug") or md.get("slug") or data.get("marketSlug") or "")
                    if not slug:
                        continue
                    bids_r = [
                        (p, q)
                        for lvl in (md.get("bids") or [])
                        if (p := _frac(lvl.get("px"))) is not None and (q := _frac(lvl.get("qty"))) is not None
                    ]
                    asks_r = [
                        (p, q)
                        for lvl in (md.get("offers") or md.get("asks") or [])
                        if (p := _frac(lvl.get("px"))) is not None and (q := _frac(lvl.get("qty"))) is not None
                    ]
                    raw_l = _normalize_ladder(asks_r, bids_r)
                    yield LiveBookSnapshot(
                        venue=VenueKind.PMUS,
                        market_id=slug,
                        event_id="",
                        title=slug,
                        raw_ladder=raw_l,
                        fee_adjusted_ladder=raw_l,
                        venue_ts_ms=_parse_iso_ms(md.get("transactTime")),
                        recv_ts_ms=recv_ms,
                        mono_ns=mono,
                        executable=True,
                        last_trade_price=_frac((md.get("stats") or {}).get("lastTradePx")),
                        carry_apy=PMUS_CARRY_APY,
                    )
                elif "trade" in data and isinstance(data["trade"], dict):
                    tr = data["trade"]
                    px = _frac(tr.get("price") or tr.get("px"))
                    sz = _frac(tr.get("quantity") or tr.get("qty") or tr.get("size"))
                    slug = str(tr.get("marketSlug") or tr.get("slug") or "")
                    if px is not None and sz is not None and slug:
                        yield LiveTradePrint(
                            venue=VenueKind.PMUS,
                            market_id=slug,
                            price=px,
                            size=sz,
                            taker_side=str(tr.get("side") or "unknown").lower(),
                            venue_ts_ms=_parse_iso_ms(tr.get("transactTime") or tr.get("timestamp")),
                            recv_ts_ms=recv_ms,
                            mono_ns=mono,
                        )


class PMUSPrivateRFQStream:
    """Persistent real-time Polymarket US Private WebSocket stream (`SUBSCRIPTION_TYPE_RFQ`).

    Eliminates the mathematical impossibility of draining a ~300 RFQ/s exchange firehose
    through a 1 req/s (100 RFQ/s) REST straw:
    - Receives 100% of live `rfqCreated`, `rfqClosed`, `rfqTrade`, and private quote
      lifecycle events (`quoteCreated`, `quoteDeleted`, `quoteAccepted`, `quoteConfirmed`,
      `quoteExecuted`) in milliseconds with ZERO REST rate-limit stalls and ZERO page caps.
    - Continuously maintains the live open-RFQ book (`open_rfqs_by_id`), live `rfqTrade`
      buffer (`trades_by_id`), and `symbol -> signed comboLegs` index at zero HTTP cost.
    - Strictly read-only (WebSocket subscribe only; zero order/quote writes).
    """

    def __init__(self, signer: PolymarketUSSigner, *, execution_ledger_path: Path | None = None) -> None:
        self.signer = signer
        self.execution_ledger_path = execution_ledger_path
        self._lock = threading.Lock()
        self._stop_evt = threading.Event()
        self._ready_evt = threading.Event()
        self._quote_available = threading.Event()
        self._thread: threading.Thread | None = None
        self._open_rfqs: dict[str, dict[str, Any]] = {}
        self._open_rfq_seen_ms: dict[str, int] = {}
        self._trades_by_id: dict[str, dict[str, Any]] = {}
        self._combo_legs_by_symbol: dict[str, tuple[tuple[str, str], ...]] = {}
        self._quote_events: list[dict[str, Any]] = []
        self._connected: bool = False
        self._first_connected_at_ms: int | None = None
        self._last_connected_at_ms: int | None = None
        self._last_event_ms: int | None = None
        self._reconnect_count: int = 0
        self._total_created: int = 0
        self._total_closed: int = 0
        self._total_trades: int = 0
        self._last_error: str = ""

    @property
    def is_running(self) -> bool:
        return self._thread is not None and self._thread.is_alive() and not self._stop_evt.is_set()

    def start(self) -> None:
        with self._lock:
            if self._thread is not None and self._thread.is_alive():
                return
            self._stop_evt.clear()
            self._thread = threading.Thread(
                target=self._run_thread,
                name="pmus-private-rfq-stream",
                daemon=True,
            )
            self._thread.start()

    def stop(self, timeout: float = 2.0) -> None:
        self._stop_evt.set()
        th = self._thread
        if th is not None and th.is_alive():
            th.join(timeout=timeout)
        with self._lock:
            self._connected = False
            self._thread = None

    def wait_ready(self, timeout: float = 5.0) -> bool:
        return self._ready_evt.wait(timeout=max(0.0, float(timeout)))

    def _run_thread(self) -> None:
        loop = asyncio.new_event_loop()
        asyncio.set_event_loop(loop)
        from semarb.live.execution_state import ExecutionLedger

        ledger = None
        try:
            if self.execution_ledger_path is not None:
                ledger = ExecutionLedger(self.execution_ledger_path)
            loop.run_until_complete(self._stream_loop(ledger))
        finally:
            if ledger is not None:
                ledger.close()
            try:
                loop.close()
            except Exception:
                pass

    def _ingest_message(self, data: Mapping[str, Any], recv_ms: int) -> None:
        ev = data.get("rfqEvent")
        if not isinstance(ev, Mapping):
            return
        with self._lock:
            self._last_event_ms = recv_ms
            created = ev.get("rfqCreated")
            if isinstance(created, Mapping):
                rfq = created.get("rfq")
                if isinstance(rfq, Mapping):
                    rid = str(rfq.get("id") or "")
                    sym = str(rfq.get("symbol") or "").strip()
                    raw_legs = rfq.get("comboLegs") or []
                    if sym and raw_legs and sym not in self._combo_legs_by_symbol:
                        parsed = tuple(
                            (str(l.get("symbol") or ""), str(l.get("side") or ""))
                            for l in raw_legs
                            if l.get("symbol") and l.get("side") in ("SIDE_BUY", "SIDE_SELL")
                        )
                        if parsed and len({m for m, _ in parsed}) == len(parsed):
                            self._combo_legs_by_symbol[sym] = parsed
                    if rid:
                        self._open_rfqs[rid] = dict(rfq)
                        self._open_rfq_seen_ms[rid] = _parse_iso_ms(rfq.get("createdTime")) or recv_ms
                        self._total_created += 1
                return

            closed = ev.get("rfqClosed")
            if isinstance(closed, Mapping):
                rfq = closed.get("rfq")
                if isinstance(rfq, Mapping):
                    rid = str(rfq.get("id") or "")
                    sym = str(rfq.get("symbol") or "").strip()
                    raw_legs = rfq.get("comboLegs") or []
                    if sym and raw_legs and sym not in self._combo_legs_by_symbol:
                        parsed = tuple(
                            (str(l.get("symbol") or ""), str(l.get("side") or ""))
                            for l in raw_legs
                            if l.get("symbol") and l.get("side") in ("SIDE_BUY", "SIDE_SELL")
                        )
                        if parsed and len({m for m, _ in parsed}) == len(parsed):
                            self._combo_legs_by_symbol[sym] = parsed
                    if rid:
                        self._open_rfqs.pop(rid, None)
                        self._open_rfq_seen_ms.pop(rid, None)
                        self._total_closed += 1
                return

            trade_ev = ev.get("rfqTrade")
            if isinstance(trade_ev, Mapping):
                tr = trade_ev.get("trade")
                if isinstance(tr, Mapping):
                    tid = str(tr.get("tradeId") or "")
                    if tid:
                        self._trades_by_id[tid] = dict(tr)
                        self._total_trades += 1
                return

            for q_key in ("quoteCreated", "quoteDeleted", "quoteAccepted", "quoteConfirmed", "quoteExecuted"):
                if q_key in ev and isinstance(ev[q_key], Mapping):
                    self._quote_events.append({"event_type": q_key, "received_at_ms": recv_ms, "payload": dict(ev[q_key])})
                    self._quote_available.set()
                    return

    async def _stream_loop(self, ledger: ExecutionLedger | None = None) -> None:
        from semarb.live.venue_schema import record_pmus_order_frame

        backoff = 0.5
        while not self._stop_evt.is_set():
            try:
                headers = self.signer.sign_headers("GET", "/v1/ws/private")
                headers["User-Agent"] = USER_AGENT
                async with websockets.connect(
                    PMUS_WS_PRIVATE,
                    additional_headers=headers,
                    open_timeout=10.0,
                    ping_interval=20.0,
                    ping_timeout=20.0,
                ) as ws:
                    await ws.send(
                        json.dumps(
                            {
                                "subscribe": {
                                    "requestId": f"rfq-stream-{_now_ms()}",
                                    "subscriptionType": "SUBSCRIPTION_TYPE_RFQ",
                                }
                            }
                        )
                    )
                    if ledger is not None:
                        for kind in ("SUBSCRIPTION_TYPE_ORDER", "SUBSCRIPTION_TYPE_ORDER_SNAPSHOT"):
                            await ws.send(json.dumps({"subscribe": {
                                "requestId": f"{kind}-{_now_ms()}", "subscriptionType": kind, "marketSlugs": [],
                            }}))
                    now_c = _now_ms()
                    with self._lock:
                        if self._first_connected_at_ms is None:
                            self._first_connected_at_ms = now_c
                        else:
                            self._reconnect_count += 1
                        self._last_connected_at_ms = now_c
                        self._connected = True
                        self._last_error = ""
                    self._ready_evt.set()
                    backoff = 0.5

                    while not self._stop_evt.is_set():
                        try:
                            raw_msg = await asyncio.wait_for(ws.recv(), timeout=0.5)
                        except asyncio.TimeoutError:
                            continue
                        recv_ms = _now_ms()
                        try:
                            data = json.loads(raw_msg)
                        except json.JSONDecodeError:
                            continue
                        if isinstance(data, Mapping):
                            if ledger is not None and (
                                "orderSubscriptionUpdate" in data or "orderSubscriptionSnapshot" in data
                            ):
                                record_pmus_order_frame(ledger, data, recv_ms)
                            else:
                                self._ingest_message(data, recv_ms)
            except Exception as exc:
                with self._lock:
                    self._connected = False
                    self._last_error = f"{type(exc).__name__}: {exc}"
                if self._stop_evt.is_set():
                    break
                await asyncio.sleep(min(8.0, backoff))
                backoff = min(8.0, backoff * 2.0)

    def snapshot(
        self,
        *,
        drain_trades: bool = True,
        max_open_age_ms: int | None = 120_000,
    ) -> tuple[list[dict[str, Any]], list[dict[str, Any]], dict[str, tuple[tuple[str, str], ...]], dict[str, Any]]:
        """Read current live open RFQs, buffered `rfqTrade` prints, symbol->legs map, and stream metadata."""
        now = _now_ms()
        with self._lock:
            if max_open_age_ms is not None and max_open_age_ms > 0:
                cutoff = now - int(max_open_age_ms)
                stale_ids = [rid for rid, ts in self._open_rfq_seen_ms.items() if ts < cutoff]
                for rid in stale_ids:
                    self._open_rfqs.pop(rid, None)
                    self._open_rfq_seen_ms.pop(rid, None)
            open_rfqs = list(self._open_rfqs.values())
            trades = list(self._trades_by_id.values())
            if drain_trades:
                self._trades_by_id.clear()
            legs_copy = dict(self._combo_legs_by_symbol)
            meta = {
                "connected": self._connected,
                "first_connected_at_ms": self._first_connected_at_ms,
                "last_connected_at_ms": self._last_connected_at_ms,
                "last_event_ms": self._last_event_ms,
                "reconnect_count": self._reconnect_count,
                "total_created": self._total_created,
                "total_closed": self._total_closed,
                "total_trades": self._total_trades,
                "open_rfq_count": len(open_rfqs),
                "last_error": self._last_error,
            }
        return open_rfqs, trades, legs_copy, meta

    def drain_quote_events(self) -> list[dict[str, Any]]:
        """Drain private quote lifecycle events (`quoteAccepted`, `quoteExecuted`, etc.) for millisecond last-look."""
        with self._lock:
            evts = list(self._quote_events)
            self._quote_events.clear()
            self._quote_available.clear()
            return evts

    def wait_quote_events(self, timeout: float | None = None) -> list[dict[str, Any]]:
        self._quote_available.wait(timeout)
        return self.drain_quote_events()

    def wake_quote_waiter(self) -> None:
        self._quote_available.set()

    @property
    def connection_epoch(self) -> int | None:
        with self._lock:
            return self._last_connected_at_ms if self._connected else None


# --------------------------------------------------------------------------- #
# 2. Kalshi Read-Only Feed (RSA-PSS REST + WS + CF Benchmarks 5Hz + Perps)
# --------------------------------------------------------------------------- #


class KalshiFeed:
    """Read-only Kalshi REST + authenticated RSA-PSS WebSocket + CF Benchmarks 5Hz connector."""

    def __init__(
        self,
        signer: KalshiSigner | None = None,
        *,
        timeout: float = 12.0,
        client: httpx.Client | None = None,
    ) -> None:
        self.signer = signer
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def _get(
        self,
        path: str,
        params: Sequence[tuple[str, str]] | Mapping[str, Any] | None = None,
        *,
        authenticated: bool = False,
    ) -> dict[str, Any]:
        headers: dict[str, str] = {"User-Agent": USER_AGENT, "Accept": "application/json"}
        if authenticated:
            if self.signer is None:
                raise RuntimeError("KalshiFeed authenticated GET requires KalshiSigner")
            headers.update(self.signer.sign_headers("GET", path))
        resp = self.http.get(f"{KALSHI_BASE}{path}", params=params, headers=headers)
        resp.raise_for_status()
        return resp.json()

    def verify_auth(self) -> dict[str, Any]:
        """Verify Kalshi RSA-PSS authentication via read-only GET /trade-api/v2/portfolio/balance."""
        try:
            data = self._get("/trade-api/v2/portfolio/balance", authenticated=True)
            return {
                "ok": True,
                "endpoint": "/trade-api/v2/portfolio/balance",
                "keys": sorted(data.keys()) if isinstance(data, dict) else [],
            }
        except httpx.HTTPStatusError as exc:
            return {"ok": False, "status": exc.response.status_code, "detail": exc.response.text[:160]}
        except Exception as exc:
            return {"ok": False, "error": str(exc)}

    def fetch_cfbenchmarks_rest(self, index_id: str = "BRTI") -> dict[str, Any]:
        """Query Kalshi's CF Benchmarks REST passthrough (authenticated, zero separate subscription)."""
        for path in (
            "/trade-api/v2/cfbenchmarks/values",
            "/trade-api/v2/cfbenchmarks/value",
            "/trade-api/v2/cfbenchmarks/indices",
        ):
            try:
                data = self._get(path, params={"id": index_id}, authenticated=True)
                return {"ok": True, "endpoint": path, "data": data}
            except httpx.HTTPStatusError as exc:
                if exc.response.status_code in (401, 403):
                    return {"ok": False, "endpoint": path, "status": exc.response.status_code}
                continue
        return {"ok": False, "error": "no matching cfbenchmarks REST path"}

    def fetch_series_events(self, series_ticker: str, *, limit: int = 50) -> list[dict[str, Any]]:
        """Fetch open events with nested markets for a Kalshi series (e.g. KXBTC, KX10YRRATEEVENT)."""
        data = self._get(
            "/trade-api/v2/events",
            params={"series_ticker": series_ticker, "status": "open", "with_nested_markets": "true", "limit": str(limit)},
            authenticated=False,
        )
        return list(data.get("events") or [])

    def fetch_batch_orderbooks(
        self,
        tickers: Sequence[str],
        *,
        market_meta: Mapping[str, Mapping[str, Any]] | None = None,
        fee_multiplier: Number = Fraction(7, 100),
    ) -> list[LiveBookSnapshot]:
        """Fetch up to 100 Kalshi order books per request via repeated `tickers=` query params."""
        if not tickers:
            return []
        meta_map = market_meta or {}
        out: list[LiveBookSnapshot] = []
        # Batch 100 tickers per HTTP call (Kalshi documented limit).
        for start in range(0, len(tickers), 100):
            chunk = list(tickers[start : start + 100])
            params = [("tickers", t) for t in chunk]
            data = self._get("/trade-api/v2/markets/orderbooks", params=params, authenticated=False)
            mono = time.monotonic_ns()
            recv_ms = _now_ms()
            books = data.get("orderbooks") or data.get("orderbooks_fp") or []
            for entry in books:
                ticker = str(entry.get("ticker") or entry.get("market_ticker") or "")
                if not ticker:
                    continue
                ob = entry.get("orderbook_fp") or entry.get("orderbook") or entry
                yes_lvls = ob.get("yes_dollars") or ob.get("yes") or []
                no_lvls = ob.get("no_dollars") or ob.get("no") or []
                bids_r: list[tuple[Fraction, Fraction]] = []
                asks_r: list[tuple[Fraction, Fraction]] = []
                is_cents = "yes" in ob and "yes_dollars" not in ob
                scale = Fraction(1, 100) if is_cents else Fraction(1)
                for pair in yes_lvls:
                    if len(pair) >= 2:
                        p = _frac(pair[0])
                        q = _frac(pair[1])
                        if p is not None and q is not None and q > 0:
                            bids_r.append((p * scale, q))
                for pair in no_lvls:
                    if len(pair) >= 2:
                        p = _frac(pair[0])
                        q = _frac(pair[1])
                        if p is not None and q is not None and q > 0:
                            asks_r.append((Fraction(1) - p * scale, q))
                raw_l = _normalize_ladder(asks_r, bids_r)
                fm = as_fraction(fee_multiplier)
                fee_l = kalshi_fee_adjusted_ladder(raw_l, fm)
                m = meta_map.get(ticker, {})
                terms = _infer_kalshi_price_terms(m) if m else None
                out.append(
                    LiveBookSnapshot(
                        venue=VenueKind.KALSHI,
                        market_id=ticker,
                        event_id=str(m.get("event_ticker") or ""),
                        title=str(m.get("title") or m.get("subtitle") or ticker),
                        raw_ladder=raw_l,
                        fee_adjusted_ladder=fee_l,
                        venue_ts_ms=recv_ms,
                        recv_ts_ms=recv_ms,
                        mono_ns=mono,
                        executable=True,
                        last_trade_price=_frac(m.get("last_price_dollars")),
                        carry_apy=KALSHI_CARRY_APY,
                        fee_coeff=fm,
                        price_terms=terms,
                        exchange_index=int(m.get("exchange_index") or 0),
                        metadata={
                            "close_time": str(m.get("close_time") or ""),
                            "strike_type": str(m.get("strike_type") or ""),
                            "floor_strike": m.get("floor_strike"),
                            "cap_strike": m.get("cap_strike"),
                            "exchange_index": int(m.get("exchange_index") or 0),
                        },
                    )
                )
        return out

    async def stream_ws(
        self,
        *,
        market_tickers: Sequence[str] = (),
        cf_index_ids: Sequence[str] = ("BRTI", "ETHUSD_RTI", "SOLUSD_RTI"),
        use_5hz: bool = True,
        duration_seconds: float = 10.0,
    ) -> AsyncIterator[LiveBookSnapshot | LiveIndexTick | LiveTradePrint]:
        """Stream live Kalshi `orderbook_delta`, `trade`, and `cfbenchmarks_value_5hz` ticks."""
        if self.signer is None:
            raise RuntimeError("KalshiFeed.stream_ws requires KalshiSigner")
        headers = self.signer.sign_headers("GET", "/trade-api/ws/v2")
        headers["User-Agent"] = USER_AGENT
        deadline = time.monotonic() + duration_seconds
        # Local exact L2 state per ticker maintained across snapshot + orderbook_delta frames.
        yes_books: dict[str, dict[Fraction, Fraction]] = {}
        no_books: dict[str, dict[Fraction, Fraction]] = {}

        async with websockets.connect(KALSHI_WS, additional_headers=headers, open_timeout=10.0) as ws:
            msg_id = 1
            if market_tickers:
                await ws.send(
                    json.dumps({
                        "id": msg_id,
                        "cmd": "subscribe",
                        "params": {
                            "channels": ["orderbook_delta", "trade"],
                            "market_tickers": list(market_tickers),
                        },
                    })
                )
                msg_id += 1
            if cf_index_ids:
                cf_ch = "cfbenchmarks_value_5hz" if use_5hz else "cfbenchmarks_value"
                await ws.send(
                    json.dumps({
                        "id": msg_id,
                        "cmd": "subscribe",
                        "params": {
                            "channels": [cf_ch],
                            "index_ids": list(cf_index_ids),
                        },
                    })
                )
                msg_id += 1

            while time.monotonic() < deadline:
                rem = max(0.05, deadline - time.monotonic())
                try:
                    raw = await asyncio.wait_for(ws.recv(), timeout=min(1.5, rem))
                except asyncio.TimeoutError:
                    continue
                mono = time.monotonic_ns()
                recv_ms = _now_ms()
                try:
                    frame = json.loads(raw)
                except json.JSONDecodeError:
                    continue
                mtype = str(frame.get("type") or "")
                body = frame.get("msg") if isinstance(frame.get("msg"), dict) else frame

                if mtype in ("cfbenchmarks_value", "cfbenchmarks_value_5hz") or "index_id" in body:
                    idx_id = str(body.get("index_id") or body.get("id") or "")
                    val = _frac(body.get("value_usd") or body.get("value") or body.get("price") or body.get("index_value"))
                    avg60 = _frac(body.get("avg_60s") or body.get("trailing_60s_avg") or body.get("sixty_second_avg"))
                    if idx_id and val is not None:
                        yield LiveIndexTick(
                            source="kalshi_cfbenchmarks",
                            index_id=idx_id,
                            value=val,
                            trailing_60s_avg=avg60,
                            venue_ts_ms=_parse_iso_ms(body.get("source_ts_ms") or body.get("ts") or body.get("timestamp")),
                            recv_ts_ms=recv_ms,
                            mono_ns=mono,
                        )
                elif mtype == "orderbook_snapshot":
                    tkr = str(body.get("market_ticker") or "")
                    if not tkr:
                        continue
                    yb: dict[Fraction, Fraction] = {}
                    nb: dict[Fraction, Fraction] = {}
                    is_dollars = any(k in body for k in ("yes_dollars_fp", "no_dollars_fp", "yes_dollars", "no_dollars"))
                    scale = Fraction(1) if is_dollars else Fraction(1, 100)
                    for pair in body.get("yes_dollars_fp") or body.get("yes_dollars") or body.get("yes") or []:
                        if len(pair) >= 2 and (p := _frac(pair[0])) is not None and (q := _frac(pair[1])) is not None and q > 0:
                            yb[p * scale] = q
                    for pair in body.get("no_dollars_fp") or body.get("no_dollars") or body.get("no") or []:
                        if len(pair) >= 2 and (p := _frac(pair[0])) is not None and (q := _frac(pair[1])) is not None and q > 0:
                            nb[p * scale] = q
                    yes_books[tkr] = yb
                    no_books[tkr] = nb
                    raw_l = _normalize_ladder([(Fraction(1) - p, q) for p, q in nb.items()], list(yb.items()))
                    yield LiveBookSnapshot(
                        venue=VenueKind.KALSHI,
                        market_id=tkr,
                        event_id="",
                        title=tkr,
                        raw_ladder=raw_l,
                        fee_adjusted_ladder=kalshi_fee_adjusted_ladder(raw_l),
                        venue_ts_ms=_parse_iso_ms(body.get("ts")),
                        recv_ts_ms=recv_ms,
                        mono_ns=mono,
                        executable=True,
                        carry_apy=KALSHI_CARRY_APY,
                        fee_coeff=Fraction(7, 100),
                    )
                elif mtype == "orderbook_delta":
                    tkr = str(body.get("market_ticker") or "")
                    side = str(body.get("side") or "").lower()
                    px = _frac(body.get("price_dollars") if "price_dollars" in body else body.get("price"))
                    delta = _frac(body.get("delta_fp") if "delta_fp" in body else body.get("delta"))
                    if not tkr or px is None or delta is None:
                        continue
                    if "price_dollars" not in body and px > 1:
                        px = px / 100
                    book = yes_books.setdefault(tkr, {}) if side == "yes" else no_books.setdefault(tkr, {})
                    new_q = book.get(px, Fraction(0)) + delta
                    if new_q <= 0:
                        book.pop(px, None)
                    else:
                        book[px] = new_q
                    yb = yes_books.get(tkr, {})
                    nb = no_books.get(tkr, {})
                    raw_l = _normalize_ladder([(Fraction(1) - p, q) for p, q in nb.items()], list(yb.items()))
                    yield LiveBookSnapshot(
                        venue=VenueKind.KALSHI,
                        market_id=tkr,
                        event_id="",
                        title=tkr,
                        raw_ladder=raw_l,
                        fee_adjusted_ladder=kalshi_fee_adjusted_ladder(raw_l),
                        venue_ts_ms=_parse_iso_ms(body.get("ts")),
                        recv_ts_ms=recv_ms,
                        mono_ns=mono,
                        executable=True,
                        carry_apy=KALSHI_CARRY_APY,
                        fee_coeff=Fraction(7, 100),
                    )
                elif mtype == "trade":
                    tkr = str(body.get("market_ticker") or "")
                    px = _frac(body.get("yes_price_dollars") if "yes_price_dollars" in body else body.get("yes_price"))
                    sz = _frac(body.get("count_fp") if "count_fp" in body else body.get("count"))
                    if tkr and px is not None and sz is not None:
                        if "yes_price_dollars" not in body and px > 1:
                            px = px / 100
                        yield LiveTradePrint(
                            venue=VenueKind.KALSHI,
                            market_id=tkr,
                            price=px,
                            size=sz,
                            taker_side=str(body.get("taker_side") or "unknown").lower(),
                            venue_ts_ms=_parse_iso_ms(body.get("ts")),
                            recv_ts_ms=recv_ms,
                            mono_ns=mono,
                        )


# --------------------------------------------------------------------------- #
# 3. Coinbase Advanced / CFM Read-Only Feed (CDP JWT REST + Public WS)
# --------------------------------------------------------------------------- #


class CoinbaseFeed:
    """Read-only Coinbase Advanced Trade (CDP Ed25519/ES256 JWT) + CFM US Futures/Perps feed."""

    def __init__(
        self,
        signer: CoinbaseCDPSigner | None = None,
        *,
        timeout: float = 12.0,
        client: httpx.Client | None = None,
    ) -> None:
        self.signer = signer
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def _auth_get(self, path: str, params: Mapping[str, Any] | None = None) -> dict[str, Any]:
        if self.signer is None:
            raise RuntimeError("CoinbaseFeed authenticated GET requires CoinbaseCDPSigner")
        headers = self.signer.auth_headers("GET", "api.coinbase.com", path)
        headers["User-Agent"] = USER_AGENT
        resp = self.http.get(f"{COINBASE_API}{path}", params=params, headers=headers)
        resp.raise_for_status()
        return resp.json()

    def verify_auth(self) -> dict[str, Any]:
        """Verify Coinbase CDP JWT authentication via read-only GET /api/v3/brokerage/accounts."""
        try:
            data = self._auth_get("/api/v3/brokerage/accounts", params={"limit": "5"})
            accts = data.get("accounts") or []
            return {
                "ok": True,
                "endpoint": "/api/v3/brokerage/accounts",
                "account_count_sample": len(accts),
                "alg": self.signer.algorithm if self.signer else None,
            }
        except httpx.HTTPStatusError as exc:
            return {"ok": False, "status": exc.response.status_code, "detail": exc.response.text[:160]}
        except Exception as exc:
            return {"ok": False, "error": str(exc)}

    def fetch_spot_tick(self, product_id: str = "BTC-USD") -> LiveIndexTick:
        """Fetch real-time spot mark from Coinbase Exchange public ticker."""
        resp = self.http.get(f"{COINBASE_EXCHANGE}/products/{product_id}/ticker")
        resp.raise_for_status()
        mono = time.monotonic_ns()
        recv_ms = _now_ms()
        data = resp.json()
        px = _frac(data.get("price"))
        if px is None:
            raise RuntimeError(f"Coinbase ticker missing price for {product_id}")
        return LiveIndexTick(
            source="coinbase_spot",
            index_id=product_id,
            value=px,
            trailing_60s_avg=None,
            venue_ts_ms=_parse_iso_ms(data.get("time")),
            recv_ts_ms=recv_ms,
            mono_ns=mono,
        )

    def discover_us_futures_and_perps(self, *, limit: int = 40) -> list[dict[str, Any]]:
        """Discover live US-regulated Coinbase Financial Markets (CFM) futures/perps via CDP REST."""
        data = self._auth_get(
            "/api/v3/brokerage/products",
            params={"product_type": "FUTURE", "limit": str(limit)},
        )
        out: list[dict[str, Any]] = []
        for p in data.get("products") or []:
            out.append({
                "product_id": str(p.get("product_id") or ""),
                "price": str(p.get("price") or ""),
                "display_name": str(p.get("display_name") or p.get("alias") or ""),
                "contract_expiry_type": str((p.get("future_product_details") or {}).get("contract_expiry_type") or ""),
                "perpetual": bool((p.get("future_product_details") or {}).get("perpetual_details")),
            })
        return out


# --------------------------------------------------------------------------- #
# 4. Polymarket International Read-Only Signal Feed (HARD-LOCKED executable=False)
# --------------------------------------------------------------------------- #


class PolymarketIntlSignalFeed:
    """Strictly read-only Polymarket International CLOB & clarification signal feed (`executable=False`)."""

    def __init__(self, *, timeout: float = 12.0, client: httpx.Client | None = None) -> None:
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )

    def close(self) -> None:
        if self._owns_client:
            self.http.close()

    def fetch_batch_books(self, token_ids: Sequence[str]) -> list[LiveBookSnapshot]:
        """Batch-read up to 500 PM Intl CLOB books per call; ALWAYS tagged `executable=False`."""
        if not token_ids:
            return []
        out: list[LiveBookSnapshot] = []
        for start in range(0, len(token_ids), 500):
            chunk = [{"token_id": str(tid)} for tid in token_ids[start : start + 500]]
            resp = self.http.post(f"{PM_INTL_CLOB}/books", json=chunk)
            resp.raise_for_status()
            mono = time.monotonic_ns()
            recv_ms = _now_ms()
            for book in resp.json() or []:
                aid = str(book.get("asset_id") or "")
                if not aid:
                    continue
                bids_r = [
                    (p, q)
                    for lvl in (book.get("bids") or [])
                    if (p := _frac(lvl.get("price"))) is not None and (q := _frac(lvl.get("size"))) is not None
                ]
                asks_r = [
                    (p, q)
                    for lvl in (book.get("asks") or [])
                    if (p := _frac(lvl.get("price"))) is not None and (q := _frac(lvl.get("size"))) is not None
                ]
                raw_l = _normalize_ladder(asks_r, bids_r)
                out.append(
                    LiveBookSnapshot(
                        venue=VenueKind.PM_INTL_SIGNAL,
                        market_id=aid,
                        event_id=str(book.get("market") or ""),
                        title=aid,
                        raw_ladder=raw_l,
                        fee_adjusted_ladder=raw_l,
                        venue_ts_ms=_parse_iso_ms(book.get("timestamp")),
                        recv_ts_ms=recv_ms,
                        mono_ns=mono,
                        executable=False,  # HARD-LOCKED US COMPLIANCE INVARIANT
                        last_trade_price=_frac(book.get("last_trade_price")),
                    )
                )
        return out

    def fetch_clarifications(self, market_id: str) -> list[LiveClarification]:
        """Fetch live Gamma governance clarifications / rulebook updates for a market ID."""
        resp = self.http.get(f"{PM_INTL_GAMMA}/market-clarifications", params={"market_id": market_id})
        resp.raise_for_status()
        rows = resp.json() or []
        return [
            LiveClarification(
                venue=VenueKind.PM_INTL_SIGNAL,
                market_id=str(r.get("marketId") or market_id),
                event_id=str(r.get("eventId") or ""),
                clarification_id=str(r.get("id") or ""),
                content=str(r.get("content") or ""),
                timestamp_ms=_parse_iso_ms(r.get("txTimestamp") or r.get("createdAt")),
            )
            for r in rows
            if isinstance(r, dict)
        ]
