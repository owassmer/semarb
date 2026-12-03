"""Wave 6 Persistent Dual-WebSocket Sub-Second Event-Driven Sniper & Cross-Venue Arbitrage Engine.

Replaces 23-second REST polling with a continuous <150ms event-driven architecture:
1. **Persistent Kalshi WS** (`cfbenchmarks_value_5hz` for `BRTI`, `ETHUSD_RTI`, `SOLUSD_RTI` +
   live `orderbook_delta` on `KXBTC15M`, `KXETH15M`, `KXSOL15M`, ATM `KXBTCD`/`KXETHD`/`KXSOLD`,
   and `KXINXU` during US cash market hours).
2. **Persistent Polymarket US WS** (`MARKET_DATA` across live `5m`/`15m`/`1h` UpDown + ATM hourly
   `Above` contracts for BTC, ETH, SOL).
3. **Exact Asian-TWAP 60-Second Settlement Pricing (`asian_twap_binary_fair_prob`):**
   Both PMUS and Kalshi settle on the identical 60-second simple average of CF Benchmarks RTI
   (rounded to 2 decimals, `>=` tie rule). Inside the final 60s, tracks every 1-second tick in RAM
   and prices the exact Brownian-bridge partial TWAP variance `(r/60)^2 * (r/3) * sigma_1s^2`.
4. **Tier-1 Exact Cross-Venue Arbitrage (`PMUS 15M ↔ Kalshi 15M` & `1h`):**
   Pairs identical strikes & expiries across venues and fires atomic/thinnest-first IOC pairs
   whenever `YES_venueA_fee_ask + NO_venueB_fee_cost < $0.992`.
5. **Non-Blocking Execution & Full Risk Discipline:**
   All HTTP order submissions & metadata syncs execute via `asyncio.to_thread` so the hot WS loops
   stay live at 5Hz; enforces `LiveRiskController` 25% reserve floor, `position_fp` tracking,
   18% per-event cap, and strict `PM_INTL_SIGNAL` `executable=False`.
"""

from __future__ import annotations

import argparse
import asyncio
from collections import deque
from dataclasses import dataclass, field
from datetime import datetime, timezone
from fractions import Fraction
import json
import math
import os
from pathlib import Path
import signal
import time
from typing import Any

try:
    import fcntl
except ImportError:  # pragma: no cover - non-POSIX fallback
    fcntl = None  # type: ignore[assignment]

import httpx
import websockets

from semarb.core.epistemic import as_fraction
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import ExecutionMode, load_credentials
from semarb.live.executors import (
    LIVE_ARM_TOKEN,
    LiveOrderRequest,
    LiveRiskController,
    PositionDetail,
    UnifiedExecutionRouter,
)
from semarb.live.feeds import (
    KALSHI_CARRY_APY,
    KALSHI_WS,
    PMUS_CARRY_APY,
    PMUS_WS_MARKETS,
    USER_AGENT,
    AssetPriceTerms,
    KalshiFeed,
    LiveBookSnapshot,
    PolymarketUSFeed,
    _frac,
    _infer_kalshi_price_terms,
    _infer_pmus_price_terms,
    _normalize_ladder,
    _now_ms,
    _parse_iso_ms,
    kalshi_fee_adjusted_ladder,
    pmus_fee_adjusted_ladder,
)
from semarb.live.lead_lag_bridge import PMIntlLeadLagBridge
from semarb.live.live_trader import (
    _append_equity_history,
    _write_live_dashboard,
    compute_blended_cfb_vol,
)
from semarb.live.options_feed import CrossAssetMarketDataFeed
from semarb.live.unified_engine import PROFILE_CONFIGS, RiskProfile, kelly_binary_stake_usd


INDEX_TO_ASSET = {
    "BRTI": "BTC",
    "ETHUSD_RTI": "ETH",
    "SOLUSD_RTI": "SOL",
    "XRPUSD_RTI": "XRP",
    "DOGEUSD_RTI": "DOGE",
}
ASSET_TO_INDEX = {v: k for k, v in INDEX_TO_ASSET.items()}
ALT_BTC_BETAS = {"ETH": 1.05, "SOL": 1.15, "XRP": 1.15, "DOGE": 1.25}
SECONDS_PER_YEAR = 365.0 * 86400.0


def acquire_single_instance_lock(lock_path: Path) -> int:
    """Wave 30 OS-level single-instance lock (`fcntl.flock` `LOCK_EX | LOCK_NB`) writing `os.getpid()`.

    Guarantees two live `FastDualWSSniper` processes can NEVER run concurrently against the same accounts.
    Because `flock` is held by the OS kernel, a crash or `SIGKILL` automatically releases the lock.
    """
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(lock_path), os.O_CREAT | os.O_RDWR, 0o644)
    if fcntl is not None:
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except OSError as exc:
            owner_pid = "unknown"
            try:
                os.lseek(fd, 0, os.SEEK_SET)
                raw = os.read(fd, 64).decode("ascii", errors="ignore").strip()
                if raw:
                    owner_pid = raw
            except Exception:
                pass
            os.close(fd)
            raise RuntimeError(
                f"Another live FastDualWSSniper instance is already running (PID {owner_pid}, lock={lock_path})"
            ) from exc
    os.ftruncate(fd, 0)
    os.lseek(fd, 0, os.SEEK_SET)
    os.write(fd, f"{os.getpid()}\n".encode("ascii"))
    os.fsync(fd)
    return fd


def release_single_instance_lock(fd: int | None) -> None:
    """Release and close an OS-level single-instance lock file descriptor safely."""
    if fd is None:
        return
    try:
        if fcntl is not None:
            fcntl.flock(fd, fcntl.LOCK_UN)
    except Exception:
        pass
    try:
        os.close(fd)
    except Exception:
        pass


def compute_kaufman_efficiency(
    buf: deque[tuple[int, float]] | None,
    *,
    min_points: int = 30,
) -> float | None:
    """Compute real-time Kaufman path efficiency |P_end - P_start| / sum(|dP|) over live 1s CFB ticks."""
    if not buf or len(buf) < min_points:
        return None
    pts = [px for _, px in buf]
    path = sum(abs(pts[i] - pts[i - 1]) for i in range(1, len(pts)))
    if path <= 1e-12:
        return 0.0
    return abs(pts[-1] - pts[0]) / path


def is_directional_regime_allowed(
    *,
    vol: float,
    kaufman_eff: float | None,
    asset: str = "BTC",
) -> bool:
    """Wave 10 Vector-1 Regime Gate for directional `tier2_5hz_snipe` (purges normal-vol chop bleed!).

    Empirical synthesis across 9 isolated windows:
      - storm (vol >= 1.80): +$26.82 / 10m (100% win) -> ALWAYS ALLOW
      - elevated (1.15 <= vol < 1.80): +$9.00 / 10m -> ALLOW when path efficiency >= 0.12 (or booting)
      - normal (vol < 1.15): -$2.89 / 10m -> BLOCK directional 5Hz snipes (structural arbs/TWAP/Range-MM stay 100% active!)
      - Equity indices (SPX/NDX): allow whenever equity vol >= 0.14.
    """
    if asset in ("SPX", "NDX"):
        return vol >= 0.14
    if vol < 1.15:
        return False
    # Wave 17/18 Regression Purge: NEVER let storm vol (>=1.80) or cold-start (None) bypass Kaufman chop filter!
    min_eff = 0.16 if vol >= 1.80 else 0.18
    if kaufman_eff is None or kaufman_eff < min_eff:
        return False
    return True


def is_macro_shock_buffer_window(now_ms: int) -> bool:
    """Wave 18 Vector-3: High-impact US macro (8:30 AM EST) & equity open (9:30 AM EST) 4-minute shock guard!

    Inside `13:28:30Z -> 13:32:30Z` (8:28:30-8:32:30 AM EST) and `14:29:00Z -> 14:32:00Z` (9:29-9:32 AM EST),
    widens passive MM cushions to >= +10c (panic-catcher mode) and cancels tight pre-shock resting quotes!
    """
    dt = datetime.fromtimestamp(now_ms / 1000.0, tz=timezone.utc)
    utc_hr = dt.hour + dt.minute / 60.0 + dt.second / 3600.0
    return (13.475 <= utc_hr <= 13.542) or (14.483 <= utc_hr <= 14.533)


def is_equity_open_panic_window(now_ms: int) -> bool:
    """Wave 25 Vector-1: 9:28:30-9:38:00 AM EST (`14:28:30Z-14:38:00Z`) US Equity Cash Open L2 panic-catcher window!"""
    dt = datetime.fromtimestamp(now_ms / 1000.0, tz=timezone.utc)
    utc_hr = dt.hour + dt.minute / 60.0 + dt.second / 3600.0
    return 14.475 <= utc_hr <= 14.633


def compute_breakout_pause_sides(
    twap_1s_buffers: dict[str, deque[tuple[int, float]]] | None,
    now_ms: int,
    *,
    threshold_bps: float = 35.0,
    lookback_ms: int = 90_000,
    drift_threshold_bps: float = 30.0,
    drift_lookback_ms: int = 300_000,
) -> dict[str, set[str]]:
    """Wave 22/26 Multi-Horizon 5Hz Breakout & Smooth-Drift Circuit-Breaker for passive crypto MM!

    Pauses counter-trend entry quotes across correlated crypto if EITHER:
      1. Fast vertical velocity spike: >= 35bp in <= 90s; OR
      2. Smooth directional drift (Wave 26 Vector 1): >= 45bp over <= 5m (stops steady -8bp/min slides
         from sweeping passive MM quotes in low/normal vol without ever tripping the 90s spike guard!).
    """
    if not twap_1s_buffers:
        return {}
    crypto_syms = ("BTC", "ETH", "SOL", "XRP", "DOGE")
    cutoff_fast = now_ms - lookback_ms
    cutoff_drift = now_ms - drift_lookback_ms
    paused: dict[str, set[str]] = {}
    btc_dirs: set[int] = set()
    for sym in crypto_syms:
        buf = twap_1s_buffers.get(sym)
        if not buf or len(buf) < 2:
            continue
        pts_fast = [px for ts, px in buf if ts >= cutoff_fast and px > 0]
        if len(pts_fast) >= 2:
            ret_fast = (pts_fast[-1] / pts_fast[0] - 1.0) * 10_000.0
            if ret_fast >= threshold_bps:
                paused.setdefault(sym, set()).add("sell_yes")
                if sym == "BTC":
                    btc_dirs.add(1)
            elif ret_fast <= -threshold_bps:
                paused.setdefault(sym, set()).add("buy_yes")
                if sym == "BTC":
                    btc_dirs.add(-1)
        pts_drift = [px for ts, px in buf if ts >= cutoff_drift and px > 0]
        if len(pts_drift) >= 20:
            ret_drift = (pts_drift[-1] / pts_drift[0] - 1.0) * 10_000.0
            if ret_drift >= drift_threshold_bps:
                paused.setdefault(sym, set()).add("sell_yes")
                if sym == "BTC":
                    btc_dirs.add(1)
            elif ret_drift <= -drift_threshold_bps:
                paused.setdefault(sym, set()).add("buy_yes")
                if sym == "BTC":
                    btc_dirs.add(-1)
    for d in btc_dirs:
        b_side = "sell_yes" if d > 0 else "buy_yes"
        for sym in crypto_syms:
            paused.setdefault(sym, set()).add(b_side)
    return paused


@dataclass
class FillMarkoutEntry:
    pillar: str
    venue: VenueKind
    instrument_id: str
    side: str  # "buy_yes" or "sell_yes"
    entry_px: float
    qty: float
    filled_mono: float
    scored_60s: bool = False
    scored_180s: bool = False


class PillarScorecard:
    """Wave 20 Vector-1: Real-Time Per-Pillar Markout Attribution & Autonomous Circuit-Breaker!

    Tracks every actual fill (from synced position deltas) attributed to the exact entry pillar,
    scores rolling +60s & +180s markout edge (cents/contract & USD) against live book mid, and:
      - AUTONOMOUSLY PAUSES any quoting/directional pillar for 15m if >=5 markouts average <= -1.5c/contract AND total <= -$1.50!
      - NEVER pauses Tier-0 risk-reduction/exit pillars or pure Tier-1 structural arbs!
      - Grants up to 1.30x sizing multiplier on proven >= +2.0c/contract positive-markout pillars!
    """

    THROTTLEABLE_PILLARS = frozenset({
        "tier1_pmus_kalshi_mm",
        "tier1_pmus_kalshi_mm_l2",
        "tier1_same_expiry_convergence_mm",
        "tier1_pmus_kalshi_dislocation_snipe",
        "tier1_pmus_5m_mm",
        "tier1_ladder_interp_mm",
        "tier1_replication_range_mm",
        "tier2_5hz_snipe",
        "tier2_spring_coil_wing",
    })

    def __init__(self, *, max_history_per_pillar: int = 30) -> None:
        self._max_hist = max_history_per_pillar
        self._last_sub: dict[tuple[VenueKind, str, str], tuple[str, float, float]] = {}
        self._pending: list[FillMarkoutEntry] = []
        self._markouts: dict[str, deque[tuple[float, float]]] = {}  # pillar -> deque[(cents_per_contract, usd_pnl)]
        self._fills_count: dict[str, int] = {}
        self._paused_until: dict[str, float] = {}

    def record_submission(
        self,
        *,
        pillar: str,
        venue: VenueKind,
        instrument_id: str,
        side: str,
        limit_price: float,
        now_mono: float,
    ) -> None:
        self._last_sub[(venue, instrument_id, side)] = (pillar, float(limit_price), float(now_mono))

    def on_position_delta(
        self,
        *,
        venue: VenueKind,
        instrument_id: str,
        prev_qty: float,
        new_qty: float,
        live_mid: float | None,
        now_mono: float,
    ) -> None:
        dq = new_qty - prev_qty
        if abs(dq) < 0.99:
            return
        # Only attribute entry-increasing or position-flip fills (not pure closing exits)
        is_increasing = (prev_qty >= 0 and dq > 0) or (prev_qty <= 0 and dq < 0) or (prev_qty * new_qty < 0)
        if not is_increasing:
            return
        side = "buy_yes" if dq > 0 else "sell_yes"
        rec = self._last_sub.get((venue, instrument_id, side))
        if rec is None or (now_mono - rec[2]) > 300.0:
            return
        pillar, entry_px, _ = rec
        px = entry_px if 0.01 <= entry_px <= 0.99 else (live_mid if live_mid is not None else 0.50)
        self._fills_count[pillar] = self._fills_count.get(pillar, 0) + 1
        self._pending.append(
            FillMarkoutEntry(
                pillar=pillar,
                venue=venue,
                instrument_id=instrument_id,
                side=side,
                entry_px=px,
                qty=abs(dq),
                filled_mono=now_mono,
            )
        )
        if len(self._pending) > 200:
            self._pending = self._pending[-200:]

    def evaluate_markouts(
        self,
        contracts: dict[tuple[VenueKind, str], TrackedContract],
        now_mono: float,
    ) -> None:
        keep: list[FillMarkoutEntry] = []
        for entry in self._pending:
            age = now_mono - entry.filled_mono
            # Wave 25 Sleep-Gap Protection: NEVER score a 3-hour-old pre-sleep fill against post-wake prices!
            if age > 360.0 or (age > 240.0 and entry.scored_180s):
                continue
            tc = contracts.get((entry.venue, entry.instrument_id))
            mid: float | None = None
            if tc is not None and tc.book is not None and tc.book.best_bid is not None and tc.book.best_ask is not None:
                mid = float((tc.book.best_bid + tc.book.best_ask) / 2)
            if mid is not None:
                sign = 1.0 if entry.side == "buy_yes" else -1.0
                if not entry.scored_60s and 60.0 <= age <= 150.0:
                    entry.scored_60s = True
                    diff_c = sign * (mid - entry.entry_px) * 100.0
                    usd = sign * (mid - entry.entry_px) * entry.qty
                    self._record_score(entry.pillar, diff_c, usd, now_mono)
                if not entry.scored_180s and 180.0 <= age <= 300.0:
                    entry.scored_180s = True
                    diff_c = sign * (mid - entry.entry_px) * 100.0
                    usd = sign * (mid - entry.entry_px) * entry.qty
                    self._record_score(entry.pillar, diff_c, usd, now_mono)
            if not entry.scored_180s and age <= 300.0:
                keep.append(entry)
        self._pending = keep

    def _record_score(self, pillar: str, cents: float, usd: float, now_mono: float) -> None:
        dq = self._markouts.setdefault(pillar, deque(maxlen=self._max_hist))
        dq.append((cents, usd))
        if pillar in self.THROTTLEABLE_PILLARS:
            n = len(dq)
            if n >= 4:
                mean_c = sum(x[0] for x in dq) / n
                tot_usd = sum(x[1] for x in dq)
                # Wave 22 Fast Circuit-Breaker: trips at 4 markouts if severe (<= -2.0c & <= -$2.00) or 5 markouts (<= -1.5c & <= -$1.50)!
                if (n >= 5 and mean_c <= -1.5 and tot_usd <= -1.50) or (mean_c <= -2.0 and tot_usd <= -2.00):
                    self._paused_until[pillar] = max(self._paused_until.get(pillar, 0.0), now_mono + 900.0)

    def is_pillar_allowed(self, pillar: str, now_mono: float) -> bool:
        if pillar not in self.THROTTLEABLE_PILLARS:
            return True
        return now_mono >= self._paused_until.get(pillar, 0.0)

    def size_multiplier(self, pillar: str, now_mono: float) -> float:
        if not self.is_pillar_allowed(pillar, now_mono):
            return 0.0
        dq = self._markouts.get(pillar)
        if not dq or len(dq) < 5:
            return 1.0
        mean_c = sum(x[0] for x in dq) / len(dq)
        if mean_c >= 2.0:
            return 1.30
        if mean_c < -0.5:
            return 0.70
        return 1.0

    def snapshot(self, now_mono: float) -> dict[str, Any]:
        out: dict[str, Any] = {}
        all_p = sorted(set(self._fills_count) | set(self._markouts) | set(self._paused_until))
        for p in all_p:
            dq = self._markouts.get(p) or deque()
            n_sc = len(dq)
            mean_c = round(sum(x[0] for x in dq) / n_sc, 2) if n_sc else 0.0
            tot_u = round(sum(x[1] for x in dq), 2) if n_sc else 0.0
            win_r = round(sum(1 for x in dq if x[0] > 0) / n_sc, 3) if n_sc else 0.0
            p_rem = max(0, int(self._paused_until.get(p, 0.0) - now_mono))
            out[p] = {
                "fills": self._fills_count.get(p, 0),
                "scored": n_sc,
                "mean_markout_c": mean_c,
                "total_markout_usd": tot_u,
                "win_rate": win_r,
                "size_mult": self.size_multiplier(p, now_mono),
                "paused_sec_left": p_rem,
            }
        return out


def is_catalyst_spring_coil_window(utc_hr: float, opra_stress: float, *, asset: str | None = None) -> bool:
    """Wave 10/16 Pre-Catalyst Vol-Breakout Window: 8:30 AM EST macro, 9:30 AM equity open (equities), or asset-class OPRA tail stress."""
    if asset is None or asset in ("SPX", "NDX"):
        return (
            (13.36 <= utc_hr <= 13.64)  # 8:22 - 8:38 AM EST (8:30 AM Macro Print)
            or (14.36 <= utc_hr <= 14.70)  # 9:22 - 9:42 AM EST (9:30 AM US Equity Cash Open!)
            or opra_stress >= 1.25  # Live SPY/QQQ OPRA tail stress!
        )
    return (
        (13.42 <= utc_hr <= 13.60)  # 8:25 - 8:36 AM EST (direct 8:30 AM macro shock only for crypto!)
        or opra_stress >= 1.25  # Live IBIT crypto OPRA tail stress ONLY (never SPY/QQQ equity leak!)
    )


def _fetch_yahoo_index_spot(symbol: str, *, timeout: float = 5.0) -> float | None:
    """Read-only live US equity index / futures spot via Yahoo chart API (no key required)."""
    try:
        r = httpx.get(
            f"https://query1.finance.yahoo.com/v8/finance/chart/{symbol}",
            params={"interval": "1m", "range": "1d"},
            headers={"User-Agent": "Mozilla/5.0"},
            timeout=timeout,
        )
        if r.status_code != 200:
            return None
        res = (r.json().get("chart") or {}).get("result") or []
        if not res:
            return None
        meta = res[0].get("meta") or {}
        px = meta.get("regularMarketPrice") or meta.get("chartPreviousClose")
        return float(px) if px is not None and float(px) > 0 else None
    except Exception:
        return None


def compute_cross_asset_lead_lag_spot(
    asset: str,
    spot: float,
    impulse_buffers: dict[str, deque[tuple[float, float]]] | None,
    *,
    now_mono: float,
    lookback_sec: float = 4.0,
) -> float:
    """Apply conservative BTC->Alt 5Hz lead-lag spot projection when BTC fires a >=12bp 4s impulse."""
    if not impulse_buffers or asset not in ALT_BTC_BETAS or spot <= 0:
        return spot
    btc_buf = impulse_buffers.get("BTC")
    alt_buf = impulse_buffers.get(asset)
    if not btc_buf or not alt_buf:
        return spot
    cutoff = now_mono - lookback_sec
    btc_ref = next((px for ts, px in btc_buf if ts >= cutoff), None)
    alt_ref = next((px for ts, px in alt_buf if ts >= cutoff), None)
    if not btc_ref or not alt_ref or btc_ref <= 0 or alt_ref <= 0:
        return spot
    btc_now = btc_buf[-1][1]
    btc_ret = (btc_now - btc_ref) / btc_ref
    if abs(btc_ret) < 0.0012:  # Trigger only on sharp >=12bp 4-second BTC impulses!
        return spot
    alt_ret = (spot - alt_ref) / alt_ref
    residual = ALT_BTC_BETAS[asset] * btc_ret - alt_ret
    # Only project when the alt is genuinely lagging in the SAME direction as BTC!
    if residual * btc_ret <= 0:
        return spot
    adj = max(-0.0030, min(0.0030, 0.45 * residual))
    return spot * (1.0 + adj)


def _parse_filled_qty_strict(
    venue: VenueKind,
    body: dict[str, Any] | None,
    requested_qty: Fraction,
) -> tuple[Fraction | None, bool]:
    """Wave 29/31B-hotfix: Three-state strict filled-quantity parser (`(filled_qty_or_None, is_terminal)`).

    Strictly separates **confirmed zero (`(Fraction(0), True)`)** from **unknown / ack-only (`(None, False)`)**!
    Prevents BOTH failure modes:
      - Leg 1 unknown -> NEVER fires Leg 2 on an unconfirmed Leg-1 ack.
      - Leg 2 unknown -> NEVER unwinds a completed hedge via residual recovery!
    """
    if not isinstance(body, dict):
        return None, False
    containers: list[dict[str, Any]] = [body]
    ord_sub = body.get("order")
    if isinstance(ord_sub, dict):
        containers.append(ord_sub)
    if venue is VenueKind.KALSHI:
        filled_val: Fraction | None = None
        is_term = False
        for obj in containers:
            st = str(obj.get("status") or "").lower()
            if st in ("executed", "canceled", "cancelled", "filled"):
                is_term = True
            rem_c = _frac(obj.get("remaining_count"))
            if rem_c is not None and rem_c <= 0:
                is_term = True
            if filled_val is None:
                for k in ("fill_count", "filled_count", "fill_count_fp", "filled_count_fp"):
                    fc = _frac(obj.get(k))
                    if fc is not None:
                        filled_val = max(Fraction(0), min(requested_qty, fc))
                        break
            if filled_val is None:
                init_c = _frac(obj.get("initial_count"))
                if init_c is not None and rem_c is not None:
                    filled_val = max(Fraction(0), min(requested_qty, init_c - rem_c))
        return filled_val, (is_term if filled_val is not None else False)

    # PMUS (`GET /v1/order/{id}` returns `order.cumQuantity`, `order.leavesQuantity`, `order.state`)
    filled_val = None
    is_term = False
    for obj in containers:
        st = str(obj.get("state") or obj.get("status") or "").upper()
        if any(tok in st for tok in ("FILLED", "EXPIRED", "CANCELED", "CANCELLED", "REJECTED")):
            is_term = True
        leaves_q = _frac(
            obj.get("leavesQuantity")
            if obj.get("leavesQuantity") is not None
            else (obj.get("leavesQty") if obj.get("leavesQty") is not None else obj.get("remainingQty"))
        )
        if leaves_q is not None and leaves_q <= 0:
            is_term = True
        if filled_val is None:
            for k in ("cumQuantity", "filledQty", "filledQuantity", "executedQuantity", "fillQty"):
                val = _frac(obj.get(k))
                if val is not None:
                    filled_val = max(Fraction(0), min(requested_qty, val))
                    break
        if filled_val is None:
            orig_q = _frac(obj.get("quantity") if obj.get("quantity") is not None else obj.get("origQty"))
            if orig_q is not None and leaves_q is not None:
                filled_val = max(Fraction(0), min(requested_qty, orig_q - leaves_q))
    return filled_val, (is_term if filled_val is not None else False)


def _extract_filled_qty(venue: VenueKind, body: dict[str, Any], requested_qty: Fraction) -> Fraction:
    """Backwards-compatible fail-closed filled quantity helper (returns `0` whenever unknown)."""
    qty, _ = _parse_filled_qty_strict(venue, body, requested_qty)
    return qty if qty is not None else Fraction(0)


def should_submit_xarb_residual_recovery(
    leg1_filled: Fraction | None,
    leg1_confirmed: bool,
    leg2_filled: Fraction | None,
    leg2_confirmed: bool,
) -> Fraction:
    """Wave 31B-hotfix Fail-Closed Residual Gate: return exact recovery qty ONLY when BOTH legs have
    exchange-confirmed terminal fills! If Leg 2 is unknown/unconfirmed, returns `0` so recovery can
    NEVER accidentally unwind a completed hedge!
    """
    if not (leg1_confirmed and leg2_confirmed):
        return Fraction(0)
    if leg1_filled is None or leg2_filled is None:
        return Fraction(0)
    diff = leg1_filled - leg2_filled
    return diff if diff >= 1 else Fraction(0)


def _effective_above_threshold(c: TrackedContract) -> float:
    """Wave 29 P0 #1: Exact `>=` settlement threshold accounting for Kalshi strict-`>` `.99`/`.9999` strikes!"""
    if c.price_terms is not None and c.price_terms.lower is not None:
        val = float(c.price_terms.lower)
        if not c.price_terms.lower_inclusive:
            step = 0.0001 if val < 10.0 else 0.01
            return round(val + step, 6)
        return val
    val = float(c.strike)
    if c.venue is VenueKind.KALSHI and c.horizon_tag == "1h":
        step = 0.0001 if val < 10.0 else 0.01
        frac_part = abs(val - round(val))
        if abs(frac_part - step) <= step * 0.25 and val < round(val):
            return round(val + step, 6)
    return val


def _norm_cdf(x: float) -> float:
    return 0.5 * (1.0 + math.erf(x / math.sqrt(2.0)))


def asian_twap_binary_fair_prob(
    *,
    strike: float,
    spot: float,
    sigma_ann: float,
    secs_left: float,
    observed_final_60s: list[float] | None = None,
    vol_haircut: float = 0.88,
) -> tuple[float, dict[str, Any]]:
    """Exact binary fair probability `P(avg_60s >= strike)` for 60s-TWAP CF Benchmarks contracts.

    Outside the final 60s: lognormal digital probability evaluated at the TWAP midpoint `secs_left - 30`.
    Inside the final 60s (`secs_left <= 60`): exact partial-TWAP Asian Brownian-bridge model combining
    the `k` locked 1-second ticks with remaining `r = 60 - k` seconds whose average variance shrinks
    by `(r / 60)^2 * (r / 3)`.
    """
    if strike <= 0 or spot <= 0:
        return 0.5, {"mode": "invalid"}
    sig = max(0.18, sigma_ann * vol_haircut)

    if secs_left <= 0.5:
        if observed_final_60s:
            avg_f = sum(observed_final_60s) / len(observed_final_60s)
            return (1.0 if avg_f >= strike else 0.0), {"mode": "settled", "twap_est": round(avg_f, 4), "locked_s": len(observed_final_60s)}
        return (1.0 if spot >= strike else 0.0), {"mode": "settled", "twap_est": spot, "locked_s": 0}

    # Final 60-second Asian TWAP lock-in regime!
    if secs_left <= 60.0 and observed_final_60s:
        elapsed_s = max(0.0, 60.0 - secs_left)
        k = min(59, len(observed_final_60s))
        missing_s = max(0, int(elapsed_s) - k)
        r = max(0.5, min(60.0 - k, secs_left))
        obs_sum = sum(observed_final_60s[-k:])
        # Expected final 60-second average using locked ticks + current spot over remaining seconds
        mu_twap = (obs_sum + r * spot) / (k + r)
        # Exact Brownian-bridge TWAP std over remaining `r` seconds: (r / (k + r)) * S * sig * sqrt(r / (3 * Year))
        sigma_1s = sig / math.sqrt(SECONDS_PER_YEAR)
        std_twap = (r / (k + r)) * spot * sigma_1s * math.sqrt(r / 3.0)
        # Wave 30 Fail-Closed Gap Uncertainty: any missing seconds inside [expiry-60s, now] widen std in quadrature
        # so dropped ticks NEVER artificially inflate |z|!
        if missing_s > 0:
            missing_std = (missing_s / 60.0) * spot * sigma_1s * math.sqrt(max(1.0, elapsed_s / 3.0))
            std_twap = math.hypot(std_twap, missing_std)
        z = (mu_twap - strike) / max(1e-9, std_twap)
        p = max(0.0001, min(0.9999, _norm_cdf(z)))
        return p, {
            "mode": "twap_final_60s",
            "locked_s": k,
            "missing_s": missing_s,
            "elapsed_s": round(elapsed_s, 1),
            "rem_s": round(r, 1),
            "twap_est": round(mu_twap, 4),
            "twap_std": round(std_twap, 4),
            "z": round(z, 2),
        }

    # Pre-final-minute lognormal digital (evaluated at TWAP midpoint `secs_left - 30s`)
    eff_secs = max(5.0, secs_left - 30.0)
    tau_y = eff_secs / SECONDS_PER_YEAR
    vol_rt = sig * math.sqrt(tau_y)
    d2 = (math.log(spot / strike) - 0.5 * sig * sig * tau_y) / max(1e-9, vol_rt)
    p = max(0.001, min(0.999, _norm_cdf(d2)))
    return p, {"mode": "bs_twap", "eff_secs": round(eff_secs, 1), "z": round(d2, 2)}


@dataclass
class TrackedContract:
    """One live short-horizon binary contract tracked in RAM over persistent WebSockets."""

    venue: VenueKind
    instrument_id: str
    event_id: str
    asset: str  # "BTC" | "ETH" | "SOL" | "SPX"
    horizon_tag: str  # "5m" | "15m" | "1h"
    strike: float
    expiry_ms: int
    fee_coeff: Fraction
    exchange_index: int = 0
    contract_kind: str = "above"  # "above" | "range"
    cap_strike: float | None = None
    price_terms: AssetPriceTerms | None = None
    book: LiveBookSnapshot | None = None
    last_book_mono: float = 0.0
    # Live market-anchored reference for model-free 5Hz Delta-Impulse latency sniping!
    anchor_mid: float | None = None
    anchor_spot: float | None = None
    anchor_mono: float = 0.0


def digital_delta_per_dollar(
    *,
    strike: float,
    spot: float,
    sigma_ann: float,
    secs_left: float,
) -> float:
    """Exact Black-Scholes binary digital delta `dP/dS` (probability points per $1 spot move)."""
    if strike <= 0 or spot <= 0 or secs_left <= 5.0:
        return 0.0
    eff_s = max(10.0, secs_left - 30.0)
    tau_y = eff_s / SECONDS_PER_YEAR
    sig = max(0.25, sigma_ann)
    vol_rt = sig * math.sqrt(tau_y)
    d2 = (math.log(spot / strike) - 0.5 * sig * sig * tau_y) / max(1e-9, vol_rt)
    pdf = math.exp(-0.5 * d2 * d2) / math.sqrt(2.0 * math.pi)
    return pdf / max(1e-9, spot * vol_rt)


@dataclass(frozen=True, slots=True)
class FastSignal:
    """Sub-second executable opportunity emitted by the in-memory hot evaluator."""

    pillar: str  # "tier1_xvenue_arb" | "tier1_twap_60s" | "tier2_5hz_snipe" | "tier2_maker_mm"
    tier: int
    venue: VenueKind
    instrument_id: str
    event_id: str
    description: str
    hours_to_expiry: float
    capital_usd: float
    velocity_score: float
    orders: tuple[LiveOrderRequest, ...]
    metadata: dict[str, Any] = field(default_factory=dict)


def compute_venue_rebalance_status(
    bals: dict[VenueKind, Fraction],
    free_cash: dict[VenueKind, Fraction] | None,
    kalshi_shards: dict[int, Fraction] | None,
    *,
    rebalance_arbs_sent: int = 0,
) -> dict[str, Any]:
    """Wave 28 Item-1: Two-Venue Capital Allocation & Rebalance Telemetry (PMUS vs Kalshi)."""
    pmus_eq = float(bals.get(VenueKind.PMUS, Fraction(0)))
    kal_eq = float(bals.get(VenueKind.KALSHI, Fraction(0)))
    active_tot = max(0.01, pmus_eq + kal_eq)
    pmus_pct = round(pmus_eq / active_tot * 100.0, 1)
    kal_pct = round(kal_eq / active_tot * 100.0, 1)
    target_kal = round(active_tot * 0.40, 2)
    rec_xfer = round(max(0.0, target_kal - kal_eq), 2)
    s0 = float((kalshi_shards or {}).get(0, Fraction(0)))
    s2 = float((kalshi_shards or {}).get(2, Fraction(0)))
    if kal_pct < 20.0:
        status = "SEVERE_KALSHI_UNDERWEIGHT"
    elif kal_pct < 35.0:
        status = "KALSHI_UNDERWEIGHT"
    elif pmus_pct < 25.0:
        status = "PMUS_UNDERWEIGHT"
    else:
        status = "BALANCED"
    return {
        "status": status,
        "pmus_share_pct": pmus_pct,
        "kalshi_share_pct": kal_pct,
        "target_kalshi_usd": target_kal,
        "recommended_transfer_to_kalshi_usd": rec_xfer,
        "kalshi_s0_free_usd": round(s0, 2),
        "kalshi_s2_free_usd": round(s2, 2),
        "kalshi_range_mm_unlocked": s2 >= 18.0,
        "rebalance_arbs_sent": int(rebalance_arbs_sent),
    }


def compute_leg2_hedge_limit_price(
    leg2: LiveOrderRequest,
    *,
    net_edge: float,
    min_lock_floor: float = 0.005,
    max_extra_cents: int = 3,
) -> Fraction:
    """Wave 31A Adaptive Leg-2 Slippage Headroom: widen Leg-2 IOC limit up to `max_extra_cents`
    only while preserving at least `min_lock_floor` (+0.5c) guaranteed risk-free arb profit!
    """
    extra_cents = min(max_extra_cents, max(0, int((net_edge - min_lock_floor) * 100.0 + 1e-9)))
    if extra_cents <= 0:
        return leg2.limit_price
    if leg2.side == "buy_yes":
        return min(Fraction(98, 100), leg2.limit_price + Fraction(extra_cents, 100))
    if leg2.side == "sell_yes":
        return max(Fraction(2, 100), leg2.limit_price - Fraction(extra_cents, 100))
    return leg2.limit_price


def build_xarb_residual_recovery_order(
    leg1: LiveOrderRequest,
    *,
    residual_qty: Fraction,
    book: LiveBookSnapshot | None,
) -> LiveOrderRequest | None:
    """Wave 31A Instant 0%-Fee Leg-1 Residual Recovery Order when Leg 1 fills and Leg 2 misses (`residual_qty >= 1`).

    Posts a strictly passive (non-crossing, reduce-only, 0%-fee maker) exit on `leg1.venue` at scratch+1c
    (or best non-crossing resting level) so unhedged 1-leg exposure is immediately worked off with zero taker fees.
    """
    if residual_qty < 1:
        return None
    bb = book.best_bid if (book is not None and book.best_bid is not None) else None
    ba = book.best_ask if (book is not None and book.best_ask is not None) else None
    if leg1.side == "buy_yes":
        px = leg1.limit_price + Fraction(1, 100)
        if bb is not None:
            px = max(px, bb + Fraction(1, 100))
        if ba is not None and bb is not None and ba <= px and ba > bb:
            px = ba
        px = max(Fraction(2, 100), min(Fraction(98, 100), px))
        exit_side = "sell_yes"
    elif leg1.side == "sell_yes":
        px = leg1.limit_price - Fraction(1, 100)
        if ba is not None:
            px = min(px, ba - Fraction(1, 100))
        if bb is not None and ba is not None and bb >= px and bb < ba:
            px = bb
        px = max(Fraction(2, 100), min(Fraction(98, 100), px))
        exit_side = "buy_yes"
    else:
        return None
    return LiveOrderRequest(
        venue=leg1.venue,
        instrument_id=leg1.instrument_id,
        side=exit_side,
        quantity=residual_qty,
        limit_price=px,
        time_in_force="gtc",
        post_only=(leg1.venue is VenueKind.KALSHI),
        strategy_tag="tier0_xarb_residual_recovery",
        exchange_index=leg1.exchange_index,
        reduce_only=True,
    )


def detect_cross_venue_exact_arb(
    contracts: list[TrackedContract],
    *,
    free_cash: dict[VenueKind, Fraction],
    now_ms: int,
    max_trade_frac: float = 0.20,
    min_net_profit_cents: float = 2.2,
    venue_equity: dict[VenueKind, Fraction] | None = None,
    live_spots: dict[str, float] | None = None,
    live_vols: dict[str, float] | None = None,
) -> list[FastSignal]:
    """Find exact risk-free PMUS ↔ Kalshi pairs on identical `(asset, expiry_ms, strike)` ABOVE/UPDOWN contracts!

    HARD INVARIANT (Wave 11B): Strictly requires `contract_kind == "above"`, `cap_strike is None`, and
    `price_terms.upper is None` on BOTH legs so a Kalshi `Range[K1, K2)` contract is NEVER paired with a
    PMUS `Above(K1)` contract!
    Wave 31A Exact Positive-Drift & Bottleneck-Aware Skew:
      - Replaces naive `c_K >= 0.65` with exact expected cash migration `E[ΔCash_venue] = p_fair_leg - c_fee_leg > 0`
        (guaranteed strictly positive expected cash flow into the underweight venue!).
      - Ranks competing arbs by bottleneck-dollar return `net_edge / c_bottleneck` when one venue is scarce (<30%).
      - Enforces an anti-starvation per-event scarce-venue stake cap (`<= 25%` when cash >= $15, `<= 45%` on cheap
        `<50c` legs when micro `<$15`) so high-ROI cheap legs can scale volume without single-event wipeouts!
    """
    pmus_list = [
        c
        for c in contracts
        if c.venue is VenueKind.PMUS
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and c.book is not None
        and c.expiry_ms > now_ms + 15_000
    ]
    kalshi_list = [
        c
        for c in contracts
        if c.venue is VenueKind.KALSHI
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and c.book is not None
        and c.expiry_ms > now_ms + 15_000
    ]
    signals: list[FastSignal] = []

    min_edge = min_net_profit_cents / 100.0
    pmus_cash = float(free_cash.get(VenueKind.PMUS, Fraction(0)))
    kalshi_cash = float(free_cash.get(VenueKind.KALSHI, Fraction(0)))
    if pmus_cash < 1.25 or kalshi_cash < 1.25:
        return []

    ve = venue_equity or {}
    p_eq = float(ve.get(VenueKind.PMUS, Fraction(0))) or pmus_cash
    k_eq = float(ve.get(VenueKind.KALSHI, Fraction(0))) or kalshi_cash
    k_underweight = k_eq < p_eq * 0.30
    p_underweight = p_eq < k_eq * 0.30

    for pc in pmus_list:
        pb = pc.book
        if pb is None:
            continue
        for kc in kalshi_list:
            kb = kc.book
            if kb is None:
                continue
            if pc.asset != kc.asset:
                continue
            if abs(pc.expiry_ms - kc.expiry_ms) > 3_000:
                continue
            if pc.strike <= 0 or kc.strike <= 0:
                continue
            # Wave 29 P0 #1: Exact directional no-arb threshold verification!
            # Buy YES(K_yes) + Buy NO(K_no) has payoff floor >= $1.00 across ALL settlements S iff K_yes <= K_no!
            # Eliminates Codex's 53,005 vs 53,000 counterexample (which pays $0 at 53,002!).
            k_p_eff = _effective_above_threshold(pc)
            k_k_eff = _effective_above_threshold(kc)
            if abs(k_p_eff - k_k_eff) / max(1.0, min(k_p_eff, k_k_eff)) > 0.005:
                continue

            secs_left = max(15.0, (pc.expiry_ms - now_ms) / 1000.0)
            hrs = max(0.01, secs_left / 3600.0)

            # Wave 31A True Fair Probability `p_fair_yes` for Exact Expected Cash Drift `E[ΔCash_V] = p_leg - c_leg`!
            p_mids: list[float] = []
            if pb.best_bid is not None and pb.best_ask is not None:
                p_mids.append(float((pb.best_bid + pb.best_ask) / 2))
            if kb.best_bid is not None and kb.best_ask is not None:
                p_mids.append(float((kb.best_bid + kb.best_ask) / 2))
            p_mid_cons = (sum(p_mids) / len(p_mids)) if p_mids else 0.5
            sp_live = (live_spots or {}).get(pc.asset)
            vl_live = (live_vols or {}).get(pc.asset)
            if sp_live and sp_live > 0 and vl_live and vl_live > 0:
                p_mod_yes, _ = asian_twap_binary_fair_prob(
                    strike=0.5 * (k_p_eff + k_k_eff),
                    spot=sp_live,
                    sigma_ann=vl_live,
                    secs_left=secs_left,
                    observed_final_60s=None,
                    vol_haircut=0.92,
                )
                p_fair_yes = 0.65 * p_mod_yes + 0.35 * p_mid_cons
            else:
                p_fair_yes = p_mid_cons

            # Direction A: BUY YES on PMUS (K_p) + BUY NO on Kalshi (K_k) -> guaranteed >= $1.00 IFF k_p_eff <= k_k_eff!
            if (
                k_p_eff <= k_k_eff + 1e-9
                and pb.fee_adjusted_ladder.asks and pb.best_ask is not None
                and kb.fee_adjusted_ladder.bids and kb.best_bid is not None
            ):
                p_yes_cost = float(pb.fee_adjusted_ladder.asks[0].price)
                k_no_cost = 1.0 - float(kb.fee_adjusted_ladder.bids[0].price)
                total_cost = p_yes_cost + k_no_cost
                net_edge = 1.0 - total_cost
                # Wave 31A: Strictly positive expected cash drift into underweight venue (`E[ΔCash_V] = p_leg - c_leg >= +0.5c`)!
                k_leg_drift = (1.0 - p_fair_yes) - k_no_cost
                p_leg_drift = p_fair_yes - p_yes_cost
                rebal_to: str | None = None
                rebal_drift = 0.0
                if k_underweight and k_leg_drift >= 0.005:
                    rebal_to = "kalshi"
                    rebal_drift = k_leg_drift
                elif p_underweight and p_leg_drift >= 0.005:
                    rebal_to = "pmus"
                    rebal_drift = p_leg_drift
                eff_min_edge = min(min_edge, 0.016) if rebal_to else min_edge
                if net_edge >= eff_min_edge:
                    avail = min(float(pb.raw_ladder.asks[0].quantity), float(kb.raw_ladder.bids[0].quantity))
                    p_raw_c = float(pb.best_ask)
                    k_raw_c = 1.0 - float(kb.best_bid)
                    p_frac = (0.85 if p_raw_c >= 0.50 else 0.45) if pmus_cash < 15.0 else (min(max_trade_frac, 0.25) if p_underweight else max_trade_frac)
                    k_frac = (0.85 if k_raw_c >= 0.50 else 0.45) if kalshi_cash < 15.0 else (min(max_trade_frac, 0.25) if k_underweight else max_trade_frac)
                    max_q_p = (pmus_cash * p_frac) / max(0.02, p_raw_c)
                    max_q_k = (kalshi_cash * k_frac) / max(0.02, k_raw_c)
                    qty_n = int(min(avail, max_q_p, max_q_k))
                    if qty_n >= 2 and qty_n * p_raw_c >= 1.05 and qty_n * k_raw_c >= 1.05:
                        qty = Fraction(qty_n)
                        cap = qty_n * total_cost
                        leg_p = LiveOrderRequest(
                            venue=VenueKind.PMUS,
                            instrument_id=pc.instrument_id,
                            side="buy_yes",
                            quantity=qty,
                            limit_price=pb.best_ask,
                            time_in_force="ioc",
                            strategy_tag="tier1_xvenue_arb",
                        )
                        leg_k = LiveOrderRequest(
                            venue=VenueKind.KALSHI,
                            instrument_id=kc.instrument_id,
                            side="sell_yes",
                            quantity=qty,
                            limit_price=kb.best_bid,
                            time_in_force="ioc",
                            strategy_tag="tier1_xvenue_arb",
                            exchange_index=kc.exchange_index,
                        )
                        # Wave 26 Atomic Legging: ALWAYS execute Kalshi FIRST (fast 1c book + synchronous exact fill_count -> zero unhedged PMUS skew!)
                        legs = (leg_k, leg_p)
                        bottleneck_c = k_no_cost if k_underweight else (p_yes_cost if p_underweight else total_cost)
                        bottleneck_roi = net_edge / max(0.05, bottleneck_c)
                        b_bonus = (min(300.0, bottleneck_roi * 1200.0) / max(0.15, hrs)) if (k_underweight or p_underweight) else 0.0
                        vel = (qty_n * net_edge) / (max(0.1, cap) * hrs) + b_bonus + (2400.0 if rebal_to else 2000.0)
                        rb_tag = f" [REBAL->{rebal_to.upper()} +{rebal_drift*100:.1f}c]" if rebal_to else ""
                        signals.append(
                            FastSignal(
                                pillar="tier1_xvenue_arb",
                                tier=1,
                                venue=legs[0].venue,
                                instrument_id=f"{pc.asset}-{pc.horizon_tag}-xarb",
                                event_id=pc.event_id,
                                description=f"EXACT X-ARB{rb_tag}: Buy PMUS YES@{p_raw_c:.2f} + Kalshi NO@{k_raw_c:.2f} = ${total_cost:.3f} (+{net_edge*100:.1f}c risk-free!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=vel,
                                orders=legs,
                                metadata={
                                    "net_edge": round(net_edge, 4),
                                    "qty": qty_n,
                                    "rebalance_to": rebal_to or "",
                                    "expected_drift_per_ct": round(rebal_drift, 4),
                                    "bottleneck_roi": round(bottleneck_roi, 4),
                                    "p_fair_yes": round(p_fair_yes, 4),
                                },
                            )
                        )

            # Direction B: BUY YES on Kalshi (K_k) + BUY NO on PMUS (K_p) -> guaranteed >= $1.00 IFF k_k_eff <= k_p_eff!
            if (
                k_k_eff <= k_p_eff + 1e-9
                and kb.fee_adjusted_ladder.asks and kb.best_ask is not None
                and pb.fee_adjusted_ladder.bids and pb.best_bid is not None
            ):
                k_yes_cost = float(kb.fee_adjusted_ladder.asks[0].price)
                p_no_cost = 1.0 - float(pb.fee_adjusted_ladder.bids[0].price)
                total_cost = k_yes_cost + p_no_cost
                net_edge = 1.0 - total_cost
                k_leg_drift = p_fair_yes - k_yes_cost
                p_leg_drift = (1.0 - p_fair_yes) - p_no_cost
                rebal_to = None
                rebal_drift = 0.0
                if k_underweight and k_leg_drift >= 0.005:
                    rebal_to = "kalshi"
                    rebal_drift = k_leg_drift
                elif p_underweight and p_leg_drift >= 0.005:
                    rebal_to = "pmus"
                    rebal_drift = p_leg_drift
                eff_min_edge = min(min_edge, 0.016) if rebal_to else min_edge
                if net_edge >= eff_min_edge:
                    avail = min(float(kb.raw_ladder.asks[0].quantity), float(pb.raw_ladder.bids[0].quantity))
                    k_raw_c = float(kb.best_ask)
                    p_raw_c = 1.0 - float(pb.best_bid)
                    k_frac = (0.85 if k_raw_c >= 0.50 else 0.45) if kalshi_cash < 15.0 else (min(max_trade_frac, 0.25) if k_underweight else max_trade_frac)
                    p_frac = (0.85 if p_raw_c >= 0.50 else 0.45) if pmus_cash < 15.0 else (min(max_trade_frac, 0.25) if p_underweight else max_trade_frac)
                    max_q_k = (kalshi_cash * k_frac) / max(0.02, k_raw_c)
                    max_q_p = (pmus_cash * p_frac) / max(0.02, p_raw_c)
                    qty_n = int(min(avail, max_q_k, max_q_p))
                    if qty_n >= 2 and qty_n * k_raw_c >= 1.05 and qty_n * p_raw_c >= 1.05:
                        qty = Fraction(qty_n)
                        cap = qty_n * total_cost
                        leg_k = LiveOrderRequest(
                            venue=VenueKind.KALSHI,
                            instrument_id=kc.instrument_id,
                            side="buy_yes",
                            quantity=qty,
                            limit_price=kb.best_ask,
                            time_in_force="ioc",
                            strategy_tag="tier1_xvenue_arb",
                            exchange_index=kc.exchange_index,
                        )
                        leg_p = LiveOrderRequest(
                            venue=VenueKind.PMUS,
                            instrument_id=pc.instrument_id,
                            side="sell_yes",
                            quantity=qty,
                            limit_price=pb.best_bid,
                            time_in_force="ioc",
                            strategy_tag="tier1_xvenue_arb",
                        )
                        # Wave 26 Atomic Legging: ALWAYS execute Kalshi FIRST (fast 1c book + synchronous exact fill_count -> zero unhedged PMUS skew!)
                        legs = (leg_k, leg_p)
                        bottleneck_c = k_yes_cost if k_underweight else (p_no_cost if p_underweight else total_cost)
                        bottleneck_roi = net_edge / max(0.05, bottleneck_c)
                        b_bonus = (min(300.0, bottleneck_roi * 1200.0) / max(0.15, hrs)) if (k_underweight or p_underweight) else 0.0
                        vel = (qty_n * net_edge) / (max(0.1, cap) * hrs) + b_bonus + (2400.0 if rebal_to else 2000.0)
                        rb_tag = f" [REBAL->{rebal_to.upper()} +{rebal_drift*100:.1f}c]" if rebal_to else ""
                        signals.append(
                            FastSignal(
                                pillar="tier1_xvenue_arb",
                                tier=1,
                                venue=legs[0].venue,
                                instrument_id=f"{pc.asset}-{pc.horizon_tag}-xarb",
                                event_id=kc.event_id,
                                description=f"EXACT X-ARB{rb_tag}: Buy Kalshi YES@{k_raw_c:.2f} + PMUS NO@{p_raw_c:.2f} = ${total_cost:.3f} (+{net_edge*100:.1f}c risk-free!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=vel,
                                orders=legs,
                                metadata={
                                    "net_edge": round(net_edge, 4),
                                    "qty": qty_n,
                                    "rebalance_to": rebal_to or "",
                                    "expected_drift_per_ct": round(rebal_drift, 4),
                                    "bottleneck_roi": round(bottleneck_roi, 4),
                                    "p_fair_yes": round(p_fair_yes, 4),
                                },
                            )
                        )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def detect_pmus_kalshi_anchored_mm(
    contracts: list[TrackedContract],
    *,
    free_cash: dict[VenueKind, Fraction],
    venue_equity: dict[VenueKind, Fraction],
    positions: dict[tuple[VenueKind, str], Fraction],
    position_details: dict[tuple[VenueKind, str], PositionDetail] | None = None,
    event_exposures: dict[tuple[VenueKind, str], Fraction],
    now_ms: int,
    active_pmus_quote_sides: set[tuple[str, str]] | None = None,
    live_vols: dict[str, float] | None = None,
    live_spots: dict[str, float] | None = None,
    portfolio_delta_1pct: dict[str, float] | None = None,
    size_mult: float = 1.0,
    breakout_paused_sides: dict[str, set[str]] | None = None,
    entry_cost_band: tuple[float, float] = (0.08, 0.92),
) -> list[FastSignal]:
    """Wave 12 Vector-2: Model-Free 0%-Fee PMUS Cross-Venue Market Maker Anchored Off Kalshi's 1c-Wide Live Books!

    Strictly pairs IDENTICAL `contract_kind == "above"` (`cap_strike is None`) PMUS <-> Kalshi contracts:
      - Mode A (`tier1_pmus_kalshi_mm`): Posts passive 0%-fee PMUS quotes >= +3c better than live Kalshi
          institutional mid `p_k_mid` whenever Kalshi spread <= 3c (ZERO volatility model, $0.00 PMUS maker fee!).
      - Mode B (`tier0_pmus_kalshi_exit_mm`): Posts passive 0%-fee PMUS profit-taking exit quotes on held PMUS
          positions inside wide PMUS spreads (>= +3c above cost AND >= +2c better than Kalshi live mid)!
    """
    pmus_list = [
        c
        for c in contracts
        if c.venue is VenueKind.PMUS
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and c.book is not None
        and c.book.executable
        and c.book.best_bid is not None
        and c.book.best_ask is not None
        and c.expiry_ms > now_ms + 90_000
    ]
    kalshi_list = [
        c
        for c in contracts
        if c.venue is VenueKind.KALSHI
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and c.book is not None
        and c.book.executable
        and c.book.best_bid is not None
        and c.book.best_ask is not None
        and c.expiry_ms > now_ms + 90_000
    ]
    if not pmus_list or not kalshi_list:
        return []

    pmus_cash = float(free_cash.get(VenueKind.PMUS, Fraction(0)))
    pmus_eq = float(venue_equity.get(VenueKind.PMUS, Fraction(0)))
    active_sides = active_pmus_quote_sides or set()
    pdetails = position_details or {}
    macro_shock = is_macro_shock_buffer_window(now_ms)
    # Wave 18 Correlated-Sweep Shield: cap concurrent active entry quotes to AT MOST 2 per (asset, side)!
    slug_to_asset = {c.instrument_id: c.asset for c in pmus_list}
    asset_side_counts: dict[tuple[str, str], int] = {}
    for slug_a, side_a in active_sides:
        a_sym = slug_to_asset.get(slug_a)
        if a_sym:
            asset_side_counts[(a_sym, side_a)] = asset_side_counts.get((a_sym, side_a), 0) + 1
    # Sort widest PMUS spreads first so our 2 per-(asset, side) slots always pick the juiciest strikes!
    pmus_list.sort(
        key=lambda c: float(c.book.best_ask - c.book.best_bid) if (c.book and c.book.best_bid is not None and c.book.best_ask is not None) else 0.0,
        reverse=True,
    )
    signals: list[FastSignal] = []

    for pc in pmus_list:
        pb = pc.book
        if pb is None or pb.best_bid is None or pb.best_ask is None or pc.strike <= 0:
            continue
        # Match exact identical Kalshi Above/15m counterpart
        kc = next(
            (
                k
                for k in kalshi_list
                if k.asset == pc.asset
                and abs(k.expiry_ms - pc.expiry_ms) <= 3_000
                and abs(pc.strike - k.strike) / pc.strike <= 0.00015
            ),
            None,
        )
        if kc is None or kc.book is None or kc.book.best_bid is None or kc.book.best_ask is None:
            continue
        kb = kc.book
        if float(kb.best_ask - kb.best_bid) > 0.03:
            continue
        p_k_mid = float((kb.best_bid + kb.best_ask) / 2)
        if not (0.02 <= p_k_mid <= 0.98):
            continue

        p_bid_c = int(round(float(pb.best_bid) * 100))
        p_ask_c = int(round(float(pb.best_ask) * 100))
        k_mid_c = int(round(p_k_mid * 100))
        secs_left_pc = max(1.0, (pc.expiry_ms - now_ms) / 1000.0)
        hrs = max(0.01, secs_left_pc / 3600.0)
        pos_q = float(positions.get((VenueKind.PMUS, pc.instrument_id), Fraction(0)))
        asset_vol = float((live_vols or {}).get(pc.asset, 1.0))

        # Wave 24/25 Universal Dual-Anchor Consensus (Kalshi Mid + 5Hz CFB Fair) for BOTH Exits & Entries!
        bid_base_c = k_mid_c
        ask_base_c = k_mid_c
        sp_a = (live_spots or {}).get(pc.asset)
        if sp_a and sp_a > 0 and pc.strike > 0 and (live_vols is not None and pc.asset in live_vols):
            p_cfb_a, _ = asian_twap_binary_fair_prob(
                strike=pc.strike,
                spot=sp_a,
                sigma_ann=max(0.30, asset_vol),
                secs_left=secs_left_pc,
                observed_final_60s=None,
                vol_haircut=0.92,
            )
            cfb_c = int(round(p_cfb_a * 100))
            bid_base_c = min(k_mid_c, cfb_c)
            ask_base_c = max(k_mid_c, cfb_c)

        # Mode B (Wave 12/21/25): Dual-Anchor 0%-Fee PMUS Profit-Taking & Final-5m Decay Cash-Recycle Exit MM (2c..98c)!
        if abs(pos_q) >= 1.0:
            pdet = pdetails.get((VenueKind.PMUS, pc.instrument_id))
            if pdet is None:
                continue
            entry_cost = float(pdet.avg_entry_price)
            tranche_q = min(45, int(abs(pos_q)))
            # Wave 25/27 Pre-Settlement Cash-Recycle Decay (<=600s -> +2c, <=300s -> +1c; unlocks tied cash before :59 TWAP sweep!)
            pre_settle_ex = secs_left_pc <= 600.0
            near_end_ex = secs_left_pc <= 300.0
            req_profit_c = 1 if near_end_ex else (2 if pre_settle_ex else 3)
            req_fair_c = 1 if pre_settle_ex else 2
            if pos_q > 0:
                if (pc.instrument_id, "sell_yes") in active_sides:
                    continue
                is_deep_win = (p_k_mid >= 0.93 and entry_cost <= 0.90) or (pre_settle_ex and p_k_mid >= 0.88 and entry_cost <= 0.85)
                min_exit_c = (
                    max(p_bid_c + 1, 89 if (pre_settle_ex and p_k_mid < 0.93) else 94, ask_base_c)
                    if is_deep_win
                    else max(p_bid_c + 1, int(round(entry_cost * 100)) + req_profit_c, ask_base_c + req_fair_c)
                )
                q_exit_c = max(min_exit_c, min(p_ask_c - 1, min(98, ask_base_c + (2 if (is_deep_win or pre_settle_ex) else 5))))
                if p_bid_c < q_exit_c <= 98 and tranche_q >= 1:
                    qx = Fraction(q_exit_c, 100)
                    signals.append(
                        FastSignal(
                            pillar="tier0_pmus_kalshi_exit_mm",
                            tier=0,
                            venue=VenueKind.PMUS,
                            instrument_id=f"{pc.instrument_id}-pExitMM",
                            event_id=pc.event_id,
                            description=f"0%-FEE PMUS X-EXIT MM: Offer {tranche_q} {pc.instrument_id}@{float(qx):.2f} (cost ${entry_cost:.2f}, dual-ask {ask_base_c}c, mkt {p_bid_c}/{p_ask_c}c!)",
                            hours_to_expiry=hrs,
                            capital_usd=round(tranche_q * float(qx), 2),
                            velocity_score=2650.0 + (float(qx) - entry_cost) * 100.0,
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.PMUS, instrument_id=pc.instrument_id, side="sell_yes",
                                    quantity=Fraction(tranche_q), limit_price=qx, time_in_force="gtc",
                                    post_only=False, strategy_tag="tier0_pmus_kalshi_exit_mm", reduce_only=True,
                                ),
                            ),
                            metadata={"k_anchor": kc.instrument_id, "k_mid": round(p_k_mid, 4), "event_id": pc.event_id},
                        )
                    )
            else:
                if (pc.instrument_id, "buy_yes") in active_sides:
                    continue
                entry_yes_c = int(round((1.0 - entry_cost) * 100))
                is_deep_win = (p_k_mid <= 0.07 and entry_cost <= 0.90) or (pre_settle_ex and p_k_mid <= 0.12 and entry_cost <= 0.85)
                max_exit_c = (
                    min(p_ask_c - 1, 11 if (pre_settle_ex and p_k_mid > 0.07) else 6, bid_base_c)
                    if is_deep_win
                    else min(p_ask_c - 1, entry_yes_c - req_profit_c, bid_base_c - req_fair_c)
                )
                q_exit_c = min(max_exit_c, max(p_bid_c + 1, max(2, bid_base_c - (2 if (is_deep_win or pre_settle_ex) else 5))))
                if 2 <= q_exit_c < p_ask_c and tranche_q >= 1:
                    qx = Fraction(q_exit_c, 100)
                    signals.append(
                        FastSignal(
                            pillar="tier0_pmus_kalshi_exit_mm",
                            tier=0,
                            venue=VenueKind.PMUS,
                            instrument_id=f"{pc.instrument_id}-pExitMM",
                            event_id=pc.event_id,
                            description=f"0%-FEE PMUS X-EXIT MM: Bid {tranche_q} {pc.instrument_id}@{float(qx):.2f} (short@{entry_yes_c}c, dual-bid {bid_base_c}c, mkt {p_bid_c}/{p_ask_c}c!)",
                            hours_to_expiry=hrs,
                            capital_usd=round(tranche_q * float(qx), 2),
                            velocity_score=2650.0 + (entry_yes_c - q_exit_c),
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.PMUS, instrument_id=pc.instrument_id, side="buy_yes",
                                    quantity=Fraction(tranche_q), limit_price=qx, time_in_force="gtc",
                                    post_only=False, strategy_tag="tier0_pmus_kalshi_exit_mm", reduce_only=True,
                                ),
                            ),
                            metadata={"k_anchor": kc.instrument_id, "k_mid": round(p_k_mid, 4), "event_id": pc.event_id},
                        )
                    )
            continue

        # Mode A: New 0%-Fee Kalshi-Anchored Cross-Venue Entry Quoting on PMUS (strictly 0.08..0.92 interior!)
        if not (0.08 <= p_k_mid <= 0.92):
            continue
        if pmus_cash < 3.0:
            continue
        ev_used = float(event_exposures.get((VenueKind.PMUS, pc.event_id), Fraction(0)))
        if ev_used >= max(18.0, pmus_eq * 0.25):
            continue
        mm_orders: list[LiveOrderRequest] = []
        l2_orders: list[LiveOrderRequest] = []
        # Wave 13/18/20/26 Regime-Adaptive Black-Scholes Cushion (digital delta ~ 1/sigma!):
        #   - Macro shock (8:28:30-8:32:30 / 9:29-9:32 AM EST): >= +10c panic-catcher, max 8 qty
        #   - Ultra-low/normal vol (<1.00, 2x higher binary delta per bp & proven bleed regime!): >= +5c cushion, max 8 qty!
        #   - Storm vol (>=1.70, proven +$75.14 / 71% WR regime!): >= +5c cushion, max 12 qty + L2 panic wall!
        #   - Elevated vol (1.35 <= vol < 1.70): >= +4c cushion, max 12 qty
        #   - Moderate calm (1.00 <= vol < 1.35, 5Hz-shielded): >= +3c cushion, max 12 qty
        if macro_shock:
            min_edge_c = 10
            max_tranche_q = 8
            cash_frac = 0.04
        elif asset_vol < 1.00:
            min_edge_c = 5
            max_tranche_q = 8
            cash_frac = 0.04
        elif asset_vol >= 1.70:
            min_edge_c = 5
            max_tranche_q = 12
            cash_frac = 0.07
        elif asset_vol >= 1.35:
            min_edge_c = 4
            max_tranche_q = 12
            cash_frac = 0.06
        else:
            min_edge_c = 3
            max_tranche_q = 12
            cash_frac = 0.06
        eff_mult = max(0.0, min(1.35, float(size_mult)))
        if eff_mult <= 0.01:
            continue
        # Wave 21 Closed-Loop Scorecard Feedback: when PillarScorecard throttles size (<1.0), ALSO widen cushion +1c!
        if eff_mult < 0.99 and not macro_shock:
            min_edge_c += 1
        max_tranche_q = max(2, int(round(max_tranche_q * eff_mult)))
        cash_frac = cash_frac * eff_mult
        # Wave 16/17/18/22/24/25 Dual-Anchor Consensus + Correlated Sum-Delta Cap + Breakout Pause + L2 Panic Wall!
        pd_map = portfolio_delta_1pct or {}
        d_asset = float(pd_map.get(pc.asset, 0.0))
        crypto_sum = sum(float(pd_map.get(sym, 0.0)) for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE")) if pc.asset in ("BTC", "ETH", "SOL", "XRP", "DOGE") else d_asset
        p_brk = (breakout_paused_sides or {}).get(pc.asset, set())
        skew_c = max(-2, min(2, int(round(d_asset / 6.0))))
        adj_bid_mid_c = max(8, min(92, bid_base_c - skew_c))
        adj_ask_mid_c = max(8, min(92, ask_base_c - skew_c))
        allow_buy = d_asset < 12.0 and crypto_sum < 12.0 and ("buy_yes" not in p_brk) and asset_side_counts.get((pc.asset, "buy_yes"), 0) < 2
        allow_sell = d_asset > -12.0 and crypto_sum > -12.0 and ("sell_yes" not in p_brk) and asset_side_counts.get((pc.asset, "sell_yes"), 0) < 2
        eq_open_panic = is_equity_open_panic_window(now_ms)
        wide_for_l2 = (p_ask_c - p_bid_c) >= 18 and (eq_open_panic or asset_vol >= 1.80) and not macro_shock and bool(sp_a and sp_a > 0)
        # Passive Bid >= +min_edge_c below dual-anchor bid_mid & strictly non-crossing (-2c buffer on >=4c spreads!)
        # Wave 29 Codex FIFO Cut: enforce entry_cost_band (35-65c live -> +$24.69 post-shield, avoids -$7.25 65-85c trap!)
        lo_cost_c = int(round(entry_cost_band[0] * 100))
        hi_cost_c = int(round(entry_cost_band[1] * 100))
        nc_gap = 2 if (p_ask_c - p_bid_c) >= 4 else 1
        q_bid_c = min(p_ask_c - nc_gap, adj_bid_mid_c - min_edge_c)
        if (
            allow_buy
            and (pc.instrument_id, "buy_yes") not in active_sides
            and q_bid_c >= max(7, lo_cost_c, p_bid_c)
            and q_bid_c <= min(93, hi_cost_c)
            and q_bid_c < p_ask_c
        ):
            qb = Fraction(q_bid_c, 100)
            qty_b = min(max_tranche_q, max(2, int((pmus_cash * cash_frac) / float(qb))))
            if qty_b * float(qb) >= 1.05 and qty_b * float(qb) <= pmus_cash * 0.12:
                mm_orders.append(
                    LiveOrderRequest(
                        venue=VenueKind.PMUS, instrument_id=pc.instrument_id, side="buy_yes",
                        quantity=Fraction(qty_b), limit_price=qb, time_in_force="gtc",
                        post_only=False, strategy_tag="tier1_pmus_kalshi_mm",
                    )
                )
                asset_side_counts[(pc.asset, "buy_yes")] = asset_side_counts.get((pc.asset, "buy_yes"), 0) + 1
                # Wave 25 L2 Deep Panic-Catcher Wall (separate signal so PillarScorecard tracks L2 independently!)
                if wide_for_l2:
                    q_bid_l2 = max(6, adj_bid_mid_c - 11)
                    if p_bid_c <= q_bid_l2 <= q_bid_c - 4 and q_bid_l2 <= hi_cost_c:
                        qb2 = Fraction(q_bid_l2, 100)
                        qty_b2 = min(10, max(2, int((pmus_cash * 0.04) / float(qb2))))
                        if qty_b2 * float(qb2) >= 1.05:
                            l2_orders.append(
                                LiveOrderRequest(
                                    venue=VenueKind.PMUS, instrument_id=pc.instrument_id, side="buy_yes",
                                    quantity=Fraction(qty_b2), limit_price=qb2, time_in_force="gtc",
                                    post_only=False, strategy_tag="tier1_pmus_kalshi_mm_l2",
                                )
                            )
        # Passive Ask >= +min_edge_c above dual-anchor ask_mid & strictly non-crossing (-2c buffer on >=4c spreads!)
        q_ask_c = max(p_bid_c + nc_gap, adj_ask_mid_c + min_edge_c)
        ask_no_cost_c = 100 - q_ask_c
        if (
            allow_sell
            and (pc.instrument_id, "sell_yes") not in active_sides
            and lo_cost_c <= ask_no_cost_c <= hi_cost_c
            and q_ask_c <= min(93, p_ask_c)
            and q_ask_c > p_bid_c
            and (not mm_orders or q_ask_c > q_bid_c)
        ):
            qa = Fraction(q_ask_c, 100)
            qty_a = min(max_tranche_q, max(2, int((pmus_cash * cash_frac) / (1.0 - float(qa)))))
            if qty_a * (1.0 - float(qa)) >= 1.05 and qty_a * (1.0 - float(qa)) <= pmus_cash * 0.12:
                mm_orders.append(
                    LiveOrderRequest(
                        venue=VenueKind.PMUS, instrument_id=pc.instrument_id, side="sell_yes",
                        quantity=Fraction(qty_a), limit_price=qa, time_in_force="gtc",
                        post_only=False, strategy_tag="tier1_pmus_kalshi_mm",
                    )
                )
                asset_side_counts[(pc.asset, "sell_yes")] = asset_side_counts.get((pc.asset, "sell_yes"), 0) + 1
                if wide_for_l2:
                    q_ask_l2 = min(94, adj_ask_mid_c + 11)
                    if q_ask_c + 4 <= q_ask_l2 <= p_ask_c:
                        qa2 = Fraction(q_ask_l2, 100)
                        qty_a2 = min(10, max(2, int((pmus_cash * 0.04) / (1.0 - float(qa2)))))
                        if qty_a2 * (1.0 - float(qa2)) >= 1.05:
                            l2_orders.append(
                                LiveOrderRequest(
                                    venue=VenueKind.PMUS, instrument_id=pc.instrument_id, side="sell_yes",
                                    quantity=Fraction(qty_a2), limit_price=qa2, time_in_force="gtc",
                                    post_only=False, strategy_tag="tier1_pmus_kalshi_mm_l2",
                                )
                            )
        if mm_orders:
            cap = max(float(o.quantity * (o.limit_price if o.side == "buy_yes" else (Fraction(1) - o.limit_price))) for o in mm_orders)
            signals.append(
                FastSignal(
                    pillar="tier1_pmus_kalshi_mm",
                    tier=1,
                    venue=VenueKind.PMUS,
                    instrument_id=pc.instrument_id,
                    event_id=pc.event_id,
                    description=f"0%-FEE KALSHI-ANCHORED PMUS MM {pc.instrument_id} (PMUS {p_bid_c}/{p_ask_c}c vs Kalshi {p_k_mid:.2f}, >=+{min_edge_c}c edge!)",
                    hours_to_expiry=hrs,
                    capital_usd=round(cap, 2),
                    velocity_score=(0.035 / max(0.08, min(p_k_mid, 1.0 - p_k_mid))) / max(0.10, hrs) + 80.0,
                    orders=tuple(mm_orders),
                    metadata={"k_anchor": kc.instrument_id, "k_mid": round(p_k_mid, 4), "event_id": pc.event_id},
                )
            )
        if l2_orders:
            cap_l2 = max(float(o.quantity * (o.limit_price if o.side == "buy_yes" else (Fraction(1) - o.limit_price))) for o in l2_orders)
            signals.append(
                FastSignal(
                    pillar="tier1_pmus_kalshi_mm_l2",
                    tier=1,
                    venue=VenueKind.PMUS,
                    instrument_id=f"{pc.instrument_id}-L2",
                    event_id=pc.event_id,
                    description=f"0%-FEE L2 PANIC-CATCHER WALL {pc.instrument_id} (PMUS {p_bid_c}/{p_ask_c}c vs Dual {bid_base_c}/{ask_base_c}c, ±11c!)",
                    hours_to_expiry=hrs,
                    capital_usd=round(cap_l2, 2),
                    velocity_score=(0.055 / max(0.08, min(p_k_mid, 1.0 - p_k_mid))) / max(0.10, hrs) + 72.0,
                    orders=tuple(l2_orders),
                    metadata={"k_anchor": kc.instrument_id, "k_mid": round(p_k_mid, 4), "event_id": pc.event_id},
                )
            )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def detect_pmus_kalshi_dislocation_snipe(
    contracts: list[TrackedContract],
    *,
    free_cash: dict[VenueKind, Fraction],
    venue_equity: dict[VenueKind, Fraction],
    positions: dict[tuple[VenueKind, str], Fraction],
    event_exposures: dict[tuple[VenueKind, str], Fraction],
    now_ms: int,
    portfolio_delta_1pct: dict[str, float] | None = None,
    breakout_paused_sides: dict[str, set[str]] | None = None,
    size_mult: float = 1.0,
    min_net_edge: float = 0.055,
) -> list[FastSignal]:
    """Wave 23 Vector-1+2 Unified: Model-Free Kalshi-Anchored PMUS Institutional Dislocation & Breakout-Lag Sniper!

    Zero volatility model & zero Kalshi cash required! Whenever PMUS's live fee-adjusted ask sits >= +5.5c
    BELOW Kalshi's crisp <=2c-wide institutional mid (or PMUS fee-adjusted bid sits >= +5.5c ABOVE Kalshi mid)
    — e.g. lagging PMUS alt/hourly books during a vertical breakout or retail sweep — snipes immediately via
    PMUS IOC and hands inventory to `tier0_pmus_kalshi_exit_mm` for 0%-fee profit recycling!
    Strictly honors Wave 22 `CRYPTO_SUM` delta cap (±$12/1%), `breakout_paused_sides`, and `PillarScorecard`!
    """
    eff_mult = max(0.0, min(1.35, float(size_mult)))
    if eff_mult <= 0.01:
        return []
    pmus_cash = float(free_cash.get(VenueKind.PMUS, Fraction(0)))
    pmus_eq = float(venue_equity.get(VenueKind.PMUS, Fraction(0)))
    if pmus_cash < 3.0 or pmus_eq < 5.0:
        return []

    pmus_list = [
        c
        for c in contracts
        if c.venue is VenueKind.PMUS
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and "-updown-1h-" not in c.instrument_id
        and c.book is not None
        and c.book.executable
        and c.strike > 0
        and c.expiry_ms > now_ms + 90_000
    ]
    kalshi_list = [
        c
        for c in contracts
        if c.venue is VenueKind.KALSHI
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and c.book is not None
        and c.book.executable
        and c.book.best_bid is not None
        and c.book.best_ask is not None
        and c.strike > 0
        and c.expiry_ms > now_ms + 90_000
    ]
    if not pmus_list or not kalshi_list:
        return []

    pd_map = portfolio_delta_1pct or {}
    crypto_syms = ("BTC", "ETH", "SOL", "XRP", "DOGE")
    crypto_sum = sum(float(pd_map.get(s, 0.0)) for s in crypto_syms)
    signals: list[FastSignal] = []

    for pc in pmus_list:
        pb = pc.book
        if pb is None:
            continue
        if abs(float(positions.get((VenueKind.PMUS, pc.instrument_id), Fraction(0)))) >= 1.0:
            continue
        ev_used = float(event_exposures.get((VenueKind.PMUS, pc.event_id), Fraction(0)))
        if ev_used >= max(22.0, pmus_eq * 0.28):
            continue
        kc = next(
            (
                k
                for k in kalshi_list
                if k.asset == pc.asset
                and abs(k.expiry_ms - pc.expiry_ms) <= 3_000
                and abs(pc.strike - k.strike) / pc.strike <= 0.00015
            ),
            None,
        )
        if kc is None or kc.book is None or kc.book.best_bid is None or kc.book.best_ask is None:
            continue
        kb = kc.book
        # Require crisp institutional Kalshi anchor (<= 2c wide!) inside interior [0.10, 0.90]
        if float(kb.best_ask - kb.best_bid) > 0.0201:
            continue
        p_k_mid = float((kb.best_bid + kb.best_ask) / 2)
        if not (0.10 <= p_k_mid <= 0.90):
            continue

        d_asset = float(pd_map.get(pc.asset, 0.0))
        c_sum = crypto_sum if pc.asset in crypto_syms else d_asset
        p_brk = (breakout_paused_sides or {}).get(pc.asset, set())
        hrs = max(0.01, (pc.expiry_ms - now_ms) / 3_600_000.0)
        stake_cap = min(18.0, pmus_cash * 0.12) * eff_mult

        # Buy YES dislocation: PMUS fee-adjusted ask <= Kalshi mid - min_net_edge (and <= 18c anti-glitch cap!)
        if (
            d_asset < 12.0
            and c_sum < 12.0
            and "buy_yes" not in p_brk
            and pb.fee_adjusted_ladder.asks
            and pb.best_ask is not None
        ):
            fee_ask = float(pb.fee_adjusted_ladder.asks[0].price)
            net_edge = p_k_mid - fee_ask
            if min_net_edge <= net_edge <= 0.18 and 0.06 <= float(pb.best_ask) <= 0.85:
                avail_q = float(pb.raw_ladder.asks[0].quantity)
                qty_n = int(min(avail_q, 25.0, stake_cap / float(pb.best_ask)))
                if qty_n >= 2 and qty_n * float(pb.best_ask) >= 1.05:
                    cap = qty_n * float(pb.best_ask)
                    signals.append(
                        FastSignal(
                            pillar="tier1_pmus_kalshi_dislocation_snipe",
                            tier=1,
                            venue=VenueKind.PMUS,
                            instrument_id=f"{pc.instrument_id}-kDislocB",
                            event_id=pc.event_id,
                            description=(
                                f"KALSHI-ANCHORED PMUS DISLOCATION SNIPE: BUY YES {qty_n} {pc.instrument_id}@{float(pb.best_ask):.2f} "
                                f"(fee ${fee_ask:.3f} vs Kalshi {p_k_mid:.2f}, +{net_edge*100:.1f}c net!)"
                            ),
                            hours_to_expiry=hrs,
                            capital_usd=round(cap, 2),
                            velocity_score=(qty_n * net_edge) / (max(0.1, cap) * hrs) + 950.0,
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.PMUS,
                                    instrument_id=pc.instrument_id,
                                    side="buy_yes",
                                    quantity=Fraction(qty_n),
                                    limit_price=pb.best_ask,
                                    time_in_force="ioc",
                                    post_only=False,
                                    strategy_tag="tier1_pmus_kalshi_dislocation_snipe",
                                ),
                            ),
                            metadata={"k_anchor": kc.instrument_id, "k_mid": round(p_k_mid, 4), "net_edge": round(net_edge, 4), "event_id": pc.event_id},
                        )
                    )

        # Sell YES (= Buy NO) dislocation: PMUS fee-adjusted bid >= Kalshi mid + min_net_edge (and <= 18c anti-glitch cap!)
        if (
            d_asset > -12.0
            and c_sum > -12.0
            and "sell_yes" not in p_brk
            and pb.fee_adjusted_ladder.bids
            and pb.best_bid is not None
        ):
            fee_bid = float(pb.fee_adjusted_ladder.bids[0].price)
            net_edge = fee_bid - p_k_mid
            no_cost = 1.0 - float(pb.best_bid)
            if min_net_edge <= net_edge <= 0.18 and 0.06 <= no_cost <= 0.85:
                avail_q = float(pb.raw_ladder.bids[0].quantity)
                qty_n = int(min(avail_q, 25.0, stake_cap / max(0.05, no_cost)))
                if qty_n >= 2 and qty_n * no_cost >= 1.05:
                    cap = qty_n * no_cost
                    signals.append(
                        FastSignal(
                            pillar="tier1_pmus_kalshi_dislocation_snipe",
                            tier=1,
                            venue=VenueKind.PMUS,
                            instrument_id=f"{pc.instrument_id}-kDislocS",
                            event_id=pc.event_id,
                            description=(
                                f"KALSHI-ANCHORED PMUS DISLOCATION SNIPE: SELL YES {qty_n} {pc.instrument_id}@{float(pb.best_bid):.2f} "
                                f"(fee ${fee_bid:.3f} vs Kalshi {p_k_mid:.2f}, +{net_edge*100:.1f}c net!)"
                            ),
                            hours_to_expiry=hrs,
                            capital_usd=round(cap, 2),
                            velocity_score=(qty_n * net_edge) / (max(0.1, cap) * hrs) + 950.0,
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.PMUS,
                                    instrument_id=pc.instrument_id,
                                    side="sell_yes",
                                    quantity=Fraction(qty_n),
                                    limit_price=pb.best_bid,
                                    time_in_force="ioc",
                                    post_only=False,
                                    strategy_tag="tier1_pmus_kalshi_dislocation_snipe",
                                ),
                            ),
                            metadata={"k_anchor": kc.instrument_id, "k_mid": round(p_k_mid, 4), "net_edge": round(net_edge, 4), "event_id": pc.event_id},
                        )
                    )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def detect_pmus_monotonicity_and_5m_mm(
    contracts: list[TrackedContract],
    *,
    free_cash: dict[VenueKind, Fraction],
    venue_equity: dict[VenueKind, Fraction],
    positions: dict[tuple[VenueKind, str], Fraction],
    event_exposures: dict[tuple[VenueKind, str], Fraction],
    live_spots: dict[str, float],
    live_vols: dict[str, float],
    fresh_spot_mono: dict[str, float],
    now_ms: int,
    now_mono: float,
    active_pmus_quote_sides: set[tuple[str, str]] | None = None,
    max_trade_frac: float = 0.22,
    portfolio_delta_1pct: dict[str, float] | None = None,
    position_details: dict[tuple[VenueKind, str], PositionDetail] | None = None,
    breakout_paused_sides: dict[str, set[str]] | None = None,
) -> list[FastSignal]:
    """Wave 13 Vector-1: Zero-Kalshi-Dependency PMUS Structural & 5m Micro-Spread Factory!

    P1 (`tier1_pmus_monotonicity`): Exact 2-leg risk-free PMUS-internal monotonicity arbitrage
        (`PMUS Above(K1) YES + PMUS Above(K2) NO <= $0.992` for K1 < K2, same asset & expiry).
    P2 (`tier1_pmus_5m_mm`): 0%-fee PMUS `5m` UpDown micro-spread quoting (12 expiries/hr!)
        whenever 5m spread >= 6c and 5Hz CFB fair agrees within 12c of live mid, quoting >= +4-5c edge!
    """
    from collections import defaultdict

    pmus_cash = float(free_cash.get(VenueKind.PMUS, Fraction(0)))
    pmus_eq = float(venue_equity.get(VenueKind.PMUS, Fraction(0)))
    if pmus_cash < 3.0:
        return []

    active_sides = active_pmus_quote_sides or set()
    signals: list[FastSignal] = []

    # ---- P1: Exact 2-Leg PMUS-Internal Monotonicity Arbitrage strictly WITHIN same event_id (NEVER mix updown-1h & above-hr!) ----
    clusters: dict[tuple[str, str, int], list[TrackedContract]] = defaultdict(list)
    for c in contracts:
        if (
            c.venue is VenueKind.PMUS
            and c.contract_kind == "above"
            and c.cap_strike is None
            and (c.price_terms is None or c.price_terms.upper is None)
            and "-updown-" not in c.instrument_id
            and c.book is not None
            and c.book.executable
            and c.strike > 0
            and c.expiry_ms > now_ms + 20_000
        ):
            clusters[(c.asset, c.event_id, c.expiry_ms // 10_000)].append(c)

    for (asset, _ev_id, _exp_b), cl in clusters.items():
        aboves = sorted(cl, key=lambda x: x.strike)
        if len(aboves) < 2:
            continue
        is_hb = min((c.expiry_ms - now_ms) for c in aboves) <= 600_000
        min_edge = 0.008 if is_hb else 0.010
        for i in range(len(aboves)):
            a1 = aboves[i]
            b1 = a1.book
            if b1 is None or not b1.fee_adjusted_ladder.asks or b1.best_ask is None:
                continue
            for j in range(i + 1, len(aboves)):
                a2 = aboves[j]
                b2 = a2.book
                if b2 is None or not b2.fee_adjusted_ladder.bids or b2.best_bid is None:
                    continue
                if a2.strike <= a1.strike:
                    continue
                tot = float(b1.fee_adjusted_ladder.asks[0].price) + (1.0 - float(b2.fee_adjusted_ladder.bids[0].price))
                net_edge = 1.0 - tot
                # Anti-glitch ceiling: ignore >12c apparent same-exchange arbs (stale/glitched single leg!)
                if min_edge <= net_edge <= 0.12:
                    hrs = max(0.01, (a1.expiry_ms - now_ms) / 3_600_000.0)
                    avail_q = min(float(b1.raw_ladder.asks[0].quantity), float(b2.raw_ladder.bids[0].quantity))
                    max_q = (pmus_cash * max_trade_frac) / max(0.05, tot)
                    qty_n = int(min(avail_q, max_q))
                    if qty_n >= 2 and qty_n * float(b1.best_ask) >= 1.05 and qty_n * (1.0 - float(b2.best_bid)) >= 1.05:
                        qty = Fraction(qty_n)
                        l1 = LiveOrderRequest(
                            venue=VenueKind.PMUS, instrument_id=a1.instrument_id, side="buy_yes",
                            quantity=qty, limit_price=b1.best_ask, time_in_force="ioc",
                            strategy_tag="tier1_pmus_monotonicity",
                        )
                        l2 = LiveOrderRequest(
                            venue=VenueKind.PMUS, instrument_id=a2.instrument_id, side="sell_yes",
                            quantity=qty, limit_price=b2.best_bid, time_in_force="ioc",
                            strategy_tag="tier1_pmus_monotonicity",
                        )
                        legs = (l1, l2) if b1.raw_ladder.asks[0].quantity <= b2.raw_ladder.bids[0].quantity else (l2, l1)
                        cap = qty_n * tot
                        signals.append(
                            FastSignal(
                                pillar="tier1_pmus_monotonicity",
                                tier=1,
                                venue=VenueKind.PMUS,
                                instrument_id=f"pmus-{asset}-mono-{a1.strike:.0f}-{a2.strike:.0f}",
                                event_id=a1.event_id,
                                description=f"PMUS EXACT MONO ARB: Buy {a1.instrument_id}@{float(b1.best_ask):.2f} + NO {a2.instrument_id}@{1-float(b2.best_bid):.2f} = ${tot:.3f} (+{net_edge*100:.1f}c risk-free!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=(qty_n * net_edge) / (max(0.1, cap) * hrs) + 2220.0,
                                orders=legs,
                                metadata={"net_edge": round(net_edge, 4), "qty": qty_n},
                            )
                        )

    # ---- P2 & P2B: 0%-Fee PMUS 5m Profit-Taking Exit MM (`tier0_pmus_5m_exit_mm`) + 5m Micro-Spread Factory! ----
    pdetails = position_details or {}
    for c in contracts:
        if (
            c.venue is not VenueKind.PMUS
            or c.horizon_tag != "5m"
            or c.contract_kind != "above"
            or c.book is None
            or not c.book.executable
            or c.book.best_bid is None
            or c.book.best_ask is None
        ):
            continue
        secs_left = (c.expiry_ms - now_ms) / 1000.0
        spot = live_spots.get(c.asset)
        vol = live_vols.get(c.asset)
        if not spot or not vol or (now_mono - fresh_spot_mono.get(c.asset, 0.0)) > 4.0:
            continue
        pos_q = float(positions.get((VenueKind.PMUS, c.instrument_id), Fraction(0)))
        p_bid_c = int(round(float(c.book.best_bid) * 100))
        p_ask_c = int(round(float(c.book.best_ask) * 100))
        p_mod, _ = asian_twap_binary_fair_prob(
            strike=c.strike, spot=spot, sigma_ann=vol, secs_left=max(1.0, secs_left), observed_final_60s=None, vol_haircut=0.92
        )
        mod_c = int(round(p_mod * 100))

        # P2B (Wave 17): 0%-Fee Profit-Taking Exit MM on HELD 5m PMUS positions (never sit passively to binary expiry!)
        if abs(pos_q) >= 1.0:
            if secs_left < 25.0:
                continue
            pdet = pdetails.get((VenueKind.PMUS, c.instrument_id))
            if pdet is None:
                continue
            entry_cost = float(pdet.avg_entry_price)
            tranche_q = min(40, int(abs(pos_q)))
            hrs = max(0.01, secs_left / 3600.0)
            if pos_q > 0:
                if (c.instrument_id, "sell_yes") in active_sides:
                    continue
                min_exit_c = max(p_bid_c + 1, int(round(entry_cost * 100)) + 3, mod_c + 2)
                q_exit_c = max(min_exit_c, min(p_ask_c - 1, mod_c + 5))
                if p_bid_c < q_exit_c <= 95 and tranche_q >= 1:
                    qx = Fraction(q_exit_c, 100)
                    signals.append(
                        FastSignal(
                            pillar="tier0_pmus_5m_exit_mm",
                            tier=0,
                            venue=VenueKind.PMUS,
                            instrument_id=f"{c.instrument_id}-5mExitMM",
                            event_id=c.event_id,
                            description=f"0%-FEE PMUS 5M EXIT MM: Offer {tranche_q} {c.instrument_id}@{float(qx):.2f} (cost ${entry_cost:.2f}, 5Hz fair {p_mod:.2f}, mkt {p_bid_c}/{p_ask_c}c!)",
                            hours_to_expiry=hrs,
                            capital_usd=round(tranche_q * float(qx), 2),
                            velocity_score=2640.0 + (float(qx) - entry_cost) * 100.0,
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.PMUS, instrument_id=c.instrument_id, side="sell_yes",
                                    quantity=Fraction(tranche_q), limit_price=qx, time_in_force="gtc",
                                    post_only=False, strategy_tag="tier0_pmus_5m_exit_mm", reduce_only=True,
                                ),
                            ),
                            metadata={"event_id": c.event_id, "p_mod": round(p_mod, 4), "asset": c.asset},
                        )
                    )
            else:
                if (c.instrument_id, "buy_yes") in active_sides:
                    continue
                entry_yes_c = int(round((1.0 - entry_cost) * 100))
                max_exit_c = min(p_ask_c - 1, entry_yes_c - 3, mod_c - 2)
                q_exit_c = min(max_exit_c, max(p_bid_c + 1, mod_c - 5))
                if 5 <= q_exit_c < p_ask_c and tranche_q >= 1:
                    qx = Fraction(q_exit_c, 100)
                    signals.append(
                        FastSignal(
                            pillar="tier0_pmus_5m_exit_mm",
                            tier=0,
                            venue=VenueKind.PMUS,
                            instrument_id=f"{c.instrument_id}-5mExitMM",
                            event_id=c.event_id,
                            description=f"0%-FEE PMUS 5M EXIT MM: Bid {tranche_q} {c.instrument_id}@{float(qx):.2f} (short@{entry_yes_c}c, 5Hz fair {p_mod:.2f}, mkt {p_bid_c}/{p_ask_c}c!)",
                            hours_to_expiry=hrs,
                            capital_usd=round(tranche_q * float(qx), 2),
                            velocity_score=2640.0 + (entry_yes_c - q_exit_c),
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.PMUS, instrument_id=c.instrument_id, side="buy_yes",
                                    quantity=Fraction(tranche_q), limit_price=qx, time_in_force="gtc",
                                    post_only=False, strategy_tag="tier0_pmus_5m_exit_mm", reduce_only=True,
                                ),
                            ),
                            metadata={"event_id": c.event_id, "p_mod": round(p_mod, 4), "asset": c.asset},
                        )
                    )
            continue

        if not (90.0 <= secs_left <= 285.0):
            continue
        if float(event_exposures.get((VenueKind.PMUS, c.event_id), Fraction(0))) >= max(12.0, pmus_eq * 0.16):
            continue
        sprd = float(c.book.best_ask - c.book.best_bid)
        if sprd < 0.06:
            continue
        p_mid = float((c.book.best_bid + c.book.best_ask) / 2)
        # Safety gate: ONLY quote wide 5m books when 5Hz CFB model agrees within 12c of market mid!
        if abs(p_mod - p_mid) > 0.12:
            continue
        p_anchor = 0.5 * p_mod + 0.5 * p_mid
        if not (0.12 <= p_anchor <= 0.88):
            continue
        anc_c = int(round(p_anchor * 100))
        edge_c = 10 if is_macro_shock_buffer_window(now_ms) else (5 if vol >= 1.80 else 4)
        orders_5m: list[LiveOrderRequest] = []
        pd_map5 = portfolio_delta_1pct or {}
        d_asset = float(pd_map5.get(c.asset, 0.0))
        c_sum5 = sum(float(pd_map5.get(sym, 0.0)) for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE")) if c.asset in ("BTC", "ETH", "SOL", "XRP", "DOGE") else d_asset
        p_brk5 = (breakout_paused_sides or {}).get(c.asset, set())
        allow_buy = d_asset < 12.0 and c_sum5 < 12.0 and ("buy_yes" not in p_brk5)
        allow_sell = d_asset > -12.0 and c_sum5 > -12.0 and ("sell_yes" not in p_brk5)
        q_bid_c = min(p_ask_c - 1, anc_c - edge_c)
        if allow_buy and (c.instrument_id, "buy_yes") not in active_sides and q_bid_c >= max(8, p_bid_c) and q_bid_c < p_ask_c:
            qb = Fraction(q_bid_c, 100)
            qty_b = min(12, max(2, int((pmus_cash * 0.05) / float(qb))))
            if qty_b * float(qb) >= 1.05:
                orders_5m.append(
                    LiveOrderRequest(
                        venue=VenueKind.PMUS, instrument_id=c.instrument_id, side="buy_yes",
                        quantity=Fraction(qty_b), limit_price=qb, time_in_force="gtc",
                        post_only=False, strategy_tag="tier1_pmus_5m_mm",
                    )
                )
        q_ask_c = max(p_bid_c + 1, anc_c + edge_c)
        if allow_sell and (c.instrument_id, "sell_yes") not in active_sides and q_ask_c <= min(92, p_ask_c) and q_ask_c > p_bid_c and (not orders_5m or q_ask_c > q_bid_c):
            qa = Fraction(q_ask_c, 100)
            qty_a = min(12, max(2, int((pmus_cash * 0.05) / (1.0 - float(qa)))))
            if qty_a * (1.0 - float(qa)) >= 1.05:
                orders_5m.append(
                    LiveOrderRequest(
                        venue=VenueKind.PMUS, instrument_id=c.instrument_id, side="sell_yes",
                        quantity=Fraction(qty_a), limit_price=qa, time_in_force="gtc",
                        post_only=False, strategy_tag="tier1_pmus_5m_mm",
                    )
                )
        if orders_5m:
            hrs = max(0.01, secs_left / 3600.0)
            cap = max(float(o.quantity * (o.limit_price if o.side == "buy_yes" else (Fraction(1) - o.limit_price))) for o in orders_5m)
            signals.append(
                FastSignal(
                    pillar="tier1_pmus_5m_mm",
                    tier=1,
                    venue=VenueKind.PMUS,
                    instrument_id=c.instrument_id,
                    event_id=c.event_id,
                    description=f"0%-FEE PMUS 5M MICRO-MM {c.instrument_id} (mkt {p_bid_c}/{p_ask_c}c vs 5Hz anchor {p_anchor:.2f}, >=+{edge_c}c edge!)",
                    hours_to_expiry=hrs,
                    capital_usd=round(cap, 2),
                    velocity_score=(0.04 / max(0.12, min(p_anchor, 1.0 - p_anchor))) / max(0.02, hrs) + 60.0,
                    orders=tuple(orders_5m),
                    metadata={"event_id": c.event_id, "p_anchor": round(p_anchor, 4), "asset": c.asset},
                )
            )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def find_stale_resting_pmus_quotes(
    *,
    resting_quotes: dict[str, dict[str, Any]],
    contracts: dict[tuple[VenueKind, str], TrackedContract],
    positions: dict[tuple[VenueKind, str], Fraction],
    now_ms: int,
    now_mono: float,
    max_age_sec: float = 40.0,
    live_spots: dict[str, float] | None = None,
    live_vols: dict[str, float] | None = None,
) -> list[tuple[str, str, str]]:
    """Wave 12/13 Sub-Second Adverse-Selection Shield for resting 0%-fee PMUS quotes (Kalshi-anchored & 5m CFB-anchored).

    Returns `[(order_id, market_slug, reason), ...]` to cancel IMMEDIATELY via `cancel_pmus_order` when
    live anchor fair moves within `1.5-2.0c` (entry) or `1.0c` (exit) of our PMUS quote, anchor widens >4c,
    position fills/closes, near expiry, or quote exceeds max age.
    """
    to_cancel: list[tuple[str, str, str]] = []
    for oid, q in list(resting_quotes.items()):
        slug = str(q.get("instrument_id") or "")
        side = str(q.get("side") or "")
        px = float(q.get("limit_price") or 0.0)
        tag = str(q.get("tag") or "")
        k_anchor = str(q.get("k_anchor") or "")
        created_mono = float(q.get("created_mono") or 0.0)

        # Wave 19/28 Queue-Priority-Preserving Age Ceilings (healthy 5Hz-shielded quotes keep front-of-book queue priority!)
        if tag in ("tier1_pmus_5m_mm", "tier0_pmus_5m_exit_mm"):
            age_lim = 35.0
        elif tag in ("tier0_pmus_kalshi_exit_mm", "tier0_pmus_1h_standalone_exit_mm"):
            age_lim = max(max_age_sec, 120.0 if tag == "tier0_pmus_kalshi_exit_mm" else 90.0)
        elif tag in ("tier1_pmus_kalshi_mm", "tier1_pmus_kalshi_mm_l2"):
            age_lim = max(max_age_sec, 75.0)
        else:
            age_lim = max_age_sec
        if now_mono - created_mono >= age_lim:
            to_cancel.append((oid, slug, "max_age"))
            continue

        pos_qty = abs(float(positions.get((VenueKind.PMUS, slug), Fraction(0))))
        if tag in ("tier1_pmus_kalshi_mm", "tier1_pmus_kalshi_mm_l2", "tier1_same_expiry_convergence_mm", "tier1_pmus_5m_mm") and pos_qty >= 1.0:
            to_cancel.append((oid, slug, "entry_filled"))
            continue
        if tag in ("tier0_pmus_kalshi_exit_mm", "tier0_pmus_5m_exit_mm", "tier0_pmus_1h_standalone_exit_mm") and pos_qty < 1.0:
            to_cancel.append((oid, slug, "exit_filled"))
            continue

        pc = contracts.get((VenueKind.PMUS, slug))

        # Wave 18/25/27 UNIVERSAL 5Hz CFB SPOT PREDICTIVE CANCEL SHIELD — runs FIRST across ALL PMUS quotes
        # (including tier1_ladder_interp_mm, tier1_same_expiry_convergence_mm, tier0_portfolio_delta_hedge, L1/L2 Kalshi MM, and exits!)
        if pc is not None and tag != "tier1_pmus_5m_mm":
            spot_q = float(q.get("spot_at_quote") or 0.0)
            sp_now = (live_spots or {}).get(pc.asset)
            vl_now = (live_vols or {}).get(pc.asset)
            if spot_q > 0 and sp_now and vl_now and pc.strike > 0:
                s_left_q = max(10.0, (pc.expiry_ms - now_ms) / 1000.0)
                d_bs = digital_delta_per_dollar(strike=pc.strike, spot=spot_q, sigma_ann=max(0.50, vl_now), secs_left=s_left_q)
                d_prob_5hz = d_bs * (sp_now - spot_q)
                lead_thr = 0.012 if tag in ("tier1_pmus_kalshi_mm", "tier1_pmus_kalshi_mm_l2", "tier1_ladder_interp_mm", "tier1_same_expiry_convergence_mm") else 0.018
                if side == "sell_yes" and d_prob_5hz >= lead_thr:
                    to_cancel.append((oid, slug, f"cfb_5hz_lead_ask(dP={d_prob_5hz:+.3f})"))
                    continue
                if side == "buy_yes" and d_prob_5hz <= -lead_thr:
                    to_cancel.append((oid, slug, f"cfb_5hz_lead_bid(dP={d_prob_5hz:+.3f})"))
                    continue

        if tag == "tier0_portfolio_delta_hedge":
            if pc is None or (pc.expiry_ms - now_ms) < 180_000 or (now_mono - created_mono) >= 30.0:
                to_cancel.append((oid, slug, "pmus_delta_hedge_refresh"))
            continue

        if tag in ("tier1_ladder_interp_mm", "tier1_same_expiry_convergence_mm"):
            if pos_qty >= 1.0 or (now_mono - created_mono) >= 35.0 or (pc is not None and (pc.expiry_ms - now_ms) < 75_000):
                to_cancel.append((oid, slug, "interp_done_or_age"))
                continue
            lo_v = VenueKind.KALSHI if str(q.get("lo_venue") or "") == "kalshi" else VenueKind.PMUS
            hi_v = VenueKind.KALSHI if str(q.get("hi_venue") or "") == "kalshi" else VenueKind.PMUS
            cl_p = contracts.get((lo_v, str(q.get("lo_id") or "")))
            ch_p = contracts.get((hi_v, str(q.get("hi_id") or "")))
            if (
                cl_p is None or ch_p is None
                or cl_p.book is None or ch_p.book is None
                or cl_p.book.best_bid is None or cl_p.book.best_ask is None
                or ch_p.book.best_bid is None or ch_p.book.best_ask is None
            ):
                to_cancel.append((oid, slug, "interp_anchor_missing"))
                continue
            ml = float((cl_p.book.best_bid + cl_p.book.best_ask) / 2)
            mh = float((ch_p.book.best_bid + ch_p.book.best_ask) / 2)
            w_hi = float(q.get("w_hi") or 0.5)
            p_int = max(mh, min(ml, ml + w_hi * (mh - ml)))
            if side == "buy_yes" and px > p_int - 0.015:
                to_cancel.append((oid, slug, f"adverse_interp_bid({px:.2f}>{p_int-0.015:.2f})"))
            elif side == "sell_yes" and px < p_int + 0.015:
                to_cancel.append((oid, slug, f"adverse_interp_ask({px:.2f}<{p_int+0.015:.2f})"))
            continue

        if pc is None or (tag in ("tier1_pmus_kalshi_mm", "tier1_pmus_kalshi_mm_l2", "tier1_pmus_5m_mm") and (pc.expiry_ms - now_ms) < 75_000):
            to_cancel.append((oid, slug, "near_expiry"))
            continue

        # Wave 13/17/28: 5Hz CFB spot shield for PMUS 5m entry/exit AND standalone 1h/15m exit quotes!
        if tag in ("tier1_pmus_5m_mm", "tier0_pmus_5m_exit_mm", "tier0_pmus_1h_standalone_exit_mm"):
            sp = (live_spots or {}).get(pc.asset)
            vl = (live_vols or {}).get(pc.asset)
            if not sp or not vl:
                to_cancel.append((oid, slug, "cfb_missing"))
                continue
            p_mod, _ = asian_twap_binary_fair_prob(
                strike=pc.strike, spot=sp, sigma_ann=vl,
                secs_left=max(1.0, (pc.expiry_ms - now_ms) / 1000.0),
                observed_final_60s=None, vol_haircut=0.92,
            )
            cush_5m = 0.010 if tag in ("tier0_pmus_5m_exit_mm", "tier0_pmus_1h_standalone_exit_mm") else 0.020
            lbl_5m = "adverse_standalone_exit" if tag == "tier0_pmus_1h_standalone_exit_mm" else "adverse_5m"
            if side == "buy_yes" and px > p_mod - cush_5m:
                to_cancel.append((oid, slug, f"{lbl_5m}_bid({px:.2f}>{p_mod - cush_5m:.2f})"))
            elif side == "sell_yes" and px < p_mod + cush_5m:
                to_cancel.append((oid, slug, f"{lbl_5m}_ask({px:.2f}<{p_mod + cush_5m:.2f})"))
            continue

        kc = contracts.get((VenueKind.KALSHI, k_anchor))
        if kc is None or kc.book is None or kc.book.best_bid is None or kc.book.best_ask is None:
            to_cancel.append((oid, slug, "k_anchor_missing"))
            continue
        if float(kc.book.best_ask - kc.book.best_bid) > 0.04:
            to_cancel.append((oid, slug, "k_anchor_wide"))
            continue

        p_k_mid = float((kc.book.best_bid + kc.book.best_ask) / 2)
        vl_k = float((live_vols or {}).get(pc.asset, 1.0))
        if is_macro_shock_buffer_window(now_ms) and tag in ("tier1_pmus_kalshi_mm", "tier1_pmus_kalshi_mm_l2"):
            min_cushion = 0.060
        else:
            min_cushion = (0.025 if vl_k >= 1.70 else 0.018) if tag in ("tier1_pmus_kalshi_mm", "tier1_pmus_kalshi_mm_l2") else 0.010
        if side == "buy_yes" and px > p_k_mid - min_cushion:
            to_cancel.append((oid, slug, f"adverse_pmus_bid({px:.2f}>{p_k_mid - min_cushion:.2f})"))
        elif side == "sell_yes" and px < p_k_mid + min_cushion:
            to_cancel.append((oid, slug, f"adverse_pmus_ask({px:.2f}<{p_k_mid + min_cushion:.2f})"))

    return to_cancel


def find_orphan_exchange_orders(
    *,
    open_orders: dict[VenueKind, list[dict[str, Any]]],
    tracked_pmus_quotes: dict[str, dict[str, Any]],
    tracked_kalshi_quotes: dict[str, dict[str, Any]],
    contracts: dict[tuple[VenueKind, str], TrackedContract],
    now_mono: float,
    prune_grace_sec: float = 12.0,
    recently_canceled_pmus: set[str] | None = None,
) -> tuple[list[tuple[str, str]], list[tuple[str, int]], list[str], list[str]]:
    """Wave 19 Vector-1: Surgical Exchange-Reconciled Orphan Sweeper & Dead-Quote Pruner!

    Replaces the blunt 40-second `cancel_all_open_orders` nuke (which destroyed queue priority on healthy
    5Hz-shielded quotes and left boot-time orphans unshielded for 40s!):
      - Returns `(pmus_orphans, kalshi_orphans, dead_pmus_ids, dead_kalshi_ids)`:
        * `pmus_orphans`: `[(order_id, market_slug), ...]` open on PMUS but NOT in `tracked_pmus_quotes`
        * `kalshi_orphans`: `[(order_id, exchange_index), ...]` open on Kalshi but NOT in `tracked_kalshi_quotes`
        * `dead_pmus_ids` / `dead_kalshi_ids`: tracked quotes >= `prune_grace_sec` old that are NO LONGER open
          on the exchange (filled/expired -> free up `active_*_sides` slots cleanly!).
    """
    pmus_open = open_orders.get(VenueKind.PMUS) or []
    kalshi_open = open_orders.get(VenueKind.KALSHI) or []

    recent_pm = recently_canceled_pmus or set()
    live_pmus_ids: set[str] = set()
    pmus_orphans: list[tuple[str, str]] = []
    for o in pmus_open:
        oid = str(o.get("id") or o.get("orderId") or o.get("order_id") or "")
        mslug = str(o.get("marketSlug") or o.get("market_slug") or "")
        if not oid:
            continue
        live_pmus_ids.add(oid)
        if oid not in tracked_pmus_quotes and oid not in recent_pm:
            pmus_orphans.append((oid, mslug))

    live_kalshi_ids: set[str] = set()
    kalshi_orphans: list[tuple[str, int]] = []
    for o in kalshi_open:
        oid = str(o.get("order_id") or o.get("id") or "")
        tkr = str(o.get("ticker") or "")
        if not oid:
            continue
        live_kalshi_ids.add(oid)
        if oid not in tracked_kalshi_quotes:
            tc = contracts.get((VenueKind.KALSHI, tkr))
            ex_idx = int(tc.exchange_index) if tc is not None else int(o.get("exchange_index") or 2)
            kalshi_orphans.append((oid, ex_idx))

    dead_pmus = [
        oid
        for oid, q in tracked_pmus_quotes.items()
        if oid not in live_pmus_ids and (now_mono - float(q.get("created_mono") or 0.0)) >= prune_grace_sec
    ]
    dead_kalshi = [
        oid
        for oid, q in tracked_kalshi_quotes.items()
        if oid not in live_kalshi_ids and (now_mono - float(q.get("created_mono") or 0.0)) >= prune_grace_sec
    ]
    return pmus_orphans, kalshi_orphans, dead_pmus, dead_kalshi


def detect_ladder_interpolation_mm(
    contracts: list[TrackedContract],
    *,
    free_cash: dict[VenueKind, Fraction],
    kalshi_shard_cash: dict[int, Fraction],
    venue_equity: dict[VenueKind, Fraction],
    positions: dict[tuple[VenueKind, str], Fraction],
    event_exposures: dict[tuple[VenueKind, str], Fraction],
    live_vols: dict[str, float],
    now_ms: int,
    active_quote_sides: set[tuple[str, str]] | None = None,
    portfolio_delta_1pct: dict[str, float] | None = None,
    size_mult: float = 1.0,
    breakout_paused_sides: dict[str, set[str]] | None = None,
    live_spots: dict[str, float] | None = None,
) -> list[FastSignal]:
    """Wave 15 Model-Free Cross-Strike Linear-Interpolation 0%-Fee Ladder MM (`tier1_ladder_interp_mm`).

    Works across BOTH Kalshi (`KXNASDAQ100U` 400 strikes, `KXINXU` 60 strikes, `KX*D`) AND PMUS (8-strike hourly
    BTC/ETH/SOL/XRP ladders) with ZERO volatility model:
      - For any wide interior Above strike `K_i` (`spread >= 5c`) bracketed by tight liquid neighbors
        `K_lo < K_i < K_hi` (each spread <= 4c), computes monotonic linear-interpolation fair value:
            p_interp = mid(K_lo) + ((K_i - K_lo) / (K_hi - K_lo)) * (mid(K_hi) - mid(K_lo))
      - Posts passive 0%-fee quotes >= +4c (+5c in storm vol) better than `p_interp`, strictly inside BBO!
    """
    from collections import defaultdict

    clusters: dict[tuple[VenueKind, str, int, int], list[TrackedContract]] = defaultdict(list)
    for c in contracts:
        if (
            c.venue not in (VenueKind.PMUS, VenueKind.KALSHI)
            or c.contract_kind != "above"
            or c.cap_strike is not None
            or (c.price_terms is not None and c.price_terms.upper is not None)
            or c.book is None
            or not c.book.executable
            or c.book.best_bid is None
            or c.book.best_ask is None
            or c.strike <= 0
            or c.expiry_ms <= now_ms + 120_000
            or "-updown-1h-" in c.instrument_id.lower()
        ):
            continue
        clusters[(c.venue, c.asset, c.expiry_ms // 10_000, c.exchange_index)].append(c)

    active_sides = active_quote_sides or set()
    signals: list[FastSignal] = []

    for (venue, asset, _exp_b, ex_idx), cl in clusters.items():
        if len(cl) < 3:
            continue
        avail_cash = (
            float(kalshi_shard_cash.get(ex_idx, free_cash.get(VenueKind.KALSHI, Fraction(0))))
            if venue is VenueKind.KALSHI
            else float(free_cash.get(venue, Fraction(0)))
        )
        v_tot = float(venue_equity.get(venue, Fraction(0)))
        if avail_cash < 2.0 or v_tot < 4.0:
            continue
        aboves = sorted(cl, key=lambda x: x.strike)
        vol = float(live_vols.get(asset, 1.0))
        macro_shk = is_macro_shock_buffer_window(now_ms)
        eff_im = max(0.0, min(1.35, float(size_mult)))
        if eff_im <= 0.01:
            continue
        edge_c = 10 if macro_shk else (5 if (asset not in ("SPX", "NDX") and (vol >= 1.70 or vol < 1.00)) else 4)
        if eff_im < 0.99 and not macro_shk:
            edge_c += 1
        max_interp_q = max(2, int(round((8 if (macro_shk or (asset not in ("SPX", "NDX") and vol < 1.00)) else 12) * eff_im)))

        for i in range(1, len(aboves) - 1):
            c_mid = aboves[i]
            c_lo = aboves[i - 1]
            c_hi = aboves[i + 1]
            if not (c_lo.strike < c_mid.strike < c_hi.strike):
                continue
            b_m, b_l, b_h = c_mid.book, c_lo.book, c_hi.book
            if (
                b_m is None or b_l is None or b_h is None
                or b_m.best_bid is None or b_m.best_ask is None
                or b_l.best_bid is None or b_l.best_ask is None
                or b_h.best_bid is None or b_h.best_ask is None
            ):
                continue
            # Only quote wide interior strikes (>= 5c spread) anchored by crisp tight neighbors (<= 4c each!)
            if float(b_m.best_ask - b_m.best_bid) < 0.05:
                continue
            if float(b_l.best_ask - b_l.best_bid) > 0.04 or float(b_h.best_ask - b_h.best_bid) > 0.04:
                continue
            if abs(float(positions.get((venue, c_mid.instrument_id), Fraction(0)))) >= 1.0:
                continue
            ev_used = float(event_exposures.get((venue, c_mid.event_id), Fraction(0)))
            if ev_used >= max(16.0, v_tot * 0.25):
                continue

            mid_lo = float((b_l.best_bid + b_l.best_ask) / 2)
            mid_hi = float((b_h.best_bid + b_h.best_ask) / 2)
            if mid_lo < mid_hi - 0.005:
                continue  # Neighbors inverted -> monotonicity arb handles it!
            w_hi = (c_mid.strike - c_lo.strike) / (c_hi.strike - c_lo.strike)
            p_interp = max(mid_hi, min(mid_lo, mid_lo + w_hi * (mid_hi - mid_lo)))
            if not (0.10 <= p_interp <= 0.90):
                continue

            bb_c = int(round(float(b_m.best_bid) * 100))
            ba_c = int(round(float(b_m.best_ask) * 100))
            int_c = int(round(p_interp * 100))
            # Wave 25 Dual-Anchor Consensus on Ladder Interp MM (NEVER quote inside live 5Hz CFB fair!)
            ib_c, ia_c = int_c, int_c
            sp_i = (live_spots or {}).get(asset)
            if sp_i and sp_i > 0 and c_mid.strike > 0 and asset in live_vols:
                p_cfb_i, _ = asian_twap_binary_fair_prob(
                    strike=c_mid.strike, spot=sp_i, sigma_ann=max(0.20, vol),
                    secs_left=max(1.0, (c_mid.expiry_ms - now_ms) / 1000.0),
                    observed_final_60s=None, vol_haircut=0.92,
                )
                cfb_ic = int(round(p_cfb_i * 100))
                ib_c = min(int_c, cfb_ic)
                ia_c = max(int_c, cfb_ic)
            mm_orders: list[LiveOrderRequest] = []
            pd_i = portfolio_delta_1pct or {}
            d_asset = float(pd_i.get(asset, 0.0))
            c_sum_i = sum(float(pd_i.get(sym, 0.0)) for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE")) if asset in ("BTC", "ETH", "SOL", "XRP", "DOGE") else d_asset
            p_brk_i = (breakout_paused_sides or {}).get(asset, set())
            skew_i = max(-3, min(3, int(round(d_asset / 5.0))))
            adj_ib_c = max(8, min(92, ib_c - skew_i))
            adj_ia_c = max(8, min(92, ia_c - skew_i))
            allow_buy = d_asset < 12.0 and c_sum_i < 12.0 and ("buy_yes" not in p_brk_i)
            allow_sell = d_asset > -12.0 and c_sum_i > -12.0 and ("sell_yes" not in p_brk_i)

            max_not_i = min(avail_cash * 0.65, 2.20) if avail_cash < 15.0 else (avail_cash * 0.12)
            tgt_not_i = min(avail_cash * 0.55, 1.50) if avail_cash < 15.0 else (avail_cash * 0.06)
            q_bid_c = min(ba_c - 1, adj_ib_c - edge_c)
            if allow_buy and (c_mid.instrument_id, "buy_yes") not in active_sides and q_bid_c >= max(7, bb_c) and q_bid_c < ba_c:
                qb = Fraction(q_bid_c, 100)
                qty_b = min(max_interp_q, max(2, int(tgt_not_i / float(qb))))
                if qty_b * float(qb) < 1.05 and avail_cash < 15.0:
                    qty_b = min(max_interp_q, max(2, math.ceil(1.06 / float(qb))))
                if qty_b * float(qb) >= 1.05 and qty_b * float(qb) <= max_not_i:
                    mm_orders.append(
                        LiveOrderRequest(
                            venue=venue, instrument_id=c_mid.instrument_id, side="buy_yes",
                            quantity=Fraction(qty_b), limit_price=qb, time_in_force="gtc",
                            post_only=(venue is VenueKind.KALSHI),
                            strategy_tag="tier1_ladder_interp_mm", exchange_index=ex_idx,
                        )
                    )
            q_ask_c = max(bb_c + 1, adj_ia_c + edge_c)
            if (
                allow_sell
                and (c_mid.instrument_id, "sell_yes") not in active_sides
                and q_ask_c <= min(93, ba_c)
                and q_ask_c > bb_c
                and (not mm_orders or q_ask_c > q_bid_c)
            ):
                qa = Fraction(q_ask_c, 100)
                qty_a = min(max_interp_q, max(2, int(tgt_not_i / (1.0 - float(qa)))))
                if qty_a * (1.0 - float(qa)) < 1.05 and avail_cash < 15.0:
                    qty_a = min(max_interp_q, max(2, math.ceil(1.06 / (1.0 - float(qa)))))
                if qty_a * (1.0 - float(qa)) >= 1.05 and qty_a * (1.0 - float(qa)) <= max_not_i:
                    mm_orders.append(
                        LiveOrderRequest(
                            venue=venue, instrument_id=c_mid.instrument_id, side="sell_yes",
                            quantity=Fraction(qty_a), limit_price=qa, time_in_force="gtc",
                            post_only=(venue is VenueKind.KALSHI),
                            strategy_tag="tier1_ladder_interp_mm", exchange_index=ex_idx,
                        )
                    )
            if mm_orders:
                hrs = max(0.01, (c_mid.expiry_ms - now_ms) / 3_600_000.0)
                cap = max(float(o.quantity * (o.limit_price if o.side == "buy_yes" else (Fraction(1) - o.limit_price))) for o in mm_orders)
                signals.append(
                    FastSignal(
                        pillar="tier1_ladder_interp_mm",
                        tier=1,
                        venue=venue,
                        instrument_id=f"{c_mid.instrument_id}-interpMM",
                        event_id=c_mid.event_id,
                        description=f"0%-FEE LADDER INTERP MM {venue.value.upper()} {c_mid.instrument_id} (mkt {bb_c}/{ba_c}c vs interp {p_interp:.2f}, >=+{edge_c}c!)",
                        hours_to_expiry=hrs,
                        capital_usd=round(cap, 2),
                        velocity_score=(0.035 / max(0.10, min(p_interp, 1.0 - p_interp))) / max(0.15, hrs) + 65.0,
                        orders=tuple(mm_orders),
                        metadata={
                            "event_id": c_mid.event_id,
                            "lo_id": c_lo.instrument_id,
                            "hi_id": c_hi.instrument_id,
                            "w_hi": round(w_hi, 6),
                            "p_interp": round(p_interp, 4),
                        },
                    )
                )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def detect_same_expiry_15m_1h_arb(
    contracts: list[TrackedContract],
    *,
    free_cash: dict[VenueKind, Fraction],
    kalshi_shard_cash: dict[int, Fraction],
    now_ms: int,
    max_trade_frac: float = 0.22,
) -> list[FastSignal]:
    """Wave 14/18 Vector-3: Exact Cross-Horizon Same-Expiry (`5m <-> 15m` AND `15m <-> 1h`) Monotonicity Arbitrage!

    Fires 4x every hour (`:10-:15`, `:25-:30`, `:40-:45`, `:55-:00`) whenever shorter & longer horizon contracts
    settle on the EXACT SAME CFB RTI TWAP timestamp (`abs(exp_short - exp_long) <= 3s`):
      - If `K_short <= K_long`: `YES(short) + NO(long) == $1.00` guaranteed!
      - If `K_long <= K_short`: `YES(long) + NO(short) == $1.00` guaranteed!
    Includes anti-glitch ceiling (`edge <= 0.14`) and excludes mismatched single-timestamp `updown-1h` contracts!
    """
    c_short_list = [
        c
        for c in contracts
        if c.venue in (VenueKind.PMUS, VenueKind.KALSHI)
        and c.horizon_tag in ("5m", "15m")
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and c.book is not None
        and c.book.executable
        and c.strike > 0
        and c.expiry_ms > now_ms + 15_000
    ]
    c_long_list = [
        c
        for c in contracts
        if c.venue in (VenueKind.PMUS, VenueKind.KALSHI)
        and c.horizon_tag in ("15m", "1h")
        and "-updown-1h-" not in c.instrument_id
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and c.book is not None
        and c.book.executable
        and c.strike > 0
        and c.expiry_ms > now_ms + 15_000
    ]
    if not c_short_list or not c_long_list:
        return []

    def _avail(c: TrackedContract) -> float:
        if c.venue is VenueKind.KALSHI:
            return float(kalshi_shard_cash.get(c.exchange_index, free_cash.get(VenueKind.KALSHI, Fraction(0))))
        return float(free_cash.get(c.venue, Fraction(0)))

    h_rank = {"5m": 1, "15m": 2, "1h": 3}
    signals: list[FastSignal] = []
    for c15 in c_short_list:
        b15 = c15.book
        if b15 is None:
            continue
        cash15 = _avail(c15)
        if cash15 < 2.0:
            continue
        rem_ms = c15.expiry_ms - now_ms
        min_edge = 0.006 if rem_ms <= 600_000 else 0.008
        hrs = max(0.01, rem_ms / 3_600_000.0)

        for c1h in c_long_list:
            if h_rank.get(c1h.horizon_tag, 0) <= h_rank.get(c15.horizon_tag, 0):
                continue
            if c1h.asset != c15.asset or abs(c1h.expiry_ms - c15.expiry_ms) > 3_000:
                continue
            b1h = c1h.book
            if b1h is None:
                continue
            cash1h = _avail(c1h)
            if cash1h < 2.0:
                continue
            # Wave 29 P0 #1: Exact directional threshold inequality (NEVER accept K_yes > K_no!)
            k15_eff = _effective_above_threshold(c15)
            k1h_eff = _effective_above_threshold(c1h)

            # M1: K_15m <= K_1h -> Buy YES(15m) + Buy NO(1h) pays >= $1.00 guaranteed!
            if (
                k15_eff <= k1h_eff + 1e-9
                and b15.fee_adjusted_ladder.asks and b15.best_ask is not None
                and b1h.fee_adjusted_ladder.bids and b1h.best_bid is not None
            ):
                tot = float(b15.fee_adjusted_ladder.asks[0].price) + (1.0 - float(b1h.fee_adjusted_ladder.bids[0].price))
                edge = 1.0 - tot
                if min_edge <= edge <= 0.14:
                    avail_q = min(float(b15.raw_ladder.asks[0].quantity), float(b1h.raw_ladder.bids[0].quantity))
                    f15 = 0.70 if cash15 < 15.0 else max_trade_frac
                    f1h = 0.70 if cash1h < 15.0 else max_trade_frac
                    if c15.venue is c1h.venue and c15.exchange_index == c1h.exchange_index:
                        max_q = (cash15 * f15) / max(0.05, tot)
                    else:
                        max_q = min(
                            (cash15 * f15) / max(0.02, float(b15.best_ask)),
                            (cash1h * f1h) / max(0.02, 1.0 - float(b1h.best_bid)),
                        )
                    qty_n = int(min(avail_q, max_q))
                    if qty_n >= 2 and qty_n * float(b15.best_ask) >= 1.05 and qty_n * (1.0 - float(b1h.best_bid)) >= 1.05:
                        qty = Fraction(qty_n)
                        l1 = LiveOrderRequest(
                            venue=c15.venue, instrument_id=c15.instrument_id, side="buy_yes",
                            quantity=qty, limit_price=b15.best_ask, time_in_force="ioc",
                            strategy_tag="tier1_same_expiry_15m_1h_arb", exchange_index=c15.exchange_index,
                        )
                        l2 = LiveOrderRequest(
                            venue=c1h.venue, instrument_id=c1h.instrument_id, side="sell_yes",
                            quantity=qty, limit_price=b1h.best_bid, time_in_force="ioc",
                            strategy_tag="tier1_same_expiry_15m_1h_arb", exchange_index=c1h.exchange_index,
                        )
                        legs = (l1, l2) if b15.raw_ladder.asks[0].quantity <= b1h.raw_ladder.bids[0].quantity else (l2, l1)
                        cap = qty_n * tot
                        signals.append(
                            FastSignal(
                                pillar="tier1_same_expiry_15m_1h_arb",
                                tier=1,
                                venue=legs[0].venue,
                                instrument_id=f"{c15.asset}-15m1h-M1-{c1h.strike:.0f}",
                                event_id=c15.event_id,
                                description=f"SAME-EXPIRY 15m<->1h ARB M1: {c15.venue.value.upper()} 15m@{float(b15.best_ask):.2f} + {c1h.venue.value.upper()} NO({c1h.strike:.1f})@{1-float(b1h.best_bid):.2f} = ${tot:.3f} (+{edge*100:.1f}c!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=(qty_n * edge) / (max(0.1, cap) * hrs) + 2250.0,
                                orders=legs,
                                metadata={"net_edge": round(edge, 4), "qty": qty_n},
                            )
                        )

            # M2: K_1h <= K_15m -> Buy YES(1h) + Buy NO(15m) pays >= $1.00 guaranteed!
            if (
                k1h_eff <= k15_eff + 1e-9
                and b1h.fee_adjusted_ladder.asks and b1h.best_ask is not None
                and b15.fee_adjusted_ladder.bids and b15.best_bid is not None
            ):
                tot = float(b1h.fee_adjusted_ladder.asks[0].price) + (1.0 - float(b15.fee_adjusted_ladder.bids[0].price))
                edge = 1.0 - tot
                if min_edge <= edge <= 0.14:
                    avail_q = min(float(b1h.raw_ladder.asks[0].quantity), float(b15.raw_ladder.bids[0].quantity))
                    f15 = 0.70 if cash15 < 15.0 else max_trade_frac
                    f1h = 0.70 if cash1h < 15.0 else max_trade_frac
                    if c15.venue is c1h.venue and c15.exchange_index == c1h.exchange_index:
                        max_q = (cash15 * f15) / max(0.05, tot)
                    else:
                        max_q = min(
                            (cash1h * f1h) / max(0.02, float(b1h.best_ask)),
                            (cash15 * f15) / max(0.02, 1.0 - float(b15.best_bid)),
                        )
                    qty_n = int(min(avail_q, max_q))
                    if qty_n >= 2 and qty_n * float(b1h.best_ask) >= 1.05 and qty_n * (1.0 - float(b15.best_bid)) >= 1.05:
                        qty = Fraction(qty_n)
                        l1 = LiveOrderRequest(
                            venue=c1h.venue, instrument_id=c1h.instrument_id, side="buy_yes",
                            quantity=qty, limit_price=b1h.best_ask, time_in_force="ioc",
                            strategy_tag="tier1_same_expiry_15m_1h_arb", exchange_index=c1h.exchange_index,
                        )
                        l2 = LiveOrderRequest(
                            venue=c15.venue, instrument_id=c15.instrument_id, side="sell_yes",
                            quantity=qty, limit_price=b15.best_bid, time_in_force="ioc",
                            strategy_tag="tier1_same_expiry_15m_1h_arb", exchange_index=c15.exchange_index,
                        )
                        legs = (l1, l2) if b1h.raw_ladder.asks[0].quantity <= b15.raw_ladder.bids[0].quantity else (l2, l1)
                        cap = qty_n * tot
                        signals.append(
                            FastSignal(
                                pillar="tier1_same_expiry_15m_1h_arb",
                                tier=1,
                                venue=legs[0].venue,
                                instrument_id=f"{c15.asset}-15m1h-M2-{c1h.strike:.0f}",
                                event_id=c15.event_id,
                                description=f"SAME-EXPIRY 15m<->1h ARB M2: {c1h.venue.value.upper()} 1h({c1h.strike:.1f})@{float(b1h.best_ask):.2f} + {c15.venue.value.upper()} NO 15m@{1-float(b15.best_bid):.2f} = ${tot:.3f} (+{edge*100:.1f}c!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=(qty_n * edge) / (max(0.1, cap) * hrs) + 2250.0,
                                orders=legs,
                                metadata={"net_edge": round(edge, 4), "qty": qty_n},
                            )
                        )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def detect_same_expiry_convergence_mm(
    contracts: list[TrackedContract],
    *,
    free_cash: dict[VenueKind, Fraction],
    venue_equity: dict[VenueKind, Fraction],
    positions: dict[tuple[VenueKind, str], Fraction],
    event_exposures: dict[tuple[VenueKind, str], Fraction],
    live_vols: dict[str, float],
    live_spots: dict[str, float] | None,
    now_ms: int,
    active_pmus_quote_sides: set[tuple[str, str]] | None = None,
    portfolio_delta_1pct: dict[str, float] | None = None,
    size_mult: float = 1.0,
    breakout_paused_sides: dict[str, set[str]] | None = None,
    entry_cost_band: tuple[float, float] = (0.08, 0.92),
) -> list[FastSignal]:
    """Wave 27 Vector-1: 0%-Fee Same-Expiry (`15m/5m <-> 1h` Ladder) Passive Convergence Maker on PMUS!

    Inside `:45 -> :59` (15m) and `:55 -> :59` (5m), PMUS short-horizon contracts share the EXACT `:00`
    60s-TWAP settlement timestamp with crisp `<= 4c`-wide Kalshi/PMUS `1h` ladders (excluding `-updown-1h-`).
    Interpolates exact model-free convergence fair `p_conv` from bracketing `1h` strikes (preferring crisp
    Kalshi 1h institutional books!), Dual-Anchors with live 5Hz CFB fair (`min/max(p_conv, p_cfb)`), and posts
    0%-fee passive quotes with full <150ms 5Hz CFB lead-cancel shield!
    """
    from collections import defaultdict

    pmus_cash = float(free_cash.get(VenueKind.PMUS, Fraction(0)))
    pmus_eq = float(venue_equity.get(VenueKind.PMUS, Fraction(0)))
    eff_mult = max(0.0, min(1.35, float(size_mult)))
    if pmus_cash < 3.0 or pmus_eq < 5.0 or eff_mult <= 0.01:
        return []

    anchors_by_key: dict[tuple[str, int], list[TrackedContract]] = defaultdict(list)
    for c in contracts:
        if (
            c.venue not in (VenueKind.KALSHI, VenueKind.PMUS)
            or c.horizon_tag != "1h"
            or "-updown-1h-" in c.instrument_id.lower()
            or c.contract_kind != "above"
            or c.cap_strike is not None
            or (c.price_terms is not None and c.price_terms.upper is not None)
            or c.book is None
            or c.book.best_bid is None
            or c.book.best_ask is None
            or c.strike <= 0
            or c.expiry_ms <= now_ms + 90_000
        ):
            continue
        if float(c.book.best_ask - c.book.best_bid) > 0.04:
            continue
        anchors_by_key[(c.asset, c.expiry_ms // 10_000)].append(c)

    if not anchors_by_key:
        return []

    active_sides = active_pmus_quote_sides or set()
    macro_shk = is_macro_shock_buffer_window(now_ms)
    pd_map = portfolio_delta_1pct or {}
    signals: list[FastSignal] = []

    for c_short in contracts:
        if (
            c_short.venue is not VenueKind.PMUS
            or c_short.horizon_tag not in ("5m", "15m")
            or c_short.contract_kind != "above"
            or c_short.cap_strike is not None
            or c_short.book is None
            or not c_short.book.executable
            or c_short.book.best_bid is None
            or c_short.book.best_ask is None
            or c_short.strike <= 0
        ):
            continue
        secs_left = (c_short.expiry_ms - now_ms) / 1000.0
        if secs_left < 90.0 or secs_left > 920.0:
            continue
        if abs(float(positions.get((VenueKind.PMUS, c_short.instrument_id), Fraction(0)))) >= 1.0:
            continue
        if float(c_short.book.best_ask - c_short.book.best_bid) < 0.05:
            continue
        ev_used = float(event_exposures.get((VenueKind.PMUS, c_short.event_id), Fraction(0)))
        if ev_used >= max(16.0, pmus_eq * 0.25):
            continue

        cands = [
            a for a in anchors_by_key.get((c_short.asset, c_short.expiry_ms // 10_000), [])
            if abs(a.expiry_ms - c_short.expiry_ms) <= 3_000
        ]
        if len(cands) < 2:
            continue
        kal_cands = sorted((a for a in cands if a.venue is VenueKind.KALSHI), key=lambda x: x.strike)
        pool = kal_cands if (len(kal_cands) >= 2 and kal_cands[0].strike <= c_short.strike <= kal_cands[-1].strike) else sorted(cands, key=lambda x: x.strike)
        c_lo = max((a for a in pool if a.strike <= c_short.strike), key=lambda x: x.strike, default=None)
        c_hi = min((a for a in pool if a.strike >= c_short.strike), key=lambda x: x.strike, default=None)
        if c_lo is None or c_hi is None or c_lo.book is None or c_hi.book is None:
            continue
        if c_lo.book.best_bid is None or c_lo.book.best_ask is None or c_hi.book.best_bid is None or c_hi.book.best_ask is None:
            continue
        ml = float((c_lo.book.best_bid + c_lo.book.best_ask) / 2)
        mh = float((c_hi.book.best_bid + c_hi.book.best_ask) / 2)
        if ml < mh - 0.005:
            continue
        if c_hi.strike > c_lo.strike:
            w_hi = (c_short.strike - c_lo.strike) / (c_hi.strike - c_lo.strike)
            p_conv = max(mh, min(ml, ml + w_hi * (mh - ml)))
        else:
            w_hi = 0.0
            p_conv = ml
        if not (0.10 <= p_conv <= 0.90):
            continue

        vol = float(live_vols.get(c_short.asset, 1.0))
        conv_c = int(round(p_conv * 100))
        cb_c, ca_c = conv_c, conv_c
        sp_s = (live_spots or {}).get(c_short.asset)
        if sp_s and sp_s > 0 and c_short.asset in live_vols:
            p_cfb_s, _ = asian_twap_binary_fair_prob(
                strike=c_short.strike, spot=sp_s, sigma_ann=max(0.30, vol),
                secs_left=secs_left, observed_final_60s=None, vol_haircut=0.92,
            )
            cfb_sc = int(round(p_cfb_s * 100))
            cb_c = min(conv_c, cfb_sc)
            ca_c = max(conv_c, cfb_sc)

        edge_c = 10 if macro_shk else (5 if (vol >= 1.70 or vol < 1.00) else 4)
        if eff_mult < 0.99 and not macro_shk:
            edge_c += 1
        max_q = max(2, int(round((8 if (macro_shk or vol < 1.00) else 12) * eff_mult)))

        d_asset = float(pd_map.get(c_short.asset, 0.0))
        c_sum = sum(float(pd_map.get(sym, 0.0)) for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE")) if c_short.asset in ("BTC", "ETH", "SOL", "XRP", "DOGE") else d_asset
        p_brk = (breakout_paused_sides or {}).get(c_short.asset, set())
        skew_c = max(-2, min(2, int(round(d_asset / 6.0))))
        adj_b = max(8, min(92, cb_c - skew_c))
        adj_a = max(8, min(92, ca_c - skew_c))
        allow_buy = d_asset < 12.0 and c_sum < 12.0 and ("buy_yes" not in p_brk)
        allow_sell = d_asset > -12.0 and c_sum > -12.0 and ("sell_yes" not in p_brk)

        bb_c = int(round(float(c_short.book.best_bid) * 100))
        ba_c = int(round(float(c_short.book.best_ask) * 100))
        mm_orders: list[LiveOrderRequest] = []
        q_bid_c = min(ba_c - 1, adj_b - edge_c)
        if allow_buy and (c_short.instrument_id, "buy_yes") not in active_sides and q_bid_c >= max(7, bb_c) and q_bid_c < ba_c:
            qb = Fraction(q_bid_c, 100)
            qty_b = min(max_q, max(2, int((pmus_cash * 0.05) / float(qb))))
            if 1.05 <= qty_b * float(qb) <= pmus_cash * 0.10:
                mm_orders.append(
                    LiveOrderRequest(
                        venue=VenueKind.PMUS, instrument_id=c_short.instrument_id, side="buy_yes",
                        quantity=Fraction(qty_b), limit_price=qb, time_in_force="gtc",
                        post_only=False, strategy_tag="tier1_same_expiry_convergence_mm",
                    )
                )
        q_ask_c = max(bb_c + 1, adj_a + edge_c)
        if allow_sell and (c_short.instrument_id, "sell_yes") not in active_sides and q_ask_c <= min(93, ba_c) and q_ask_c > bb_c and (not mm_orders or q_ask_c > q_bid_c):
            qa = Fraction(q_ask_c, 100)
            qty_a = min(max_q, max(2, int((pmus_cash * 0.05) / (1.0 - float(qa)))))
            if 1.05 <= qty_a * (1.0 - float(qa)) <= pmus_cash * 0.10:
                mm_orders.append(
                    LiveOrderRequest(
                        venue=VenueKind.PMUS, instrument_id=c_short.instrument_id, side="sell_yes",
                        quantity=Fraction(qty_a), limit_price=qa, time_in_force="gtc",
                        post_only=False, strategy_tag="tier1_same_expiry_convergence_mm",
                    )
                )
        if mm_orders:
            hrs = max(0.01, secs_left / 3600.0)
            cap = max(float(o.quantity * (o.limit_price if o.side == "buy_yes" else (Fraction(1) - o.limit_price))) for o in mm_orders)
            signals.append(
                FastSignal(
                    pillar="tier1_same_expiry_convergence_mm",
                    tier=1,
                    venue=VenueKind.PMUS,
                    instrument_id=f"{c_short.instrument_id}-convMM",
                    event_id=c_short.event_id,
                    description=f"0%-FEE SAME-EXPIRY CONVERGENCE MM {c_short.instrument_id} ({c_short.horizon_tag}<->1h, mkt {bb_c}/{ba_c}c vs 1h-conv {p_conv:.2f}, >=+{edge_c}c!)",
                    hours_to_expiry=hrs,
                    capital_usd=round(cap, 2),
                    velocity_score=(0.045 / max(0.10, min(p_conv, 1.0 - p_conv))) / max(0.04, hrs) + 95.0,
                    orders=tuple(mm_orders),
                    metadata={
                        "event_id": c_short.event_id,
                        "lo_id": c_lo.instrument_id,
                        "hi_id": c_hi.instrument_id,
                        "lo_venue": c_lo.venue.value,
                        "hi_venue": c_hi.venue.value,
                        "w_hi": round(w_hi, 6),
                        "p_conv": round(p_conv, 4),
                    },
                )
            )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def _find_range_above_pair(
    r: TrackedContract,
    aboves: list[TrackedContract],
) -> tuple[TrackedContract, TrackedContract] | None:
    """Match Range[K1, K2) to exact paired Above(K1) & Above(K2) contracts to exact CFB settlement quantum."""
    if r.cap_strike is None or r.strike <= 0 or r.cap_strike <= r.strike:
        return None
    quantum = 0.0001 if r.strike < 10.0 else 0.01
    tol_lo = max(quantum * 2.5, r.strike * 0.00005)
    tol_hi = max(quantum * 2.5, r.cap_strike * 0.00005)
    a1 = next(
        (
            a
            for a in aboves
            if abs((r.strike - quantum) - a.strike) <= tol_lo
            or abs(r.strike - a.strike) <= tol_lo * 0.5
        ),
        None,
    )
    a2 = next(
        (
            a
            for a in aboves
            if abs(r.cap_strike - a.strike) <= tol_hi
            or abs((r.cap_strike + quantum) - a.strike) <= tol_hi * 0.5
        ),
        None,
    )
    if a1 is None or a2 is None or a1.strike >= a2.strike:
        return None
    return a1, a2


def detect_pmus_standalone_exit_mm(
    contracts: list[TrackedContract],
    *,
    positions: dict[tuple[VenueKind, str], Fraction],
    position_details: dict[tuple[VenueKind, str], PositionDetail],
    live_spots: dict[str, float],
    live_vols: dict[str, float],
    fresh_spot_mono: dict[str, float],
    now_ms: int,
    now_mono: float,
    active_pmus_quote_sides: set[tuple[str, str]] | None = None,
    kalshi_exit_slugs: set[str] | None = None,
    locked_above_qty: dict[str, int] | None = None,
) -> list[FastSignal]:
    """Wave 28 Item-3: Standalone 5Hz-Anchored 0%-Fee Exit MM (`tier0_pmus_1h_standalone_exit_mm`)!

    Manages EVERY open PMUS `15m`/`1h` position that lacks an exact Kalshi anchor match (e.g. `-updown-1h-`,
    off-grid strikes like `cpcxrp-0p88`, or wide-Kalshi books!). Anchors to live 5Hz CFB fair with
    Pre-Settlement <=600s/<=300s Cash-Recycle Decay so trapped winners recycle into liquid cash at 0% fee
    instead of riding unhedged into expiry! Strictly preserves locked risk-free triangle legs!
    """
    active_sides = active_pmus_quote_sides or set()
    covered = kalshi_exit_slugs or set()
    lk_map = locked_above_qty or {}
    signals: list[FastSignal] = []

    for c in contracts:
        if (
            c.venue is not VenueKind.PMUS
            or c.horizon_tag not in ("15m", "1h")
            or c.contract_kind != "above"
            or c.book is None
            or not c.book.executable
            or c.book.best_bid is None
            or c.book.best_ask is None
            or c.strike <= 0
            or c.instrument_id in covered
        ):
            continue
        pos_q = float(positions.get((VenueKind.PMUS, c.instrument_id), Fraction(0)))
        if abs(pos_q) < 1.0:
            continue
        rem_abs = max(0.0, abs(pos_q) - float(lk_map.get(c.instrument_id, 0)))
        if rem_abs < 1.0:
            continue
        pdet = position_details.get((VenueKind.PMUS, c.instrument_id))
        if pdet is None:
            continue
        secs_left = (c.expiry_ms - now_ms) / 1000.0
        if secs_left < 60.0 or secs_left > 5400.0:
            continue
        sp = live_spots.get(c.asset)
        vl = live_vols.get(c.asset)
        if not sp or not vl or sp <= 0 or (now_mono - fresh_spot_mono.get(c.asset, 0.0)) > 6.0:
            continue

        p_fair, _ = asian_twap_binary_fair_prob(
            strike=c.strike,
            spot=sp,
            sigma_ann=max(0.30, vl),
            secs_left=secs_left,
            observed_final_60s=None,
            vol_haircut=0.92,
        )
        fair_c = int(round(p_fair * 100))
        p_bid_c = int(round(float(c.book.best_bid) * 100))
        p_ask_c = int(round(float(c.book.best_ask) * 100))
        entry_cost = float(pdet.avg_entry_price)
        tranche_q = min(45, int(rem_abs))
        pre_settle = secs_left <= 600.0
        near_end = secs_left <= 300.0
        req_profit_c = 1 if near_end else (2 if pre_settle else 3)
        req_fair_c = 1 if pre_settle else 2
        hrs = max(0.01, secs_left / 3600.0)

        if pos_q > 0:
            if (c.instrument_id, "sell_yes") in active_sides:
                continue
            is_deep_win = (p_fair >= 0.92 and entry_cost <= 0.90) or (pre_settle and p_fair >= 0.88 and entry_cost <= 0.85)
            min_exit_c = (
                max(p_bid_c + 1, 89 if (pre_settle and p_fair < 0.92) else 93, fair_c)
                if is_deep_win
                else max(p_bid_c + 1, int(round(entry_cost * 100)) + req_profit_c, fair_c + req_fair_c)
            )
            q_exit_c = max(min_exit_c, min(p_ask_c - 1, min(98, fair_c + (2 if (is_deep_win or pre_settle) else 5))))
            if p_bid_c < q_exit_c <= 98 and tranche_q >= 1:
                qx = Fraction(q_exit_c, 100)
                signals.append(
                    FastSignal(
                        pillar="tier0_pmus_1h_standalone_exit_mm",
                        tier=0,
                        venue=VenueKind.PMUS,
                        instrument_id=f"{c.instrument_id}-saExitMM",
                        event_id=c.event_id,
                        description=f"0%-FEE PMUS STANDALONE EXIT MM: Offer {tranche_q} {c.instrument_id}@{float(qx):.2f} (cost ${entry_cost:.2f}, 5Hz fair {p_fair:.2f}, mkt {p_bid_c}/{p_ask_c}c!)",
                        hours_to_expiry=hrs,
                        capital_usd=round(tranche_q * float(qx), 2),
                        velocity_score=2620.0 + (float(qx) - entry_cost) * 100.0,
                        orders=(
                            LiveOrderRequest(
                                venue=VenueKind.PMUS, instrument_id=c.instrument_id, side="sell_yes",
                                quantity=Fraction(tranche_q), limit_price=qx, time_in_force="gtc",
                                post_only=False, strategy_tag="tier0_pmus_1h_standalone_exit_mm", reduce_only=True,
                            ),
                        ),
                        metadata={"event_id": c.event_id, "p_fair": round(p_fair, 4)},
                    )
                )
        else:
            if (c.instrument_id, "buy_yes") in active_sides:
                continue
            entry_yes_c = int(round((1.0 - entry_cost) * 100))
            is_deep_win = (p_fair <= 0.08 and entry_cost <= 0.90) or (pre_settle and p_fair <= 0.12 and entry_cost <= 0.85)
            max_exit_c = (
                min(p_ask_c - 1, 11 if (pre_settle and p_fair > 0.08) else 7, fair_c)
                if is_deep_win
                else min(p_ask_c - 1, entry_yes_c - req_profit_c, fair_c - req_fair_c)
            )
            q_exit_c = min(max_exit_c, max(p_bid_c + 1, max(2, fair_c - (2 if (is_deep_win or pre_settle) else 5))))
            if 2 <= q_exit_c < p_ask_c and tranche_q >= 1:
                qx = Fraction(q_exit_c, 100)
                signals.append(
                    FastSignal(
                        pillar="tier0_pmus_1h_standalone_exit_mm",
                        tier=0,
                        venue=VenueKind.PMUS,
                        instrument_id=f"{c.instrument_id}-saExitMM",
                        event_id=c.event_id,
                        description=f"0%-FEE PMUS STANDALONE EXIT MM: Bid {tranche_q} {c.instrument_id}@{float(qx):.2f} (short@{entry_yes_c}c, 5Hz fair {p_fair:.2f}, mkt {p_bid_c}/{p_ask_c}c!)",
                        hours_to_expiry=hrs,
                        capital_usd=round(tranche_q * float(qx), 2),
                        velocity_score=2620.0 + (entry_yes_c - q_exit_c),
                        orders=(
                            LiveOrderRequest(
                                venue=VenueKind.PMUS, instrument_id=c.instrument_id, side="buy_yes",
                                quantity=Fraction(tranche_q), limit_price=qx, time_in_force="gtc",
                                post_only=False, strategy_tag="tier0_pmus_1h_standalone_exit_mm", reduce_only=True,
                            ),
                        ),
                        metadata={"event_id": c.event_id, "p_fair": round(p_fair, 4)},
                    )
                )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def detect_cross_venue_triangle_arb(
    contracts: list[TrackedContract],
    *,
    free_cash: dict[VenueKind, Fraction],
    kalshi_shard_cash: dict[int, Fraction],
    now_ms: int,
    max_trade_frac: float = 0.22,
) -> list[FastSignal]:
    """Wave 16 Vector-1: Exact Cross-Venue `Kalshi Range[K1, K2) <-> PMUS/Kalshi Above(K1), Above(K2)` 3-Leg Triangle Arb!

    For every executable Kalshi Range bucket `[K1, K2)`, finds the STRICTLY BEST executable `Above(K1)` and `Above(K2)`
    books across BOTH PMUS (0% maker / low taker) and Kalshi (requiring at least one PMUS leg so it strictly adds
    cross-venue alpha on top of Kalshi-internal `tier1_kalshi_triangle`):
      - T1 (`+R + A2 - A1`): Buy Kalshi Range YES + Buy best A2 YES + Sell best A1 YES (<= $0.992 -> pays $1.00!)
      - T2 (`-R + A1 - A2`): Sell Kalshi Range YES + Buy best A1 YES + Sell best A2 YES (<= $0.992 -> pays $1.00!)
    """
    ranges = [
        c
        for c in contracts
        if c.venue is VenueKind.KALSHI
        and c.contract_kind == "range"
        and c.cap_strike is not None
        and c.strike > 0
        and c.cap_strike > c.strike
        and c.book is not None
        and c.book.executable
        and c.expiry_ms > now_ms + 20_000
    ]
    aboves = [
        c
        for c in contracts
        if c.venue in (VenueKind.PMUS, VenueKind.KALSHI)
        and c.contract_kind == "above"
        and c.cap_strike is None
        and (c.price_terms is None or c.price_terms.upper is None)
        and c.strike > 0
        and c.book is not None
        and c.book.executable
        and c.expiry_ms > now_ms + 20_000
    ]
    if not ranges or not aboves:
        return []

    pmus_cash = float(free_cash.get(VenueKind.PMUS, Fraction(0)))
    if pmus_cash < 2.0:
        return []

    def _venue_bucket_cash(c: TrackedContract) -> tuple[tuple[VenueKind, int], float]:
        if c.venue is VenueKind.KALSHI:
            return (VenueKind.KALSHI, c.exchange_index), float(
                kalshi_shard_cash.get(c.exchange_index, free_cash.get(VenueKind.KALSHI, Fraction(0)))
            )
        return (c.venue, 0), float(free_cash.get(c.venue, Fraction(0)))

    signals: list[FastSignal] = []
    for r in ranges:
        rb = r.book
        if rb is None:
            continue
        rem_ms = r.expiry_ms - now_ms
        min_edge = 0.006 if rem_ms <= 600_000 else 0.008
        hrs = max(0.01, rem_ms / 3_600_000.0)
        quantum = 0.0001 if r.strike < 10.0 else 0.01
        tol_lo = max(quantum * 2.5, r.strike * 0.00005)
        tol_hi = max(quantum * 2.5, r.cap_strike * 0.00005)

        a1_cands = [
            a
            for a in aboves
            if a.asset == r.asset
            and abs(a.expiry_ms - r.expiry_ms) <= 3_000
            and (abs((r.strike - quantum) - a.strike) <= tol_lo or abs(r.strike - a.strike) <= tol_lo * 0.5)
        ]
        a2_cands = [
            a
            for a in aboves
            if a.asset == r.asset
            and abs(a.expiry_ms - r.expiry_ms) <= 3_000
            and (abs(r.cap_strike - a.strike) <= tol_hi or abs((r.cap_strike + quantum) - a.strike) <= tol_hi * 0.5)
        ]
        if not a1_cands or not a2_cands:
            continue

        # ---- T1: Buy Kalshi Range YES + Buy best A2 YES + Sell best A1 YES (NO A1) ----
        if rb.fee_adjusted_ladder.asks and rb.best_ask is not None:
            a2_asks = [a for a in a2_cands if a.book and a.book.fee_adjusted_ladder.asks and a.book.best_ask is not None]
            a1_bids = [a for a in a1_cands if a.book and a.book.fee_adjusted_ladder.bids and a.book.best_bid is not None]
            if a2_asks and a1_bids:
                best_a2 = min(a2_asks, key=lambda a: float(a.book.fee_adjusted_ladder.asks[0].price))
                best_a1 = max(a1_bids, key=lambda a: float(a.book.fee_adjusted_ladder.bids[0].price))
                if (best_a1.venue is VenueKind.PMUS or best_a2.venue is VenueKind.PMUS) and best_a1.strike < best_a2.strike:
                    c_r = float(rb.fee_adjusted_ladder.asks[0].price)
                    c_a2 = float(best_a2.book.fee_adjusted_ladder.asks[0].price)
                    c_a1_no = 1.0 - float(best_a1.book.fee_adjusted_ladder.bids[0].price)
                    tot = c_r + c_a2 + c_a1_no
                    edge = 1.0 - tot
                    if edge >= min_edge:
                        # Compute exact per-venue cash limit summing legs on the same venue/shard
                        bucket_costs: dict[tuple[VenueKind, int], float] = {}
                        bucket_avail: dict[tuple[VenueKind, int], float] = {}
                        for leg_c, unit_cost in ((r, float(rb.best_ask)), (best_a2, float(best_a2.book.best_ask)), (best_a1, 1.0 - float(best_a1.book.best_bid))):
                            bk, av = _venue_bucket_cash(leg_c)
                            bucket_costs[bk] = bucket_costs.get(bk, 0.0) + max(0.02, unit_cost)
                            bucket_avail[bk] = av
                        max_q = min((bucket_avail[bk] * (0.80 if bucket_avail[bk] < 15.0 else max_trade_frac)) / cost for bk, cost in bucket_costs.items())
                        avail_q = min(
                            float(rb.raw_ladder.asks[0].quantity),
                            float(best_a2.book.raw_ladder.asks[0].quantity),
                            float(best_a1.book.raw_ladder.bids[0].quantity),
                        )
                        qty_n = int(min(avail_q, max_q))
                        if (
                            qty_n >= 2
                            and qty_n * float(rb.best_ask) >= 1.05
                            and qty_n * float(best_a2.book.best_ask) >= 1.05
                            and qty_n * (1.0 - float(best_a1.book.best_bid)) >= 1.05
                        ):
                            qty = Fraction(qty_n)
                            leg_specs = [
                                (
                                    float(rb.raw_ladder.asks[0].quantity),
                                    LiveOrderRequest(
                                        venue=r.venue, instrument_id=r.instrument_id, side="buy_yes",
                                        quantity=qty, limit_price=rb.best_ask, time_in_force="ioc",
                                        strategy_tag="tier1_xvenue_triangle", exchange_index=r.exchange_index,
                                    ),
                                ),
                                (
                                    float(best_a2.book.raw_ladder.asks[0].quantity),
                                    LiveOrderRequest(
                                        venue=best_a2.venue, instrument_id=best_a2.instrument_id, side="buy_yes",
                                        quantity=qty, limit_price=best_a2.book.best_ask, time_in_force="ioc",
                                        strategy_tag="tier1_xvenue_triangle", exchange_index=best_a2.exchange_index,
                                    ),
                                ),
                                (
                                    float(best_a1.book.raw_ladder.bids[0].quantity),
                                    LiveOrderRequest(
                                        venue=best_a1.venue, instrument_id=best_a1.instrument_id, side="sell_yes",
                                        quantity=qty, limit_price=best_a1.book.best_bid, time_in_force="ioc",
                                        strategy_tag="tier1_xvenue_triangle", exchange_index=best_a1.exchange_index,
                                    ),
                                ),
                            ]
                            leg_specs.sort(key=lambda x: x[0])
                            legs = tuple(req for _, req in leg_specs)
                            cap = qty_n * tot
                            signals.append(
                                FastSignal(
                                    pillar="tier1_xvenue_triangle",
                                    tier=1,
                                    venue=legs[0].venue,
                                    instrument_id=f"{r.instrument_id}-xTriT1",
                                    event_id=r.event_id,
                                    description=(
                                        f"X-VENUE TRIANGLE T1: +K:{r.instrument_id}@{float(rb.best_ask):.2f} "
                                        f"+{best_a2.venue.value.upper()}:A2@{float(best_a2.book.best_ask):.2f} "
                                        f"-{best_a1.venue.value.upper()}:A1@{float(best_a1.book.best_bid):.2f} = ${tot:.3f} (+{edge*100:.1f}c!)"
                                    ),
                                    hours_to_expiry=hrs,
                                    capital_usd=round(cap, 2),
                                    velocity_score=(qty_n * edge) / (max(0.1, cap) * hrs) + 2280.0,
                                    orders=legs,
                                    metadata={"net_edge": round(edge, 4), "qty": qty_n, "range_id": r.instrument_id},
                                )
                            )

        # ---- T2: Sell Kalshi Range YES + Buy best A1 YES + Sell best A2 YES (NO A2) ----
        if rb.fee_adjusted_ladder.bids and rb.best_bid is not None:
            a1_asks = [a for a in a1_cands if a.book and a.book.fee_adjusted_ladder.asks and a.book.best_ask is not None]
            a2_bids = [a for a in a2_cands if a.book and a.book.fee_adjusted_ladder.bids and a.book.best_bid is not None]
            if a1_asks and a2_bids:
                best_a1 = min(a1_asks, key=lambda a: float(a.book.fee_adjusted_ladder.asks[0].price))
                best_a2 = max(a2_bids, key=lambda a: float(a.book.fee_adjusted_ladder.bids[0].price))
                if (best_a1.venue is VenueKind.PMUS or best_a2.venue is VenueKind.PMUS) and best_a1.strike < best_a2.strike:
                    c_r_no = 1.0 - float(rb.fee_adjusted_ladder.bids[0].price)
                    c_a1 = float(best_a1.book.fee_adjusted_ladder.asks[0].price)
                    c_a2_no = 1.0 - float(best_a2.book.fee_adjusted_ladder.bids[0].price)
                    tot = c_r_no + c_a1 + c_a2_no
                    edge = 1.0 - tot
                    if edge >= min_edge:
                        bucket_costs = {}
                        bucket_avail = {}
                        for leg_c, unit_cost in ((r, 1.0 - float(rb.best_bid)), (best_a1, float(best_a1.book.best_ask)), (best_a2, 1.0 - float(best_a2.book.best_bid))):
                            bk, av = _venue_bucket_cash(leg_c)
                            bucket_costs[bk] = bucket_costs.get(bk, 0.0) + max(0.02, unit_cost)
                            bucket_avail[bk] = av
                        max_q = min((bucket_avail[bk] * (0.80 if bucket_avail[bk] < 15.0 else max_trade_frac)) / cost for bk, cost in bucket_costs.items())
                        avail_q = min(
                            float(rb.raw_ladder.bids[0].quantity),
                            float(best_a1.book.raw_ladder.asks[0].quantity),
                            float(best_a2.book.raw_ladder.bids[0].quantity),
                        )
                        qty_n = int(min(avail_q, max_q))
                        if (
                            qty_n >= 2
                            and qty_n * (1.0 - float(rb.best_bid)) >= 1.05
                            and qty_n * float(best_a1.book.best_ask) >= 1.05
                            and qty_n * (1.0 - float(best_a2.book.best_bid)) >= 1.05
                        ):
                            qty = Fraction(qty_n)
                            leg_specs = [
                                (
                                    float(rb.raw_ladder.bids[0].quantity),
                                    LiveOrderRequest(
                                        venue=r.venue, instrument_id=r.instrument_id, side="sell_yes",
                                        quantity=qty, limit_price=rb.best_bid, time_in_force="ioc",
                                        strategy_tag="tier1_xvenue_triangle", exchange_index=r.exchange_index,
                                    ),
                                ),
                                (
                                    float(best_a1.book.raw_ladder.asks[0].quantity),
                                    LiveOrderRequest(
                                        venue=best_a1.venue, instrument_id=best_a1.instrument_id, side="buy_yes",
                                        quantity=qty, limit_price=best_a1.book.best_ask, time_in_force="ioc",
                                        strategy_tag="tier1_xvenue_triangle", exchange_index=best_a1.exchange_index,
                                    ),
                                ),
                                (
                                    float(best_a2.book.raw_ladder.bids[0].quantity),
                                    LiveOrderRequest(
                                        venue=best_a2.venue, instrument_id=best_a2.instrument_id, side="sell_yes",
                                        quantity=qty, limit_price=best_a2.book.best_bid, time_in_force="ioc",
                                        strategy_tag="tier1_xvenue_triangle", exchange_index=best_a2.exchange_index,
                                    ),
                                ),
                            ]
                            leg_specs.sort(key=lambda x: x[0])
                            legs = tuple(req for _, req in leg_specs)
                            cap = qty_n * tot
                            signals.append(
                                FastSignal(
                                    pillar="tier1_xvenue_triangle",
                                    tier=1,
                                    venue=legs[0].venue,
                                    instrument_id=f"{r.instrument_id}-xTriT2",
                                    event_id=r.event_id,
                                    description=(
                                        f"X-VENUE TRIANGLE T2: -K:{r.instrument_id}@{float(rb.best_bid):.2f} "
                                        f"+{best_a1.venue.value.upper()}:A1@{float(best_a1.book.best_ask):.2f} "
                                        f"-{best_a2.venue.value.upper()}:A2@{float(best_a2.book.best_bid):.2f} = ${tot:.3f} (+{edge*100:.1f}c!)"
                                    ),
                                    hours_to_expiry=hrs,
                                    capital_usd=round(cap, 2),
                                    velocity_score=(qty_n * edge) / (max(0.1, cap) * hrs) + 2280.0,
                                    orders=legs,
                                    metadata={"net_edge": round(edge, 4), "qty": qty_n, "range_id": r.instrument_id},
                                )
                            )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals


def detect_kalshi_structural_arb(
    contracts: list[TrackedContract],
    *,
    kalshi_shard_cash: dict[int, Fraction],
    venue_equity: dict[VenueKind, Fraction],
    positions: dict[tuple[VenueKind, str], Fraction],
    event_exposures: dict[tuple[VenueKind, str], Fraction],
    now_ms: int,
    max_trade_frac: float = 0.20,
    active_range_quote_sides: set[tuple[str, str]] | None = None,
) -> list[FastSignal]:
    """Wave 8 Kalshi-Internal Exact Structural Arbitrage & Model-Free Replication-Backed Range MM!

    Runs 24/7 with ZERO volatility model and ZERO PMUS dependency across `(asset, expiry_ms)` clusters:
      S1 (`tier1_kalshi_monotonicity`): Exact 2-leg risk-free monotonicity violation (`Above(K1) + NO Above(K2) <= $0.992`).
      S2 (`tier1_kalshi_triangle`): Exact 3-leg risk-free partition triangle (`Range[K1,K2] + Above(K2) == Above(K1)`),
          verified to exact 0.01 CFB settlement quantum, ordered thinnest-leg-first (`Range` -> `A2` -> `A1`)!
      S3 (`tier1_replication_range_mm`): Exact model-free `Above`-replicated 0%-fee `post_only` quoting on Kalshi
          `Range` buckets (`p_rep = mid(A1) - mid(A2)`) whenever `Range` spreads/quotes diverge from exact replication value!
    """
    from collections import defaultdict

    clusters: dict[tuple[str, int, int], list[TrackedContract]] = defaultdict(list)
    for c in contracts:
        if c.venue is not VenueKind.KALSHI or c.book is None or not c.book.executable:
            continue
        if c.expiry_ms <= now_ms + 20_000:
            continue
        # Group by (asset, expiry_bucket_10s, exchange_index)
        clusters[(c.asset, c.expiry_ms // 10_000, c.exchange_index)].append(c)

    signals: list[FastSignal] = []
    v_tot = float(venue_equity.get(VenueKind.KALSHI, Fraction(0)))

    for (asset, _exp_b, ex_idx), cl in clusters.items():
        avail_cash = float(kalshi_shard_cash.get(ex_idx, Fraction(0)))
        if avail_cash < 3.0:
            continue
        aboves = sorted([c for c in cl if c.contract_kind == "above" and c.strike > 0], key=lambda x: x.strike)
        ranges = sorted(
            [c for c in cl if c.contract_kind == "range" and c.strike > 0 and c.cap_strike is not None],
            key=lambda x: x.strike,
        )
        # Wave 10 Vector-3 Hourly Boundary (:50-:00) Gamma-Collapse Acceleration!
        min_rem_ms = min((c.expiry_ms - now_ms) for c in cl)
        is_hourly_boundary = (min_rem_ms <= 600_000) and any(c.horizon_tag == "1h" for c in cl)
        min_arb_edge = 0.005 if is_hourly_boundary else 0.008
        eff_trade_frac = min(0.28, max_trade_frac + 0.08) if is_hourly_boundary else max_trade_frac

        # ---- S1: Exact 2-Leg Monotonicity Arbitrage (`Above(K1) YES + Above(K2) NO <= $0.992` for K1 < K2) ----
        for i in range(len(aboves)):
            a1 = aboves[i]
            b1 = a1.book
            if b1 is None or not b1.fee_adjusted_ladder.asks or b1.best_ask is None:
                continue
            for j in range(i + 1, len(aboves)):
                a2 = aboves[j]
                b2 = a2.book
                if b2 is None or not b2.fee_adjusted_ladder.bids or b2.best_bid is None:
                    continue
                if a2.strike <= a1.strike:
                    continue
                cost1 = float(b1.fee_adjusted_ladder.asks[0].price)
                cost2_no = 1.0 - float(b2.fee_adjusted_ladder.bids[0].price)
                tot = cost1 + cost2_no
                net_edge = 1.0 - tot
                if net_edge >= min_arb_edge:
                    hrs = max(0.01, (a1.expiry_ms - now_ms) / 3_600_000.0)
                    avail_q = min(float(b1.raw_ladder.asks[0].quantity), float(b2.raw_ladder.bids[0].quantity))
                    max_q = (avail_cash * eff_trade_frac) / max(0.05, tot)
                    qty_n = int(min(avail_q, max_q))
                    if qty_n >= 2 and qty_n * float(b1.best_ask) >= 1.05 and qty_n * (1.0 - float(b2.best_bid)) >= 1.05:
                        qty = Fraction(qty_n)
                        l1 = LiveOrderRequest(
                            venue=VenueKind.KALSHI, instrument_id=a1.instrument_id, side="buy_yes",
                            quantity=qty, limit_price=b1.best_ask, time_in_force="ioc",
                            strategy_tag="tier1_kalshi_monotonicity", exchange_index=ex_idx,
                        )
                        l2 = LiveOrderRequest(
                            venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="sell_yes",
                            quantity=qty, limit_price=b2.best_bid, time_in_force="ioc",
                            strategy_tag="tier1_kalshi_monotonicity", exchange_index=ex_idx,
                        )
                        legs = (l1, l2) if b1.raw_ladder.asks[0].quantity <= b2.raw_ladder.bids[0].quantity else (l2, l1)
                        cap = qty_n * tot
                        signals.append(
                            FastSignal(
                                pillar="tier1_kalshi_monotonicity",
                                tier=1,
                                venue=VenueKind.KALSHI,
                                instrument_id=f"{asset}-mono-{a1.strike:.0f}-{a2.strike:.0f}",
                                event_id=a1.event_id,
                                description=f"EXACT MONO ARB: Buy {a1.instrument_id}@{float(b1.best_ask):.2f} + NO {a2.instrument_id}@{1-float(b2.best_bid):.2f} = ${tot:.3f} (+{net_edge*100:.1f}c risk-free!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=(qty_n * net_edge) / (max(0.1, cap) * hrs) + 2200.0,
                                orders=legs,
                                metadata={"net_edge": round(net_edge, 4), "qty": qty_n},
                            )
                        )

        # ---- S2 & S3: Exact `Range[K1, K2] + Above(K2) == Above(K1)` Partition Triangles & Replication Range MM ----
        for r in ranges:
            rb = r.book
            if rb is None or r.cap_strike is None:
                continue
            pair = _find_range_above_pair(r, aboves)
            if pair is None:
                continue
            a1, a2 = pair
            b1, b2 = a1.book, a2.book
            if b1 is None or b2 is None:
                continue
            hrs = max(0.01, (r.expiry_ms - now_ms) / 3_600_000.0)

            # S2 Direction A: Buy Range YES + Buy Above(K2) YES + Buy Above(K1) NO -> pays $1.00 guaranteed!
            if (
                rb.fee_adjusted_ladder.asks and rb.best_ask is not None
                and b2.fee_adjusted_ladder.asks and b2.best_ask is not None
                and b1.fee_adjusted_ladder.bids and b1.best_bid is not None
            ):
                tot_a = (
                    float(rb.fee_adjusted_ladder.asks[0].price)
                    + float(b2.fee_adjusted_ladder.asks[0].price)
                    + (1.0 - float(b1.fee_adjusted_ladder.bids[0].price))
                )
                edge_a = 1.0 - tot_a
                if edge_a >= min_arb_edge:
                    avail_q = min(
                        float(rb.raw_ladder.asks[0].quantity),
                        float(b2.raw_ladder.asks[0].quantity),
                        float(b1.raw_ladder.bids[0].quantity),
                    )
                    max_q = (avail_cash * eff_trade_frac) / max(0.05, tot_a)
                    qty_n = int(min(avail_q, max_q))
                    if (
                        qty_n >= 2
                        and qty_n * float(rb.best_ask) >= 1.05
                        and qty_n * float(b2.best_ask) >= 1.05
                        and qty_n * (1.0 - float(b1.best_bid)) >= 1.05
                    ):
                        qty = Fraction(qty_n)
                        cap = qty_n * tot_a
                        signals.append(
                            FastSignal(
                                pillar="tier1_kalshi_triangle",
                                tier=1,
                                venue=VenueKind.KALSHI,
                                instrument_id=f"{r.instrument_id}-triA",
                                event_id=r.event_id,
                                description=f"EXACT 3-LEG TRI-ARB A: {r.instrument_id}@{float(rb.best_ask):.2f}+{a2.instrument_id}@{float(b2.best_ask):.2f}+NO({a1.instrument_id})@{1-float(b1.best_bid):.2f}=${tot_a:.3f} (+{edge_a*100:.1f}c!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=(qty_n * edge_a) / (max(0.1, cap) * hrs) + 2100.0,
                                # Thinnest leg (Range) FIRST!
                                orders=(
                                    LiveOrderRequest(venue=VenueKind.KALSHI, instrument_id=r.instrument_id, side="buy_yes", quantity=qty, limit_price=rb.best_ask, time_in_force="ioc", strategy_tag="tier1_kalshi_triangle", exchange_index=ex_idx),
                                    LiveOrderRequest(venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="buy_yes", quantity=qty, limit_price=b2.best_ask, time_in_force="ioc", strategy_tag="tier1_kalshi_triangle", exchange_index=ex_idx),
                                    LiveOrderRequest(venue=VenueKind.KALSHI, instrument_id=a1.instrument_id, side="sell_yes", quantity=qty, limit_price=b1.best_bid, time_in_force="ioc", strategy_tag="tier1_kalshi_triangle", exchange_index=ex_idx),
                                ),
                                metadata={"net_edge": round(edge_a, 4), "qty": qty_n},
                            )
                        )

            # S2 Direction B: Buy Above(K1) YES + Buy Range NO + Buy Above(K2) NO -> pays $2.00 guaranteed!
            if (
                b1.fee_adjusted_ladder.asks and b1.best_ask is not None
                and rb.fee_adjusted_ladder.bids and rb.best_bid is not None
                and b2.fee_adjusted_ladder.bids and b2.best_bid is not None
            ):
                tot_b = (
                    float(b1.fee_adjusted_ladder.asks[0].price)
                    + (1.0 - float(rb.fee_adjusted_ladder.bids[0].price))
                    + (1.0 - float(b2.fee_adjusted_ladder.bids[0].price))
                )
                edge_b = 2.0 - tot_b
                if edge_b >= min_arb_edge:
                    avail_q = min(
                        float(b1.raw_ladder.asks[0].quantity),
                        float(rb.raw_ladder.bids[0].quantity),
                        float(b2.raw_ladder.bids[0].quantity),
                    )
                    max_q = (avail_cash * eff_trade_frac) / max(0.10, tot_b)
                    qty_n = int(min(avail_q, max_q))
                    if (
                        qty_n >= 2
                        and qty_n * float(b1.best_ask) >= 1.05
                        and qty_n * (1.0 - float(rb.best_bid)) >= 1.05
                        and qty_n * (1.0 - float(b2.best_bid)) >= 1.05
                    ):
                        qty = Fraction(qty_n)
                        cap = qty_n * tot_b
                        signals.append(
                            FastSignal(
                                pillar="tier1_kalshi_triangle",
                                tier=1,
                                venue=VenueKind.KALSHI,
                                instrument_id=f"{r.instrument_id}-triB",
                                event_id=r.event_id,
                                description=f"EXACT 3-LEG TRI-ARB B: {a1.instrument_id}@{float(b1.best_ask):.2f}+NO({r.instrument_id})@{1-float(rb.best_bid):.2f}+NO({a2.instrument_id})@{1-float(b2.best_bid):.2f}=${tot_b:.3f}/2 (+{edge_b*100:.1f}c!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=(qty_n * edge_b) / (max(0.1, cap) * hrs) + 2100.0,
                                # Thinnest leg (Range NO) FIRST!
                                orders=(
                                    LiveOrderRequest(venue=VenueKind.KALSHI, instrument_id=r.instrument_id, side="sell_yes", quantity=qty, limit_price=rb.best_bid, time_in_force="ioc", strategy_tag="tier1_kalshi_triangle", exchange_index=ex_idx),
                                    LiveOrderRequest(venue=VenueKind.KALSHI, instrument_id=a1.instrument_id, side="buy_yes", quantity=qty, limit_price=b1.best_ask, time_in_force="ioc", strategy_tag="tier1_kalshi_triangle", exchange_index=ex_idx),
                                    LiveOrderRequest(venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="sell_yes", quantity=qty, limit_price=b2.best_bid, time_in_force="ioc", strategy_tag="tier1_kalshi_triangle", exchange_index=ex_idx),
                                ),
                                metadata={"net_edge": round(edge_b, 4), "qty": qty_n},
                            )
                        )

            # S3: Exact Model-Free Replication-Backed 0%-Fee Range Quoting (ZERO vol model! Uses 1c-wide Above(K1) - Above(K2)!)
            # Wave 17 Cash-Reserve Gate: require >= $18 free shard cash so filled Range buckets can ALWAYS be triangle-locked!
            if (
                avail_cash >= 18.0
                and b1.best_bid is not None and b1.best_ask is not None
                and b2.best_bid is not None and b2.best_ask is not None
                and rb.best_bid is not None and rb.best_ask is not None
                and float(b1.best_ask - b1.best_bid) <= 0.03
                and float(b2.best_ask - b2.best_bid) <= 0.03
                and (r.expiry_ms - now_ms) >= 120_000
                and abs(float(positions.get((VenueKind.KALSHI, r.instrument_id), Fraction(0)))) < 1.0
                and float(event_exposures.get((VenueKind.KALSHI, r.event_id), Fraction(0))) < max(15.0, v_tot * 0.28)
            ):
                p_rep = float((b1.best_bid + b1.best_ask) / 2 - (b2.best_bid + b2.best_ask) / 2)
                if 0.08 <= p_rep <= 0.65:
                    bb_c = int(round(float(rb.best_bid) * 100))
                    ba_c = int(round(float(rb.best_ask) * 100))
                    rep_c = int(round(p_rep * 100))
                    min_rep_c = 2 if (is_hourly_boundary and (ba_c - bb_c) >= 4) else 3
                    rep_orders: list[LiveOrderRequest] = []
                    active_sides = active_range_quote_sides or set()
                    # Bid at `min(ask - 1c, rep - min_rep_c)` -> guaranteed >= +2-3c model-free replication edge at 0% fee!
                    q_bid_c = min(ba_c - 1, rep_c - min_rep_c)
                    if (r.instrument_id, "buy_yes") not in active_sides and q_bid_c >= max(7, bb_c) and q_bid_c < ba_c:
                        qb = Fraction(q_bid_c, 100)
                        qty_b = min(15, max(2, math.ceil(1.20 / float(qb))))
                        if qty_b * float(qb) <= avail_cash * 0.12:
                            rep_orders.append(
                                LiveOrderRequest(
                                    venue=VenueKind.KALSHI, instrument_id=r.instrument_id, side="buy_yes",
                                    quantity=Fraction(qty_b), limit_price=qb, time_in_force="gtc",
                                    post_only=True, strategy_tag="tier1_replication_range_mm", exchange_index=ex_idx,
                                )
                            )
                    # Ask at `max(bid + 1c, rep + min_rep_c)` -> guaranteed >= +2-3c model-free replication edge at 0% fee!
                    q_ask_c = max(bb_c + 1, rep_c + min_rep_c)
                    if (r.instrument_id, "sell_yes") not in active_sides and q_ask_c <= min(92, ba_c) and q_ask_c > bb_c and (not rep_orders or q_ask_c > q_bid_c):
                        qa = Fraction(q_ask_c, 100)
                        qty_a = min(15, max(2, math.ceil(1.20 / (1.0 - float(qa)))))
                        if qty_a * (1.0 - float(qa)) <= avail_cash * 0.12:
                            rep_orders.append(
                                LiveOrderRequest(
                                    venue=VenueKind.KALSHI, instrument_id=r.instrument_id, side="sell_yes",
                                    quantity=Fraction(qty_a), limit_price=qa, time_in_force="gtc",
                                    post_only=True, strategy_tag="tier1_replication_range_mm", exchange_index=ex_idx,
                                )
                            )
                    if rep_orders:
                        cap = max(float(o.quantity * (o.limit_price if o.side == "buy_yes" else (Fraction(1) - o.limit_price))) for o in rep_orders)
                        signals.append(
                            FastSignal(
                                pillar="tier1_replication_range_mm",
                                tier=1,
                                venue=VenueKind.KALSHI,
                                instrument_id=r.instrument_id,
                                event_id=r.event_id,
                                description=f"MODEL-FREE REP-RANGE 0%-Maker {r.instrument_id} (mkt {float(rb.best_bid):.2f}/{float(rb.best_ask):.2f} vs exact A1-A2={p_rep:.2f}, >=+{min_rep_c}c edge!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=(0.035 / max(0.08, p_rep)) / max(0.15, hrs) + 50.0,
                                orders=tuple(rep_orders),
                                metadata={"event_id": r.event_id, "p_rep": round(p_rep, 4), "a1": a1.instrument_id, "a2": a2.instrument_id},
                            )
                        )

        # ---- S4 (Wave 10 Vector-1): Exact Multi-Bucket Contiguous Partition Arbitrage! ----
        # Sum_{k=1..m} Range_k + Above(K_hi) == Above(K_lo) identically for contiguous disjoint spans m in (2, 3)!
        min_multi_edge = 0.008 if is_hourly_boundary else 0.012
        for m_span in (2, 3):
            if len(ranges) < m_span or len(aboves) < 2:
                continue
            for idx0 in range(len(ranges) - m_span + 1):
                span = ranges[idx0 : idx0 + m_span]
                if any(x.book is None or x.cap_strike is None for x in span):
                    continue
                q_step = 0.0001 if span[0].strike < 10.0 else 0.01
                tol_c = max(q_step * 2.5, span[0].strike * 0.00005)
                # Verify exact disjoint contiguity across every adjacent bucket in the span
                if not all(abs((span[k].cap_strike + q_step) - span[k + 1].strike) <= tol_c for k in range(m_span - 1)):
                    continue
                # Match outer Above(K_lo) and Above(K_hi)
                a_lo = next(
                    (
                        a
                        for a in aboves
                        if abs((span[0].strike - q_step) - a.strike) <= tol_c or abs(span[0].strike - a.strike) <= tol_c * 0.5
                    ),
                    None,
                )
                hi_cap = float(span[-1].cap_strike or 0.0)
                tol_hi = max(q_step * 2.5, hi_cap * 0.00005)
                a_hi = next(
                    (
                        a
                        for a in aboves
                        if abs(hi_cap - a.strike) <= tol_hi or abs((hi_cap + q_step) - a.strike) <= tol_hi * 0.5
                    ),
                    None,
                )
                if a_lo is None or a_hi is None or a_lo.strike >= a_hi.strike or a_lo.book is None or a_hi.book is None:
                    continue
                b_lo, b_hi = a_lo.book, a_hi.book
                hrs_m = max(0.01, (span[0].expiry_ms - now_ms) / 3_600_000.0)

                # Direction A: Buy all m Ranges YES + Buy Above(K_hi) YES + Buy Above(K_lo) NO -> pays $1.00 guaranteed!
                if (
                    all(x.book.fee_adjusted_ladder.asks and x.book.best_ask is not None for x in span)
                    and b_hi.fee_adjusted_ladder.asks and b_hi.best_ask is not None
                    and b_lo.fee_adjusted_ladder.bids and b_lo.best_bid is not None
                ):
                    tot_ma = (
                        sum(float(x.book.fee_adjusted_ladder.asks[0].price) for x in span)
                        + float(b_hi.fee_adjusted_ladder.asks[0].price)
                        + (1.0 - float(b_lo.fee_adjusted_ladder.bids[0].price))
                    )
                    edge_ma = 1.0 - tot_ma
                    if edge_ma >= min_multi_edge:
                        leg_specs_a: list[tuple[float, str, str, Fraction, float]] = [
                            (float(x.book.raw_ladder.asks[0].quantity), x.instrument_id, "buy_yes", x.book.best_ask, float(x.book.best_ask))
                            for x in span
                        ]
                        leg_specs_a.append((float(b_hi.raw_ladder.asks[0].quantity), a_hi.instrument_id, "buy_yes", b_hi.best_ask, float(b_hi.best_ask)))
                        leg_specs_a.append((float(b_lo.raw_ladder.bids[0].quantity), a_lo.instrument_id, "sell_yes", b_lo.best_bid, 1.0 - float(b_lo.best_bid)))
                        avail_q = min(s[0] for s in leg_specs_a)
                        max_q = (avail_cash * eff_trade_frac) / max(0.05, tot_ma)
                        qty_n = int(min(avail_q, max_q))
                        if qty_n >= 2 and all(qty_n * s[4] >= 1.05 for s in leg_specs_a):
                            # Thinnest liquidity leg FIRST!
                            leg_specs_a.sort(key=lambda s: s[0])
                            qty = Fraction(qty_n)
                            orders_ma = tuple(
                                LiveOrderRequest(
                                    venue=VenueKind.KALSHI, instrument_id=tkr_l, side=sd_l,
                                    quantity=qty, limit_price=px_l, time_in_force="ioc",
                                    strategy_tag="tier1_kalshi_multibucket_arb", exchange_index=ex_idx,
                                )
                                for _, tkr_l, sd_l, px_l, _ in leg_specs_a
                            )
                            cap_ma = qty_n * tot_ma
                            signals.append(
                                FastSignal(
                                    pillar="tier1_kalshi_multibucket_arb",
                                    tier=1,
                                    venue=VenueKind.KALSHI,
                                    instrument_id=f"{span[0].instrument_id}-mb{m_span}A",
                                    event_id=span[0].event_id,
                                    description=f"EXACT {m_span}-BUCKET PARTITION ARB A [{span[0].strike:.0f}-{hi_cap:.0f}]: ${tot_ma:.3f} -> $1.00 (+{edge_ma*100:.1f}c risk-free!)",
                                    hours_to_expiry=hrs_m,
                                    capital_usd=round(cap_ma, 2),
                                    velocity_score=(qty_n * edge_ma) / (max(0.1, cap_ma) * hrs_m) + 2150.0,
                                    orders=orders_ma,
                                    metadata={"net_edge": round(edge_ma, 4), "qty": qty_n, "span_len": m_span},
                                )
                            )

                # Direction B: Buy Above(K_lo) YES + Buy NO on all m Ranges + Buy Above(K_hi) NO -> pays $(m+1).00 guaranteed!
                if (
                    b_lo.fee_adjusted_ladder.asks and b_lo.best_ask is not None
                    and all(x.book.fee_adjusted_ladder.bids and x.book.best_bid is not None for x in span)
                    and b_hi.fee_adjusted_ladder.bids and b_hi.best_bid is not None
                ):
                    tot_mb = (
                        float(b_lo.fee_adjusted_ladder.asks[0].price)
                        + sum(1.0 - float(x.book.fee_adjusted_ladder.bids[0].price) for x in span)
                        + (1.0 - float(b_hi.fee_adjusted_ladder.bids[0].price))
                    )
                    payout_mb = float(m_span + 1)
                    edge_mb = payout_mb - tot_mb
                    if edge_mb >= min_multi_edge:
                        leg_specs_b: list[tuple[float, str, str, Fraction, float]] = [
                            (float(x.book.raw_ladder.bids[0].quantity), x.instrument_id, "sell_yes", x.book.best_bid, 1.0 - float(x.book.best_bid))
                            for x in span
                        ]
                        leg_specs_b.append((float(b_lo.raw_ladder.asks[0].quantity), a_lo.instrument_id, "buy_yes", b_lo.best_ask, float(b_lo.best_ask)))
                        leg_specs_b.append((float(b_hi.raw_ladder.bids[0].quantity), a_hi.instrument_id, "sell_yes", b_hi.best_bid, 1.0 - float(b_hi.best_bid)))
                        avail_q = min(s[0] for s in leg_specs_b)
                        max_q = (avail_cash * eff_trade_frac) / max(0.10, tot_mb)
                        qty_n = int(min(avail_q, max_q))
                        if qty_n >= 2 and all(qty_n * s[4] >= 1.05 for s in leg_specs_b):
                            leg_specs_b.sort(key=lambda s: s[0])
                            qty = Fraction(qty_n)
                            orders_mb = tuple(
                                LiveOrderRequest(
                                    venue=VenueKind.KALSHI, instrument_id=tkr_l, side=sd_l,
                                    quantity=qty, limit_price=px_l, time_in_force="ioc",
                                    strategy_tag="tier1_kalshi_multibucket_arb", exchange_index=ex_idx,
                                )
                                for _, tkr_l, sd_l, px_l, _ in leg_specs_b
                            )
                            cap_mb = qty_n * tot_mb
                            signals.append(
                                FastSignal(
                                    pillar="tier1_kalshi_multibucket_arb",
                                    tier=1,
                                    venue=VenueKind.KALSHI,
                                    instrument_id=f"{span[0].instrument_id}-mb{m_span}B",
                                    event_id=span[0].event_id,
                                    description=f"EXACT {m_span}-BUCKET PARTITION ARB B [{span[0].strike:.0f}-{hi_cap:.0f}]: ${tot_mb:.3f} -> ${payout_mb:.0f} (+{edge_mb*100:.1f}c risk-free!)",
                                    hours_to_expiry=hrs_m,
                                    capital_usd=round(cap_mb, 2),
                                    velocity_score=(qty_n * edge_mb) / (max(0.1, cap_mb) * hrs_m) + 2150.0,
                                    orders=orders_mb,
                                    metadata={"net_edge": round(edge_mb, 4), "qty": qty_n, "span_len": m_span},
                                )
                            )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals

def compute_locked_triangle_quantities(
    contracts: list[TrackedContract],
    positions: dict[tuple[VenueKind, str], Fraction],
) -> tuple[dict[str, int], dict[str, int]]:
    """Wave 11/14 Exact Cross-Venue & Kalshi-Internal Portfolio Lock Ledger.

    Identifies every `Range[K1, K2)` position locked by paired `Above(K1)` and `Above(K2)` positions
    across BOTH Kalshi AND PMUS (`Range + A2 - A1 == 0`) without double-counting shared strikes.
    Passed into `evaluate_dynamic_exits` so profit/Kelly exits NEVER unwind a locked triangle hedge leg!
    """
    from collections import defaultdict

    aboves_by_cluster: dict[tuple[str, int], list[TrackedContract]] = defaultdict(list)
    ranges: list[TrackedContract] = []
    for c in contracts:
        if c.venue not in (VenueKind.KALSHI, VenueKind.PMUS) or c.strike <= 0:
            continue
        if c.contract_kind == "above" and c.cap_strike is None:
            aboves_by_cluster[(c.asset, c.expiry_ms // 10_000)].append(c)
        elif c.venue is VenueKind.KALSHI and c.contract_kind == "range" and c.cap_strike is not None:
            ranges.append(c)
    for cl in aboves_by_cluster.values():
        cl.sort(key=lambda x: (x.strike, 0 if x.venue is VenueKind.KALSHI else 1))
    ranges.sort(key=lambda x: (x.asset, x.expiry_ms, x.strike))

    rem_pos: dict[str, float] = {
        tkr: float(qty)
        for (v, tkr), qty in positions.items()
        if v in (VenueKind.KALSHI, VenueKind.PMUS) and abs(float(qty)) >= 1.0
    }
    locked_above: dict[str, int] = {}
    locked_range: dict[str, int] = {}

    for r in ranges:
        pos_r = rem_pos.get(r.instrument_id, 0.0)
        if abs(pos_r) < 1.0:
            continue
        aboves = aboves_by_cluster.get((r.asset, r.expiry_ms // 10_000), [])
        quantum = 0.0001 if r.strike < 10.0 else 0.01
        tol_lo = max(quantum * 2.5, r.strike * 0.00005)
        tol_hi = max(quantum * 2.5, float(r.cap_strike or 0.0) * 0.00005)
        a1_cands = [
            a
            for a in aboves
            if abs((r.strike - quantum) - a.strike) <= tol_lo or abs(r.strike - a.strike) <= tol_lo
        ]
        a2_cands = [
            a
            for a in aboves
            if abs(float(r.cap_strike or 0.0) - a.strike) <= tol_hi
            or abs((float(r.cap_strike or 0.0) + quantum) - a.strike) <= tol_hi
        ]
        for a1 in a1_cands:
            for a2 in a2_cands:
                if a1.strike >= a2.strike:
                    continue
                pos_r = rem_pos.get(r.instrument_id, 0.0)
                if abs(pos_r) < 1.0:
                    break
                p1 = rem_pos.get(a1.instrument_id, 0.0)
                p2 = rem_pos.get(a2.instrument_id, 0.0)
                if pos_r > 0:
                    lk = max(0, int(min(pos_r, max(0.0, -p1), max(0.0, p2))))
                    if lk >= 1:
                        locked_range[r.instrument_id] = locked_range.get(r.instrument_id, 0) + lk
                        locked_above[a1.instrument_id] = locked_above.get(a1.instrument_id, 0) + lk
                        locked_above[a2.instrument_id] = locked_above.get(a2.instrument_id, 0) + lk
                        rem_pos[r.instrument_id] = pos_r - lk
                        rem_pos[a1.instrument_id] = p1 + lk
                        rem_pos[a2.instrument_id] = p2 - lk
                else:
                    lk = max(0, int(min(-pos_r, max(0.0, p1), max(0.0, -p2))))
                    if lk >= 1:
                        locked_range[r.instrument_id] = locked_range.get(r.instrument_id, 0) + lk
                        locked_above[a1.instrument_id] = locked_above.get(a1.instrument_id, 0) + lk
                        locked_above[a2.instrument_id] = locked_above.get(a2.instrument_id, 0) + lk
                        rem_pos[r.instrument_id] = pos_r + lk
                        rem_pos[a1.instrument_id] = p1 - lk
                        rem_pos[a2.instrument_id] = p2 + lk

    return locked_above, locked_range


def evaluate_portfolio_delta_hedges(
    *,
    contracts: list[TrackedContract],
    positions: dict[tuple[VenueKind, str], Fraction],
    locked_above_qty: dict[str, int],
    locked_range_qty: dict[str, int],
    live_spots: dict[str, float],
    live_vols: dict[str, float],
    kalshi_shard_cash: dict[int, Fraction],
    now_ms: int,
    active_quote_sides: set[tuple[str, str]] | None = None,
    delta_threshold_usd_per_1pct: float = 10.0,
    free_cash: dict[VenueKind, Fraction] | None = None,
) -> tuple[dict[str, float], list[FastSignal]]:
    """Wave 11/14 Dual-Venue (PMUS + Kalshi) Portfolio Netting & Real-Time Risk-Off Delta Neutralizer.

    Computes exact net UNLOCKED portfolio binary delta ($ P&L per +1% underlying move) per asset across
    all held Above + Range contracts. Whenever `|delta_1pct| >= $10`, posts a 0%-fee passive hedge
    on the best-funded liquid ATM strike across BOTH PMUS and Kalshi (preferring reducing oversized positions!)!
    """
    from collections import defaultdict

    contract_map = {(c.venue, c.instrument_id): c for c in contracts}
    delta_1pct: dict[str, float] = defaultdict(float)
    delta_1h_1pct: dict[str, float] = defaultdict(float)

    for (v, tkr), raw_q in positions.items():
        q_f = float(raw_q)
        if abs(q_f) < 1.0:
            continue
        c = contract_map.get((v, tkr))
        if c is None:
            continue
        secs_left = (c.expiry_ms - now_ms) / 1000.0
        # Wave 25 Regression Purge: EXCLUDE 5m & expiring (<240s) pin-gamma positions from 1h delta hedging!
        # Live forensics showed hedging a $6.50 5m snipe (-$95/1% pin gamma) with 40 1h contracts caused -$21.13 whipsaw bleed!
        if secs_left < 240.0 or c.horizon_tag == "5m":
            continue
        spot = live_spots.get(c.asset)
        vol = live_vols.get(c.asset)
        if not spot or not vol or spot <= 0:
            continue
        # Subtract locked risk-free triangle contracts across BOTH Kalshi and PMUS so locked pairs contribute 0 delta!
        lk = (
            locked_range_qty.get(tkr, 0)
            if c.contract_kind == "range"
            else locked_above_qty.get(tkr, 0)
        )
        rem_abs = max(0.0, abs(q_f) - lk)
        if rem_abs < 1.0:
            continue
        signed_unlocked = rem_abs if q_f > 0 else -rem_abs
        d_lo = digital_delta_per_dollar(strike=c.strike, spot=spot, sigma_ann=max(0.18, vol), secs_left=secs_left)
        if c.contract_kind == "range" and c.cap_strike is not None:
            d_hi = digital_delta_per_dollar(strike=c.cap_strike, spot=spot, sigma_ann=max(0.18, vol), secs_left=secs_left)
            d_unit = d_lo - d_hi
        else:
            d_unit = d_lo
        contrib = signed_unlocked * d_unit * (0.01 * spot)
        delta_1pct[c.asset] += contrib
        if c.horizon_tag == "1h":
            delta_1h_1pct[c.asset] += contrib

    # Wave 22 Horizon-Isolated & Correlated Cross-Asset Sum-Delta Protection:
    #   - Never let expiring 5m/15m positions mask massive 1h short/long gamma!
    #   - Trigger hedge on highest same-sign contributor if summed crypto delta breaches ±$14/1%!
    rounded_deltas = {k: round(v, 2) for k, v in sorted(delta_1pct.items()) if abs(v) >= 0.05}
    crypto_syms = ("BTC", "ETH", "SOL", "XRP", "DOGE")
    crypto_sum = sum(delta_1pct.get(s, 0.0) for s in crypto_syms)
    if abs(crypto_sum) >= 0.05:
        rounded_deltas["CRYPTO_SUM"] = round(crypto_sum, 2)
    hedge_targets: dict[str, float] = {}
    for asset in set(delta_1pct) | set(delta_1h_1pct):
        d_all = delta_1pct.get(asset, 0.0)
        d_1h = delta_1h_1pct.get(asset, 0.0)
        # Use whichever has larger magnitude (catches 1h gamma masked by expiring 15m positions!)
        eff_d = d_1h if (abs(d_1h) >= delta_threshold_usd_per_1pct and abs(d_1h) > abs(d_all)) else d_all
        if abs(eff_d) >= delta_threshold_usd_per_1pct:
            hedge_targets[asset] = eff_d
    if abs(crypto_sum) >= 14.0 and not hedge_targets:
        same_sign = [
            (abs(delta_1pct.get(s, 0.0)), s, delta_1pct.get(s, 0.0))
            for s in crypto_syms
            if delta_1pct.get(s, 0.0) * crypto_sum > 0 and abs(delta_1pct.get(s, 0.0)) >= 3.0
        ]
        if same_sign:
            same_sign.sort(reverse=True)
            _, top_s, _ = same_sign[0]
            hedge_targets[top_s] = crypto_sum

    active_sides = active_quote_sides or set()
    fc_map = free_cash or {}
    signals: list[FastSignal] = []

    def _venue_cash(c: TrackedContract) -> float:
        if c.venue is VenueKind.KALSHI:
            return float(kalshi_shard_cash.get(c.exchange_index, fc_map.get(VenueKind.KALSHI, Fraction(0))))
        return float(fc_map.get(c.venue, Fraction(0)))

    for asset, d_usd in hedge_targets.items():
        spot = live_spots.get(asset)
        vol = live_vols.get(asset)
        if not spot or not vol or spot <= 0:
            continue
        need_sell_yes = d_usd > 0  # Net LONG underlying -> sell YES (= buy NO) to neutralize!
        hedge_side = "sell_yes" if need_sell_yes else "buy_yes"

        # Find best-funded liquid ATM contract across BOTH PMUS and Kalshi (preferring reducing oversized positions!)
        best_c: TrackedContract | None = None
        best_score = -1.0
        best_d1 = 0.0
        best_fair = 0.5
        best_cash = 0.0
        for c in contracts:
            if (
                c.venue not in (VenueKind.KALSHI, VenueKind.PMUS)
                or c.asset != asset
                or c.contract_kind != "above"
                or c.cap_strike is not None
                or c.book is None
                or not c.book.executable
                or c.book.best_bid is None
                or c.book.best_ask is None
            ):
                continue
            secs_left = (c.expiry_ms - now_ms) / 1000.0
            if secs_left < 300.0 or secs_left > 5400.0:
                continue
            c_cash = _venue_cash(c)
            cur_p = float(positions.get((c.venue, c.instrument_id), Fraction(0)))
            reduces_existing = (cur_p >= 2.0 and need_sell_yes) or (cur_p <= -2.0 and not need_sell_yes)
            # Wave 25: NEVER open a brand-new single-timestamp BRTI `-updown-1h-` contract as a delta hedge!
            if "-updown-1h-" in c.instrument_id.lower() and not reduces_existing:
                continue
            # Require >= $3.00 venue cash unless this order directly reduces an existing PMUS position!
            if c_cash < 3.0 and not (reduces_existing and c.venue is VenueKind.PMUS):
                continue
            sprd = float(c.book.best_ask - c.book.best_bid)
            max_sprd = 0.08 if c.venue is VenueKind.PMUS else 0.03
            if sprd > max_sprd:
                continue
            mid = float((c.book.best_bid + c.book.best_ask) / 2)
            if not (0.20 <= mid <= 0.80):
                continue
            if (c.instrument_id, hedge_side) in active_sides:
                continue
            d1 = digital_delta_per_dollar(strike=c.strike, spot=spot, sigma_ann=max(0.18, vol), secs_left=secs_left) * (0.01 * spot)
            if d1 <= 0.05:
                continue
            p_fair, _ = asian_twap_binary_fair_prob(
                strike=c.strike, spot=spot, sigma_ann=vol, secs_left=secs_left, observed_final_60s=None, vol_haircut=0.92
            )
            sc = d1 / max(0.01, sprd) + (80.0 if reduces_existing else 0.0) + min(15.0, c_cash / 10.0)
            if sc > best_score:
                best_score = sc
                best_c = c
                best_d1 = d1
                best_fair = p_fair
                best_cash = c_cash

        if best_c is None or best_c.book is None or best_c.book.best_bid is None or best_c.book.best_ask is None:
            continue
        bb, ba = best_c.book.best_bid, best_c.book.best_ask
        cur_p_best = float(positions.get((best_c.venue, best_c.instrument_id), Fraction(0)))
        reduces_best = (cur_p_best >= 2.0 and need_sell_yes) or (cur_p_best <= -2.0 and not need_sell_yes)

        # Wave 18 Regression Purge: Strictly 0%-fee passive maker delta hedging!
        # NEVER fire taker Emergency IOC on PMUS (pays 9.5% taker fee + wide spread and caused 111-contract ETH spam!).
        # Emergency |delta| >= $25 improves urgency via tighter 1c penny-join INSIDE BBO (still 0% maker fee!).
        is_urgent = abs(d_usd) >= 25.0
        tif_hedge = "gtc"
        post_only_hedge = best_c.venue is VenueKind.KALSHI
        if need_sell_yes:
            fair_c = int(round(best_fair * 100))
            ba_c = int(round(float(ba) * 100))
            bb_c = int(round(float(bb) * 100))
            # Wave 25: require >= +1c passive cushion behind fair on non-urgent delta hedges (stops 0c adverse fills!)
            target_c = (bb_c + 1) if is_urgent else (fair_c + 1)
            q_c = max(bb_c + 1, min(ba_c - 1 if (ba_c - bb_c) >= 2 else ba_c, target_c))
            lim_px = Fraction(q_c, 100)
            if float(lim_px) < best_fair - (0.025 if is_urgent else 0.005) or lim_px <= bb:
                continue
            cost_per = 1.0 - float(lim_px)
        else:
            fair_c = int(round(best_fair * 100))
            ba_c = int(round(float(ba) * 100))
            bb_c = int(round(float(bb) * 100))
            target_c = (ba_c - 1) if is_urgent else (fair_c - 1)
            q_c = min(ba_c - 1, max(bb_c + 1 if (ba_c - bb_c) >= 2 else bb_c, target_c))
            lim_px = Fraction(q_c, 100)
            if float(lim_px) > best_fair + (0.025 if is_urgent else 0.005) or lim_px >= ba:
                continue
            cost_per = float(lim_px)

        # Wave 25 Anti-Overshoot Sizing: trim only excess delta above half-threshold (never overshoot across zero!)
        excess_d = max(abs(d_usd) * 0.45, abs(d_usd) - delta_threshold_usd_per_1pct * 0.45)
        cap_qty_max = 15
        target_q = max(2, int(round((excess_d * 0.65) / max(0.05, best_d1))))
        cash_cap_q = int((best_cash * 0.18) / max(0.05, cost_per)) if best_cash >= 3.0 else 0
        if reduces_best and best_c.venue is VenueKind.PMUS:
            qty_n = int(min(target_q, cap_qty_max, abs(cur_p_best)))
        else:
            qty_n = int(min(target_q, cap_qty_max, cash_cap_q))
        if qty_n >= 2 and qty_n * cost_per >= 1.05:
            hrs = max(0.01, (best_c.expiry_ms - now_ms) / 3_600_000.0)
            mode_lbl = "URGENT 0%-Maker" if is_urgent else "0%-Maker"
            signals.append(
                FastSignal(
                    pillar="tier0_portfolio_delta_hedge",
                    tier=0,
                    venue=best_c.venue,
                    instrument_id=f"{best_c.instrument_id}-dHedge",
                    event_id=best_c.event_id,
                    description=(
                        f"PORTFOLIO DELTA HEDGE ({asset} net {d_usd:+.1f}$/1% -> {best_c.venue.value.upper()}): {mode_lbl} {hedge_side.upper()} "
                        f"{qty_n} {best_c.instrument_id}@{float(lim_px):.2f} (fair {best_fair:.2f}, cuts {qty_n*best_d1:.1f}$/1% risk!)"
                    ),
                    hours_to_expiry=hrs,
                    capital_usd=round(qty_n * cost_per, 2),
                    velocity_score=(2680.0 if is_urgent else 2550.0) + abs(d_usd) * 5.0,
                    orders=(
                        LiveOrderRequest(
                            venue=best_c.venue,
                            instrument_id=best_c.instrument_id,
                            side=hedge_side,
                            quantity=Fraction(qty_n),
                            limit_price=lim_px,
                            time_in_force=tif_hedge,
                            post_only=post_only_hedge,
                            strategy_tag="tier0_portfolio_delta_hedge",
                            exchange_index=best_c.exchange_index,
                            reduce_only=reduces_best,
                        ),
                    ),
                    metadata={"asset": asset, "delta_1pct": round(d_usd, 2), "fair": round(best_fair, 4), "mode": "urgent_maker" if is_urgent else "maker"},
                )
            )

    signals.sort(key=lambda s: -s.velocity_score)
    return rounded_deltas, signals


def evaluate_range_inventory_hedges(
    *,
    contracts: list[TrackedContract],
    position_details: dict[tuple[VenueKind, str], PositionDetail],
    positions: dict[tuple[VenueKind, str], Fraction],
    kalshi_shard_cash: dict[int, Fraction],
    now_ms: int,
    active_range_quote_sides: set[tuple[str, str]] | None = None,
    locked_range_qty: dict[str, int] | None = None,
) -> list[FastSignal]:
    """Wave 9 Tier-0 Auto-Hedger & Replication-Backed Profit Harvester for Filled Kalshi Range Inventory!

    For every held Kalshi Range[K1, K2) position (`tier1_replication_range_mm` fills):
      H1 (`tier0_range_triangle_lock`): Locks the exact risk-free `Above(K1)` / `Above(K2)` hedge legs
          whenever `entry_cost + hedge_fee_cost <= $0.992` (long Range -> $1.00 payout) or `<= $1.992`
          (short Range -> $2.00 payout), netting against already-locked A1/A2 inventory so it NEVER double-hedges!
      H2 (`tier0_range_profit_exit`): Instant IOC `reduce_only` profit harvest on the Range book whenever
          fee-adjusted exit proceeds beat BOTH `entry_cost + 3.0c` AND `fair_held + 1.5c`!
      H3 (`tier0_range_exit_mm`): 0%-fee `post_only` `reduce_only` resting profit-taking quote inside the wide
          Range spread (anchored strictly >= +3c above entry AND >= +2c better than exact `p_rep = A1 - A2`)!
    """
    if not position_details:
        return []
    from collections import defaultdict

    aboves_by_cluster: dict[tuple[str, int, int], list[TrackedContract]] = defaultdict(list)
    contract_map: dict[tuple[VenueKind, str], TrackedContract] = {}
    for c in contracts:
        contract_map[(c.venue, c.instrument_id)] = c
        if (
            c.venue is VenueKind.KALSHI
            and c.contract_kind == "above"
            and c.book is not None
            and c.book.executable
            and c.strike > 0
        ):
            aboves_by_cluster[(c.asset, c.expiry_ms // 10_000, c.exchange_index)].append(c)
    for cl in aboves_by_cluster.values():
        cl.sort(key=lambda x: x.strike)

    active_sides = active_range_quote_sides or set()
    signals: list[FastSignal] = []

    for key, pos in position_details.items():
        if key[0] is not VenueKind.KALSHI:
            continue
        abs_qty = int(abs(float(pos.net_qty)))
        if abs_qty < 1:
            continue
        r = contract_map.get(key)
        if r is None or r.contract_kind != "range" or r.book is None or not r.book.executable:
            continue
        secs_left = (r.expiry_ms - now_ms) / 1000.0
        if secs_left < 12.0:
            continue
        aboves = aboves_by_cluster.get((r.asset, r.expiry_ms // 10_000, r.exchange_index), [])
        pair = _find_range_above_pair(r, aboves)
        if pair is None:
            continue
        a1, a2 = pair
        rb, b1, b2 = r.book, a1.book, a2.book
        if (
            b1 is None or b2 is None
            or b1.best_bid is None or b1.best_ask is None
            or b2.best_bid is None or b2.best_ask is None
        ):
            continue
        # Require crisp liquid Above anchor books (<= 4c spread)
        if float(b1.best_ask - b1.best_bid) > 0.04 or float(b2.best_ask - b2.best_bid) > 0.04:
            continue

        is_long_range = pos.net_qty > 0
        pos_a1 = float(positions.get((VenueKind.KALSHI, a1.instrument_id), Fraction(0)))
        pos_a2 = float(positions.get((VenueKind.KALSHI, a2.instrument_id), Fraction(0)))
        prev_locked = int((locked_range_qty or {}).get(r.instrument_id, 0))
        if is_long_range:
            # Long Range (+Q) is locked by (-Q on A1, +Q on A2)
            already_locked = max(prev_locked, int(min(abs_qty, max(0.0, -pos_a1), max(0.0, pos_a2))))
        else:
            # Short Range (-Q) is locked by (+Q on A1, -Q on A2)
            already_locked = max(prev_locked, int(min(abs_qty, max(0.0, pos_a1), max(0.0, -pos_a2))))
        unhedged_qty = abs_qty - already_locked
        if unhedged_qty < 1:
            continue

        p_rep = max(0.01, min(0.99, float((b1.best_bid + b1.best_ask) / 2 - (b2.best_bid + b2.best_ask) / 2)))
        entry_cost = float(pos.avg_entry_price)  # YES cost if long, NO cost if short
        avail_cash = float(kalshi_shard_cash.get(r.exchange_index, Fraction(0)))
        hrs = max(0.01, secs_left / 3600.0)
        ex_idx = r.exchange_index

        # ---- H1A (Wave 11 Bug-B Fix): Single-Leg IOC Completion FIRST when one hedge leg is ALREADY held! ----
        # Prevents buying 2x on A2 when we already hold +Q on A2 (or -Q on A1)!
        locked_emitted = False
        if unhedged_qty >= 2 and avail_cash >= 2.0:
            if is_long_range:
                have_a1_s = max(0, int(-pos_a1) - already_locked)
                have_a2_l = max(0, int(pos_a2) - already_locked)
                if have_a2_l >= 2 and have_a1_s == 0 and b1.fee_adjusted_ladder.bids:
                    cost_no_a1 = 1.0 - float(b1.fee_adjusted_ladder.bids[0].price)
                    ref_a2 = float(b2.best_ask)
                    net_1l = 1.0 - (entry_cost + ref_a2 + cost_no_a1)
                    if net_1l >= 0.008:
                        q_a1 = float(b1.raw_ladder.bids[0].quantity)
                        qty_n = int(min(unhedged_qty, have_a2_l, q_a1, (avail_cash * 0.45) / max(0.05, 1.0 - float(b1.best_bid))))
                        if qty_n >= 2 and qty_n * (1.0 - float(b1.best_bid)) >= 1.05:
                            signals.append(
                                FastSignal(
                                    pillar="tier0_range_triangle_lock",
                                    tier=0,
                                    venue=VenueKind.KALSHI,
                                    instrument_id=f"{r.instrument_id}-lock1A1",
                                    event_id=r.event_id,
                                    description=f"1-LEG IOC TRI-LOCK (Long {r.instrument_id}@{entry_cost:.2f}, already +{have_a2_l} A2): NO({a1.instrument_id})@{1-float(b1.best_bid):.2f} (+{net_1l*100:.1f}c!)",
                                    hours_to_expiry=hrs,
                                    capital_usd=round(qty_n * (1.0 - float(b1.best_bid)), 2),
                                    velocity_score=3450.0 + net_1l * 500.0,
                                    orders=(
                                        LiveOrderRequest(
                                            venue=VenueKind.KALSHI, instrument_id=a1.instrument_id, side="sell_yes",
                                            quantity=Fraction(qty_n), limit_price=b1.best_bid, time_in_force="ioc",
                                            strategy_tag="tier0_range_triangle_lock", exchange_index=ex_idx,
                                            reduce_only=(pos_a1 >= qty_n),
                                        ),
                                    ),
                                    metadata={"net_edge": round(net_1l, 4), "qty": qty_n, "range_ticker": r.instrument_id, "single_leg": True},
                                )
                            )
                            locked_emitted = True
                elif have_a1_s >= 2 and have_a2_l == 0 and b2.fee_adjusted_ladder.asks:
                    cost_a2 = float(b2.fee_adjusted_ladder.asks[0].price)
                    ref_no_a1 = 1.0 - float(b1.best_bid)
                    net_1l = 1.0 - (entry_cost + cost_a2 + ref_no_a1)
                    if net_1l >= 0.008:
                        q_a2 = float(b2.raw_ladder.asks[0].quantity)
                        qty_n = int(min(unhedged_qty, have_a1_s, q_a2, (avail_cash * 0.45) / max(0.05, float(b2.best_ask))))
                        if qty_n >= 2 and qty_n * float(b2.best_ask) >= 1.05:
                            signals.append(
                                FastSignal(
                                    pillar="tier0_range_triangle_lock",
                                    tier=0,
                                    venue=VenueKind.KALSHI,
                                    instrument_id=f"{r.instrument_id}-lock1A2",
                                    event_id=r.event_id,
                                    description=f"1-LEG IOC TRI-LOCK (Long {r.instrument_id}@{entry_cost:.2f}, already -{have_a1_s} A1): +{a2.instrument_id}@{float(b2.best_ask):.2f} (+{net_1l*100:.1f}c!)",
                                    hours_to_expiry=hrs,
                                    capital_usd=round(qty_n * float(b2.best_ask), 2),
                                    velocity_score=3450.0 + net_1l * 500.0,
                                    orders=(
                                        LiveOrderRequest(
                                            venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="buy_yes",
                                            quantity=Fraction(qty_n), limit_price=b2.best_ask, time_in_force="ioc",
                                            strategy_tag="tier0_range_triangle_lock", exchange_index=ex_idx,
                                            reduce_only=(pos_a2 <= -qty_n),
                                        ),
                                    ),
                                    metadata={"net_edge": round(net_1l, 4), "qty": qty_n, "range_ticker": r.instrument_id, "single_leg": True},
                                )
                            )
                            locked_emitted = True

        # ---- H1: Instant 2-Leg Risk-Free Locked Triangle Hedge (Long Range + A2 + NO(A1) == $1; Short Range + A1 + NO(A2) == $2) ----
        if not locked_emitted and unhedged_qty >= 2 and avail_cash >= 2.50:
            if is_long_range and b2.fee_adjusted_ladder.asks and b1.fee_adjusted_ladder.bids:
                cost_a2 = float(b2.fee_adjusted_ladder.asks[0].price)
                cost_no_a1 = 1.0 - float(b1.fee_adjusted_ladder.bids[0].price)
                tot_lock = entry_cost + cost_a2 + cost_no_a1
                net_lock_edge = 1.0 - tot_lock
                if net_lock_edge >= 0.008:
                    q_a2 = float(b2.raw_ladder.asks[0].quantity)
                    q_a1 = float(b1.raw_ladder.bids[0].quantity)
                    hedge_cash_per = max(0.05, float(b2.best_ask) + (1.0 - float(b1.best_bid)))
                    qty_n = int(min(unhedged_qty, q_a2, q_a1, (avail_cash * 0.45) / hedge_cash_per))
                    if qty_n >= 2 and qty_n * float(b2.best_ask) >= 1.05 and qty_n * (1.0 - float(b1.best_bid)) >= 1.05:
                        qty = Fraction(qty_n)
                        l_a2 = LiveOrderRequest(
                            venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="buy_yes",
                            quantity=qty, limit_price=b2.best_ask, time_in_force="ioc",
                            strategy_tag="tier0_range_triangle_lock", exchange_index=ex_idx,
                            reduce_only=(pos_a2 <= -qty_n),
                        )
                        l_a1 = LiveOrderRequest(
                            venue=VenueKind.KALSHI, instrument_id=a1.instrument_id, side="sell_yes",
                            quantity=qty, limit_price=b1.best_bid, time_in_force="ioc",
                            strategy_tag="tier0_range_triangle_lock", exchange_index=ex_idx,
                            reduce_only=(pos_a1 >= qty_n),
                        )
                        legs = (l_a2, l_a1) if q_a2 <= q_a1 else (l_a1, l_a2)
                        cap = qty_n * hedge_cash_per
                        signals.append(
                            FastSignal(
                                pillar="tier0_range_triangle_lock",
                                tier=0,
                                venue=VenueKind.KALSHI,
                                instrument_id=f"{r.instrument_id}-lockL",
                                event_id=r.event_id,
                                description=f"LOCK RISK-FREE TRIANGLE (Long {r.instrument_id}@{entry_cost:.2f}): +{a2.instrument_id}@{float(b2.best_ask):.2f} + NO({a1.instrument_id})@{1-float(b1.best_bid):.2f} = ${tot_lock:.3f} (+{net_lock_edge*100:.1f}c locked!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=3400.0 + net_lock_edge * 500.0,
                                orders=legs,
                                metadata={"net_edge": round(net_lock_edge, 4), "qty": qty_n, "range_ticker": r.instrument_id},
                            )
                        )
                        locked_emitted = True
            elif (not is_long_range) and b1.fee_adjusted_ladder.asks and b2.fee_adjusted_ladder.bids:
                cost_a1 = float(b1.fee_adjusted_ladder.asks[0].price)
                cost_no_a2 = 1.0 - float(b2.fee_adjusted_ladder.bids[0].price)
                tot_lock = entry_cost + cost_a1 + cost_no_a2
                net_lock_edge = 2.0 - tot_lock
                if net_lock_edge >= 0.008:
                    q_a1 = float(b1.raw_ladder.asks[0].quantity)
                    q_a2 = float(b2.raw_ladder.bids[0].quantity)
                    hedge_cash_per = max(0.05, float(b1.best_ask) + (1.0 - float(b2.best_bid)))
                    qty_n = int(min(unhedged_qty, q_a1, q_a2, (avail_cash * 0.45) / hedge_cash_per))
                    if qty_n >= 2 and qty_n * float(b1.best_ask) >= 1.05 and qty_n * (1.0 - float(b2.best_bid)) >= 1.05:
                        qty = Fraction(qty_n)
                        l_a1 = LiveOrderRequest(
                            venue=VenueKind.KALSHI, instrument_id=a1.instrument_id, side="buy_yes",
                            quantity=qty, limit_price=b1.best_ask, time_in_force="ioc",
                            strategy_tag="tier0_range_triangle_lock", exchange_index=ex_idx,
                            reduce_only=(pos_a1 <= -qty_n),
                        )
                        l_a2 = LiveOrderRequest(
                            venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="sell_yes",
                            quantity=qty, limit_price=b2.best_bid, time_in_force="ioc",
                            strategy_tag="tier0_range_triangle_lock", exchange_index=ex_idx,
                            reduce_only=(pos_a2 >= qty_n),
                        )
                        legs = (l_a1, l_a2) if q_a1 <= q_a2 else (l_a2, l_a1)
                        cap = qty_n * hedge_cash_per
                        signals.append(
                            FastSignal(
                                pillar="tier0_range_triangle_lock",
                                tier=0,
                                venue=VenueKind.KALSHI,
                                instrument_id=f"{r.instrument_id}-lockS",
                                event_id=r.event_id,
                                description=f"LOCK RISK-FREE TRIANGLE (Short {r.instrument_id} NO@{entry_cost:.2f}): +{a1.instrument_id}@{float(b1.best_ask):.2f} + NO({a2.instrument_id})@{1-float(b2.best_bid):.2f} = ${tot_lock:.3f}/2 (+{net_lock_edge*100:.1f}c locked!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=3400.0 + net_lock_edge * 500.0,
                                orders=legs,
                                metadata={"net_edge": round(net_lock_edge, 4), "qty": qty_n, "range_ticker": r.instrument_id},
                            )
                        )
                        locked_emitted = True

        if locked_emitted:
            continue

        # ---- H2: Instant IOC Profit Harvest on Range Book (beats BOTH entry + 3c AND exact p_rep + 1.5c!) ----
        if is_long_range:
            if rb.fee_adjusted_ladder.bids and rb.best_bid is not None:
                fee_exit = float(rb.fee_adjusted_ladder.bids[0].price)
                avail_q = int(float(rb.raw_ladder.bids[0].quantity))
                if avail_q >= 1 and fee_exit >= max(entry_cost + 0.03, p_rep + 0.015):
                    cq = min(unhedged_qty, avail_q)
                    signals.append(
                        FastSignal(
                            pillar="tier0_range_profit_exit",
                            tier=0,
                            venue=VenueKind.KALSHI,
                            instrument_id=r.instrument_id,
                            event_id=r.event_id,
                            description=f"RANGE PROFIT IOC EXIT: Sell {cq} {r.instrument_id}@{float(rb.best_bid):.2f} (net ${fee_exit:.2f} vs cost ${entry_cost:.2f}, A1-A2={p_rep:.2f})",
                            hours_to_expiry=hrs,
                            capital_usd=round(cq * float(rb.best_bid), 2),
                            velocity_score=3250.0 + (fee_exit - entry_cost) * 200.0,
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.KALSHI, instrument_id=r.instrument_id, side="sell_yes",
                                    quantity=Fraction(cq), limit_price=rb.best_bid, time_in_force="ioc",
                                    post_only=False, strategy_tag="tier0_range_profit_exit",
                                    exchange_index=ex_idx, reduce_only=True,
                                ),
                            ),
                            metadata={"p_rep": round(p_rep, 4), "entry": round(entry_cost, 4), "a1": a1.instrument_id, "a2": a2.instrument_id},
                        )
                    )
                    continue
        else:
            if rb.fee_adjusted_ladder.asks and rb.best_ask is not None:
                fee_exit_no = 1.0 - float(rb.fee_adjusted_ladder.asks[0].price)
                avail_q = int(float(rb.raw_ladder.asks[0].quantity))
                if avail_q >= 1 and fee_exit_no >= max(entry_cost + 0.03, (1.0 - p_rep) + 0.015):
                    cq = min(unhedged_qty, avail_q)
                    signals.append(
                        FastSignal(
                            pillar="tier0_range_profit_exit",
                            tier=0,
                            venue=VenueKind.KALSHI,
                            instrument_id=r.instrument_id,
                            event_id=r.event_id,
                            description=f"RANGE PROFIT IOC EXIT: Cover {cq} {r.instrument_id}@{float(rb.best_ask):.2f} (net NO ${fee_exit_no:.2f} vs cost ${entry_cost:.2f}, 1-rep={1-p_rep:.2f})",
                            hours_to_expiry=hrs,
                            capital_usd=round(cq * (1.0 - float(rb.best_ask)), 2),
                            velocity_score=3250.0 + (fee_exit_no - entry_cost) * 200.0,
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.KALSHI, instrument_id=r.instrument_id, side="buy_yes",
                                    quantity=Fraction(cq), limit_price=rb.best_ask, time_in_force="ioc",
                                    post_only=False, strategy_tag="tier0_range_profit_exit",
                                    exchange_index=ex_idx, reduce_only=True,
                                ),
                            ),
                            metadata={"p_rep": round(p_rep, 4), "entry": round(entry_cost, 4), "a1": a1.instrument_id, "a2": a2.instrument_id},
                        )
                    )
                    continue

        # ---- H2B (Wave 10 Vector-1): 0%-Fee Passive Maker Triangle Lock (`tier0_range_maker_lock`)! ----
        # When Kalshi's ~3.5c double-taker fee blocks immediate IOC lock H1, post 0%-fee `post_only` orders on A1 & A2
        # whenever passive lock clears >= +2.5c guaranteed profit (protected sub-second by Adverse-Selection Shield)!
        if unhedged_qty >= 2 and secs_left >= 120.0 and avail_cash >= 3.0:
            if is_long_range:
                px_a1 = (b1.best_ask - Fraction(1, 100)) if (b1.best_ask - b1.best_bid) >= Fraction(2, 100) else b1.best_ask
                px_a2 = (b2.best_bid + Fraction(1, 100)) if (b2.best_ask - b2.best_bid) >= Fraction(2, 100) else b2.best_bid
                net_mk = float(px_a1 - px_a2) - entry_cost
                # Single-leg completion when one hedge leg is ALREADY in portfolio inventory (zero legging risk!)
                have_a1_short = max(0, int(-pos_a1) - already_locked)
                have_a2_long = max(0, int(pos_a2) - already_locked)
                if net_mk >= 0.020 and have_a1_short >= 2 and have_a2_long == 0 and (a2.instrument_id, "buy_yes") not in active_sides:
                    qty_c = int(min(unhedged_qty, have_a1_short, (avail_cash * 0.35) / max(0.03, float(px_a2))))
                    if qty_c >= 2 and qty_c * float(px_a2) >= 1.05:
                        signals.append(
                            FastSignal(
                                pillar="tier0_range_maker_lock",
                                tier=0,
                                venue=VenueKind.KALSHI,
                                instrument_id=f"{r.instrument_id}-mkLock1L",
                                event_id=r.event_id,
                                description=f"0%-FEE 1-LEG TRI-LOCK (Long {r.instrument_id}@{entry_cost:.2f}, already short A1): Bid {qty_c} {a2.instrument_id}@{float(px_a2):.2f} (+{net_mk*100:.1f}c locked!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(qty_c * float(px_a2), 2),
                                velocity_score=2950.0 + net_mk * 300.0,
                                orders=(
                                    LiveOrderRequest(
                                        venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="buy_yes",
                                        quantity=Fraction(qty_c), limit_price=px_a2, time_in_force="gtc",
                                        post_only=True, strategy_tag="tier0_range_maker_lock", exchange_index=ex_idx,
                                    ),
                                ),
                                metadata={"a1": a1.instrument_id, "a2": a2.instrument_id, "range_ticker": r.instrument_id, "entry_cost": round(entry_cost, 4), "is_long_range": True, "single_leg": True},
                            )
                        )
                elif net_mk >= 0.025 and (a1.instrument_id, "sell_yes") not in active_sides and (a2.instrument_id, "buy_yes") not in active_sides:
                    mk_cash_per = max(0.05, float(px_a2) + (1.0 - float(px_a1)))
                    qty_m = int(min(unhedged_qty, (avail_cash * 0.35) / mk_cash_per))
                    if qty_m >= 2 and qty_m * float(px_a2) >= 1.05 and qty_m * (1.0 - float(px_a1)) >= 1.05:
                        signals.append(
                            FastSignal(
                                pillar="tier0_range_maker_lock",
                                tier=0,
                                venue=VenueKind.KALSHI,
                                instrument_id=f"{r.instrument_id}-mkLockL",
                                event_id=r.event_id,
                                description=f"0%-FEE MAKER TRI-LOCK (Long {r.instrument_id}@{entry_cost:.2f}): Offer {a1.instrument_id}@{float(px_a1):.2f} + Bid {a2.instrument_id}@{float(px_a2):.2f} (+{net_mk*100:.1f}c risk-free!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(qty_m * mk_cash_per, 2),
                                velocity_score=2850.0 + net_mk * 300.0,
                                orders=(
                                    LiveOrderRequest(
                                        venue=VenueKind.KALSHI, instrument_id=a1.instrument_id, side="sell_yes",
                                        quantity=Fraction(qty_m), limit_price=px_a1, time_in_force="gtc",
                                        post_only=True, strategy_tag="tier0_range_maker_lock", exchange_index=ex_idx,
                                    ),
                                    LiveOrderRequest(
                                        venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="buy_yes",
                                        quantity=Fraction(qty_m), limit_price=px_a2, time_in_force="gtc",
                                        post_only=True, strategy_tag="tier0_range_maker_lock", exchange_index=ex_idx,
                                    ),
                                ),
                                metadata={"a1": a1.instrument_id, "a2": a2.instrument_id, "range_ticker": r.instrument_id, "entry_cost": round(entry_cost, 4), "is_long_range": True},
                            )
                        )
            else:
                px_a1 = (b1.best_bid + Fraction(1, 100)) if (b1.best_ask - b1.best_bid) >= Fraction(2, 100) else b1.best_bid
                px_a2 = (b2.best_ask - Fraction(1, 100)) if (b2.best_ask - b2.best_bid) >= Fraction(2, 100) else b2.best_ask
                net_mk = (1.0 - entry_cost) - float(px_a1 - px_a2)
                if net_mk >= 0.025 and (a1.instrument_id, "buy_yes") not in active_sides and (a2.instrument_id, "sell_yes") not in active_sides:
                    mk_cash_per = max(0.05, float(px_a1) + (1.0 - float(px_a2)))
                    qty_m = int(min(unhedged_qty, (avail_cash * 0.35) / mk_cash_per))
                    if qty_m >= 2 and qty_m * float(px_a1) >= 1.05 and qty_m * (1.0 - float(px_a2)) >= 1.05:
                        signals.append(
                            FastSignal(
                                pillar="tier0_range_maker_lock",
                                tier=0,
                                venue=VenueKind.KALSHI,
                                instrument_id=f"{r.instrument_id}-mkLockS",
                                event_id=r.event_id,
                                description=f"0%-FEE MAKER TRI-LOCK (Short {r.instrument_id} NO@{entry_cost:.2f}): Bid {a1.instrument_id}@{float(px_a1):.2f} + Offer {a2.instrument_id}@{float(px_a2):.2f} (+{net_mk*100:.1f}c risk-free!)",
                                hours_to_expiry=hrs,
                                capital_usd=round(qty_m * mk_cash_per, 2),
                                velocity_score=2850.0 + net_mk * 300.0,
                                orders=(
                                    LiveOrderRequest(
                                        venue=VenueKind.KALSHI, instrument_id=a1.instrument_id, side="buy_yes",
                                        quantity=Fraction(qty_m), limit_price=px_a1, time_in_force="gtc",
                                        post_only=True, strategy_tag="tier0_range_maker_lock", exchange_index=ex_idx,
                                    ),
                                    LiveOrderRequest(
                                        venue=VenueKind.KALSHI, instrument_id=a2.instrument_id, side="sell_yes",
                                        quantity=Fraction(qty_m), limit_price=px_a2, time_in_force="gtc",
                                        post_only=True, strategy_tag="tier0_range_maker_lock", exchange_index=ex_idx,
                                    ),
                                ),
                                metadata={"a1": a1.instrument_id, "a2": a2.instrument_id, "range_ticker": r.instrument_id, "entry_cost": round(entry_cost, 4), "is_long_range": False},
                            )
                        )

        # ---- H3: 0%-Fee `post_only` `reduce_only` Profit-Taking Quote Inside Wide Range Spread! ----
        if secs_left >= 90.0 and rb.best_bid is not None and rb.best_ask is not None:
            bb_c = int(round(float(rb.best_bid) * 100))
            ba_c = int(round(float(rb.best_ask) * 100))
            rep_c = int(round(p_rep * 100))
            if is_long_range:
                if (r.instrument_id, "sell_yes") in active_sides:
                    continue
                min_exit_c = max(bb_c + 1, int(round(entry_cost * 100)) + 3, rep_c + 2)
                # Improve best ask by 1c when profitable, or cap at rep + 4c so we stay near top of book!
                q_exit_c = max(min_exit_c, min(ba_c - 1, rep_c + 4))
                if bb_c < q_exit_c <= 94:
                    qx = Fraction(q_exit_c, 100)
                    signals.append(
                        FastSignal(
                            pillar="tier0_range_exit_mm",
                            tier=0,
                            venue=VenueKind.KALSHI,
                            instrument_id=f"{r.instrument_id}-exitMM",
                            event_id=r.event_id,
                            description=f"0%-FEE RANGE EXIT MM: Offer {unhedged_qty} {r.instrument_id}@{float(qx):.2f} (cost ${entry_cost:.2f}, A1-A2={p_rep:.2f}, mkt {bb_c}/{ba_c}c -> +{(float(qx)-entry_cost)*100:.0f}c!)",
                            hours_to_expiry=hrs,
                            capital_usd=round(unhedged_qty * float(qx), 2),
                            velocity_score=2600.0 + (float(qx) - entry_cost) * 100.0,
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.KALSHI, instrument_id=r.instrument_id, side="sell_yes",
                                    quantity=Fraction(unhedged_qty), limit_price=qx, time_in_force="gtc",
                                    post_only=True, strategy_tag="tier0_range_exit_mm",
                                    exchange_index=ex_idx, reduce_only=True,
                                ),
                            ),
                            metadata={"p_rep": round(p_rep, 4), "entry": round(entry_cost, 4), "a1": a1.instrument_id, "a2": a2.instrument_id, "range_ticker": r.instrument_id},
                        )
                    )
            else:
                if (r.instrument_id, "buy_yes") in active_sides:
                    continue
                entry_yes_c = int(round((1.0 - entry_cost) * 100))
                max_exit_c = min(ba_c - 1, entry_yes_c - 3, rep_c - 2)
                q_exit_c = min(max_exit_c, max(bb_c + 1, rep_c - 4))
                if 5 <= q_exit_c < ba_c:
                    qx = Fraction(q_exit_c, 100)
                    signals.append(
                        FastSignal(
                            pillar="tier0_range_exit_mm",
                            tier=0,
                            venue=VenueKind.KALSHI,
                            instrument_id=f"{r.instrument_id}-exitMM",
                            event_id=r.event_id,
                            description=f"0%-FEE RANGE EXIT MM: Bid {unhedged_qty} {r.instrument_id}@{float(qx):.2f} (short@{entry_yes_c}c, A1-A2={p_rep:.2f}, mkt {bb_c}/{ba_c}c -> +{(entry_yes_c - q_exit_c):.0f}c!)",
                            hours_to_expiry=hrs,
                            capital_usd=round(unhedged_qty * float(qx), 2),
                            velocity_score=2600.0 + (entry_yes_c - q_exit_c),
                            orders=(
                                LiveOrderRequest(
                                    venue=VenueKind.KALSHI, instrument_id=r.instrument_id, side="buy_yes",
                                    quantity=Fraction(unhedged_qty), limit_price=qx, time_in_force="gtc",
                                    post_only=True, strategy_tag="tier0_range_exit_mm",
                                    exchange_index=ex_idx, reduce_only=True,
                                ),
                            ),
                            metadata={"p_rep": round(p_rep, 4), "entry": round(entry_cost, 4), "a1": a1.instrument_id, "a2": a2.instrument_id, "range_ticker": r.instrument_id},
                        )
                    )

    signals.sort(key=lambda s: -s.velocity_score)
    return signals

def find_stale_resting_range_quotes(
    *,
    resting_quotes: dict[str, dict[str, Any]],
    contracts: dict[tuple[VenueKind, str], TrackedContract],
    positions: dict[tuple[VenueKind, str], Fraction],
    now_ms: int,
    now_mono: float,
    max_age_sec: float = 45.0,
) -> list[tuple[str, int, str]]:
    """Wave 9 Sub-Second Adverse-Selection Shield for resting 0%-fee Range quotes.

    Returns `[(order_id, exchange_index, reason), ...]` to cancel IMMEDIATELY when:
      1. Live exact replication fair `p_rep = mid(A1) - mid(A2)` moves within `1.5c` (entry) or `1.0c` (exit)
         of our resting quote (eliminates stale-quote adverse selection!).
      2. Either anchor `Above` book spread widens beyond `4c` (anchor lost).
      3. Entry quote filled (position opened) or Exit quote filled (position flattened).
      4. Quote age >= 45s or entry quote inside final 90s before expiry.
    """
    to_cancel: list[tuple[str, int, str]] = []
    for oid, q in list(resting_quotes.items()):
        tkr = str(q.get("instrument_id") or "")
        side = str(q.get("side") or "")
        px = float(q.get("limit_price") or 0.0)
        ex_idx = int(q.get("exchange_index") or 2)
        tag = str(q.get("tag") or "")
        a1_id = str(q.get("a1") or "")
        a2_id = str(q.get("a2") or "")
        created_mono = float(q.get("created_mono") or 0.0)

        if now_mono - created_mono >= max_age_sec:
            to_cancel.append((oid, ex_idx, "max_age"))
            continue

        pos_qty = abs(float(positions.get((VenueKind.KALSHI, tkr), Fraction(0))))
        if tag == "tier1_replication_range_mm" and pos_qty >= 1.0:
            to_cancel.append((oid, ex_idx, "entry_filled"))
            continue
        if tag == "tier0_range_exit_mm" and pos_qty < 1.0:
            to_cancel.append((oid, ex_idx, "exit_filled"))
            continue
        if tag == "tier0_range_maker_lock":
            rtkr = str(q.get("range_ticker") or "")
            r_pos = abs(float(positions.get((VenueKind.KALSHI, rtkr), Fraction(0))))
            if r_pos < 1.0:
                to_cancel.append((oid, ex_idx, "range_closed"))
                continue

        if tag == "tier0_portfolio_delta_hedge":
            rc_dh = contracts.get((VenueKind.KALSHI, tkr))
            if rc_dh is None or (rc_dh.expiry_ms - now_ms) < 180_000 or (now_mono - created_mono) >= 30.0:
                to_cancel.append((oid, ex_idx, "delta_hedge_refresh"))
            continue

        if tag == "tier1_ladder_interp_mm":
            if pos_qty >= 1.0 or (now_mono - created_mono) >= 35.0:
                to_cancel.append((oid, ex_idx, "interp_done_or_age"))
                continue
            cl_k = contracts.get((VenueKind.KALSHI, str(q.get("lo_id") or "")))
            ch_k = contracts.get((VenueKind.KALSHI, str(q.get("hi_id") or "")))
            if (
                cl_k is None or ch_k is None
                or cl_k.book is None or ch_k.book is None
                or cl_k.book.best_bid is None or cl_k.book.best_ask is None
                or ch_k.book.best_bid is None or ch_k.book.best_ask is None
            ):
                to_cancel.append((oid, ex_idx, "interp_anchor_missing"))
                continue
            ml = float((cl_k.book.best_bid + cl_k.book.best_ask) / 2)
            mh = float((ch_k.book.best_bid + ch_k.book.best_ask) / 2)
            w_hi = float(q.get("w_hi") or 0.5)
            p_int = max(mh, min(ml, ml + w_hi * (mh - ml)))
            if side == "buy_yes" and px > p_int - 0.015:
                to_cancel.append((oid, ex_idx, f"adverse_interp_bid({px:.2f}>{p_int-0.015:.2f})"))
            elif side == "sell_yes" and px < p_int + 0.015:
                to_cancel.append((oid, ex_idx, f"adverse_interp_ask({px:.2f}<{p_int+0.015:.2f})"))
            continue

        rc = contracts.get((VenueKind.KALSHI, str(q.get("range_ticker") or tkr)))
        if rc is None or (tag in ("tier1_replication_range_mm", "tier0_range_maker_lock") and (rc.expiry_ms - now_ms) < 90_000):
            to_cancel.append((oid, ex_idx, "near_expiry"))
            continue

        c1 = contracts.get((VenueKind.KALSHI, a1_id))
        c2 = contracts.get((VenueKind.KALSHI, a2_id))
        if (
            c1 is None or c2 is None
            or c1.book is None or c2.book is None
            or c1.book.best_bid is None or c1.book.best_ask is None
            or c2.book.best_bid is None or c2.book.best_ask is None
        ):
            to_cancel.append((oid, ex_idx, "anchor_missing"))
            continue
        if float(c1.book.best_ask - c1.book.best_bid) > 0.04 or float(c2.book.best_ask - c2.book.best_bid) > 0.04:
            to_cancel.append((oid, ex_idx, "anchor_wide"))
            continue

        p_rep = float((c1.book.best_bid + c1.book.best_ask) / 2 - (c2.book.best_bid + c2.book.best_ask) / 2)
        if tag == "tier0_range_maker_lock":
            entry_c = float(q.get("entry_cost") or 0.0)
            is_lr = bool(q.get("is_long_range", True))
            live_edge = (p_rep - entry_c) if is_lr else ((1.0 - entry_c) - p_rep)
            if live_edge < 0.010:
                to_cancel.append((oid, ex_idx, f"maker_lock_edge_gone({live_edge:.3f})"))
            continue
        min_cushion = 0.015 if tag == "tier1_replication_range_mm" else 0.010
        if side == "buy_yes" and px > p_rep - min_cushion:
            to_cancel.append((oid, ex_idx, f"adverse_bid({px:.2f}>{p_rep - min_cushion:.2f})"))
        elif side == "sell_yes" and px < p_rep + min_cushion:
            to_cancel.append((oid, ex_idx, f"adverse_ask({px:.2f}<{p_rep + min_cushion:.2f})"))

    return to_cancel


def evaluate_fast_signals(
    *,
    contracts: list[TrackedContract],
    live_spots: dict[str, float],
    live_vols: dict[str, float],
    fresh_spot_mono: dict[str, float],
    twap_1s_buffers: dict[str, deque[tuple[int, float]]],
    impulse_buffers: dict[str, deque[tuple[float, float]]] | None = None,
    free_cash: dict[VenueKind, Fraction],
    venue_equity: dict[VenueKind, Fraction],
    kalshi_shard_cash: dict[int, Fraction],
    positions: dict[tuple[VenueKind, str], Fraction],
    event_exposures: dict[tuple[VenueKind, str], Fraction],
    now_ms: int,
    now_mono: float,
    kelly_fraction: float = 0.55,
    opra_stress: float = 1.0,
    opra_stress_crypto: float | None = None,
    opra_stress_equity: float | None = None,
    active_range_quote_sides: set[tuple[str, str]] | None = None,
    allow_kalshi_snipe: bool = True,
) -> list[FastSignal]:
    """Pure sub-millisecond in-memory hot evaluator across ALL 4 high-velocity pillars."""
    out: list[FastSignal] = []

    # 1. Tier-1 Exact Cross-Venue Arbitrage (PMUS 15M/1h <-> Kalshi 15M/1h + Wave 31A Exact Positive-Drift & Bottleneck Skew!)
    kalshi_s2 = kalshi_shard_cash.get(2, free_cash.get(VenueKind.KALSHI, Fraction(0)))
    x_free = {VenueKind.PMUS: free_cash.get(VenueKind.PMUS, Fraction(0)), VenueKind.KALSHI: kalshi_s2}
    out.extend(
        detect_cross_venue_exact_arb(
            contracts,
            free_cash=x_free,
            now_ms=now_ms,
            venue_equity=venue_equity,
            live_spots=live_spots,
            live_vols=live_vols,
        )
    )

    # 1B. Wave 8/9 Tier-1 Kalshi-Internal Structural Arb (Monotonicity + 3-Leg Range/Above Triangles + Exact Replication Range MM!)
    out.extend(
        detect_kalshi_structural_arb(
            contracts,
            kalshi_shard_cash=kalshi_shard_cash,
            venue_equity=venue_equity,
            positions=positions,
            event_exposures=event_exposures,
            now_ms=now_ms,
            active_range_quote_sides=active_range_quote_sides,
        )
    )

    # 2. Per-contract: Tier-1 Final-Minute 60s Asian-TWAP Collapse + Tier-2 5Hz Latency Snipes + Liquid ATM Maker MM
    for c in contracts:
        b = c.book
        if b is None or not b.executable or c.venue is VenueKind.PM_INTL_SIGNAL or c.contract_kind == "range":
            continue
        secs_left = (c.expiry_ms - now_ms) / 1000.0
        if secs_left < 4.0 or secs_left > 5400.0:
            continue
        raw_spot = live_spots.get(c.asset)
        vol = live_vols.get(c.asset)
        if not raw_spot or not vol:
            continue
        # Apply BTC->Alt 5Hz lead-lag projection outside the final 60s TWAP lock window!
        spot = (
            compute_cross_asset_lead_lag_spot(c.asset, raw_spot, impulse_buffers, now_mono=now_mono)
            if (secs_left > 60.0 and c.horizon_tag in ("5m", "15m"))
            else raw_spot
        )
        # Require live 5Hz spot tick within last 6 seconds for 5m/15m trading!
        spot_age = now_mono - fresh_spot_mono.get(c.asset, 0.0)
        if c.horizon_tag in ("5m", "15m") and spot_age > 6.0:
            continue

        # Venue available cash (shard-aware for Kalshi!)
        if c.venue is VenueKind.KALSHI:
            avail_cash = float(kalshi_shard_cash.get(c.exchange_index, free_cash.get(VenueKind.KALSHI, Fraction(0))))
        else:
            avail_cash = float(free_cash.get(c.venue, Fraction(0)))
        v_tot = float(venue_equity.get(c.venue, Fraction(0)))
        if avail_cash < 2.0 or v_tot < 5.0:
            continue

        # Hard anti-stacking position & event exposure checks (Tier-1 60s lock allows up to 22% per event!)
        has_pos = abs(float(positions.get((c.venue, c.instrument_id), Fraction(0)))) >= 1.0
        ev_used = float(event_exposures.get((c.venue, c.event_id), Fraction(0)))

        # Extract exact distinct integer-second CFB ticks inside `[expiry - 60s, now]` for Asian-TWAP collapse!
        obs_60s: list[float] | None = None
        newest_obs_ms: int | None = None
        if secs_left <= 60.0:
            win_start_ms = c.expiry_ms - 60_000
            buf = twap_1s_buffers.get(c.asset)
            if buf:
                by_sec: dict[int, float] = {}
                for ts_ms, px in buf:
                    if win_start_ms <= ts_ms <= now_ms and ts_ms < c.expiry_ms:
                        by_sec[ts_ms // 1000] = px
                        if newest_obs_ms is None or ts_ms > newest_obs_ms:
                            newest_obs_ms = ts_ms
                if by_sec:
                    obs_60s = [by_sec[s] for s in sorted(by_sec)]

        p_fair, info = asian_twap_binary_fair_prob(
            strike=c.strike,
            spot=spot,
            sigma_ann=vol,
            secs_left=secs_left,
            observed_final_60s=obs_60s,
            vol_haircut=0.88,
        )
        hrs = max(0.01, secs_left / 3600.0)

        # ---- PILLAR 2A (Wave 21/28/30 Fail-Closed Final-60s TWAP Turbo) ----
        # Excludes PMUS `-updown-1h-` (single-timestamp / non-60s-TWAP terms).
        # Wave 30 Fail-Closed Guards (eliminating the -$22.56 missing-9s ETH 5m sweep bug):
        #   1. Hard-block if `missing_s > 2` (dropped CFB 1s ticks corrupt Asian TWAP mean!)
        #   2. Hard-block if CFB 5Hz spot is stale (`spot_age > 2.0s` or `newest_obs_ms` older than `2.5s`)
        #   3. Orderbook-sanity gate: reject levels priced `< $0.72` or with `> 22c` model-vs-book disagreement
        #      unless zero-gap ultra-locked (`missing_s == 0` AND `|z| >= 3.5` AND `locked_s >= 30`)
        #   4. Risk-tiered sizing: cap stake at `10%` of venue equity when `|z| < 2.2` or `missing_s > 0`
        #      (reserving `19%` strictly for zero-gap `|z| >= 2.5` locks).
        twap_missing_s = int(info.get("missing_s") or 0)
        twap_abs_z = abs(float(info.get("z") or 0.0))
        twap_obs_stale_ms = (now_ms - newest_obs_ms) if newest_obs_ms is not None else 999_999
        twap_feed_ok = (
            spot_age <= 2.0
            and twap_missing_s <= 2
            and twap_obs_stale_ms <= 2_500
        )
        if (
            info.get("mode") == "twap_final_60s"
            and int(info.get("locked_s") or 0) >= 15
            and twap_feed_ok
            and not has_pos
            and "-updown-1h-" not in c.instrument_id
        ):
            is_1h_lock = (c.horizon_tag == "1h")
            locked_n = int(info.get("locked_s") or 0)
            zero_gap_extreme = (twap_missing_s == 0 and twap_abs_z >= 3.5 and locked_n >= 30)
            max_twap_v_frac = 0.19 if (twap_missing_s == 0 and twap_abs_z >= 2.5) else (0.14 if (twap_missing_s == 0 and twap_abs_z >= 2.2) else 0.10)
            # Collapse YES
            if b.fee_adjusted_ladder.asks and b.best_ask is not None:
                is_ultra_lock_y = p_fair >= 0.98 and locked_n >= 26 and twap_missing_s == 0
                is_math_lock_y = p_fair >= 0.94 and locked_n >= 18
                ev_cap_y = v_tot * (0.75 if is_ultra_lock_y else (0.45 if is_math_lock_y else (0.36 if is_1h_lock else 0.30)))
                min_twap_edge = 0.020 if is_ultra_lock_y else (0.025 if is_math_lock_y else (0.030 if (is_1h_lock and p_fair >= 0.94 and locked_n >= 22) else 0.040))
                max_ask_y = 0.96 if is_ultra_lock_y else (0.95 if is_math_lock_y else 0.94)
                max_lvls_y = 3 if is_math_lock_y else 1
                walk_qty_y = 0.0
                worst_raw_ask = b.best_ask
                edge_sum_y = 0.0
                lvls_used_y = 0
                for flvl, rlvl in zip(b.fee_adjusted_ladder.asks[:max_lvls_y], b.raw_ladder.asks[:max_lvls_y]):
                    raw_ask_f = float(rlvl.price)
                    e_l = p_fair - float(flvl.price)
                    book_sane_y = zero_gap_extreme or (raw_ask_f >= 0.72 and (p_fair - raw_ask_f) <= 0.22)
                    if book_sane_y and e_l >= min_twap_edge and raw_ask_f <= max_ask_y and float(rlvl.quantity) > 0:
                        q_l = float(rlvl.quantity)
                        walk_qty_y += q_l
                        edge_sum_y += q_l * e_l
                        worst_raw_ask = rlvl.price
                        lvls_used_y += 1
                    else:
                        break
                edge = (edge_sum_y / walk_qty_y) if walk_qty_y > 0 else 0.0
                if ev_used < ev_cap_y and p_fair >= 0.91 and lvls_used_y >= 1 and walk_qty_y >= 2.0:
                    if v_tot < 15.0 and is_math_lock_y:
                        stake = min(avail_cash * 0.85, v_tot * 0.80)
                    else:
                        stake = min(avail_cash * (0.30 if is_math_lock_y else 0.25), ev_cap_y - ev_used, v_tot * max_twap_v_frac)
                    qty_n = int(min(walk_qty_y, stake / float(worst_raw_ask)))
                    if qty_n >= 2 and qty_n * float(worst_raw_ask) >= 1.05:
                        cap = qty_n * float(worst_raw_ask)
                        vel = (qty_n * edge) / (max(0.1, cap) * hrs) + (1800.0 if is_math_lock_y else 1500.0)
                        lvl_tag = f" [L{lvls_used_y}]" if lvls_used_y > 1 else ""
                        out.append(
                            FastSignal(
                                pillar="tier1_twap_60s",
                                tier=1,
                                venue=c.venue,
                                instrument_id=c.instrument_id,
                                event_id=c.event_id,
                                description=f"60s TWAP {'MATH-LOCK' if is_math_lock_y else 'LOCK'}{lvl_tag} ({info['locked_s']}s locked, miss={twap_missing_s}s, z={info['z']}): BUY YES@{float(worst_raw_ask):.2f} vs fair {p_fair:.3f} (+{edge*100:.1f}c)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=vel,
                                orders=(
                                    LiveOrderRequest(
                                        venue=c.venue,
                                        instrument_id=c.instrument_id,
                                        side="buy_yes",
                                        quantity=Fraction(qty_n),
                                        limit_price=min(Fraction(97, 100), worst_raw_ask + Fraction(1, 100)),
                                        time_in_force="ioc",
                                        strategy_tag="tier1_twap_60s",
                                        exchange_index=c.exchange_index,
                                    ),
                                ),
                                metadata={"event_id": c.event_id, "is_math_lock": is_math_lock_y, "levels_walked": lvls_used_y, "spot_age_s": round(spot_age, 3), **info},
                            )
                        )
            # Collapse NO
            if b.fee_adjusted_ladder.bids and b.best_bid is not None:
                p_no = 1.0 - p_fair
                is_ultra_lock_n = p_no >= 0.98 and locked_n >= 26 and twap_missing_s == 0
                is_math_lock_n = p_no >= 0.94 and locked_n >= 18
                ev_cap_n = v_tot * (0.75 if is_ultra_lock_n else (0.45 if is_math_lock_n else (0.36 if is_1h_lock else 0.30)))
                min_twap_edge = 0.020 if is_ultra_lock_n else (0.025 if is_math_lock_n else (0.030 if (is_1h_lock and p_no >= 0.94 and locked_n >= 22) else 0.040))
                max_no_c = 0.96 if is_ultra_lock_n else (0.95 if is_math_lock_n else 0.94)
                max_lvls_n = 3 if is_math_lock_n else 1
                walk_qty_n = 0.0
                worst_raw_bid = b.best_bid
                edge_sum_n = 0.0
                lvls_used_n = 0
                for flvl, rlvl in zip(b.fee_adjusted_ladder.bids[:max_lvls_n], b.raw_ladder.bids[:max_lvls_n]):
                    no_fc = 1.0 - float(flvl.price)
                    no_rc = 1.0 - float(rlvl.price)
                    e_l = p_no - no_fc
                    book_sane_n = zero_gap_extreme or (no_rc >= 0.72 and (p_no - no_rc) <= 0.22)
                    if book_sane_n and e_l >= min_twap_edge and no_rc <= max_no_c and float(rlvl.quantity) > 0:
                        q_l = float(rlvl.quantity)
                        walk_qty_n += q_l
                        edge_sum_n += q_l * e_l
                        worst_raw_bid = rlvl.price
                        lvls_used_n += 1
                    else:
                        break
                edge = (edge_sum_n / walk_qty_n) if walk_qty_n > 0 else 0.0
                raw_no_cost = 1.0 - float(worst_raw_bid)
                if ev_used < ev_cap_n and p_no >= 0.91 and lvls_used_n >= 1 and walk_qty_n >= 2.0:
                    if v_tot < 15.0 and is_math_lock_n:
                        stake = min(avail_cash * 0.85, v_tot * 0.80)
                    else:
                        stake = min(avail_cash * (0.30 if is_math_lock_n else 0.25), ev_cap_n - ev_used, v_tot * max_twap_v_frac)
                    qty_n = int(min(walk_qty_n, stake / max(0.02, raw_no_cost)))
                    if qty_n >= 2 and qty_n * raw_no_cost >= 1.05:
                        cap = qty_n * raw_no_cost
                        vel = (qty_n * edge) / (max(0.1, cap) * hrs) + (1800.0 if is_math_lock_n else 1500.0)
                        lvl_tag = f" [L{lvls_used_n}]" if lvls_used_n > 1 else ""
                        out.append(
                            FastSignal(
                                pillar="tier1_twap_60s",
                                tier=1,
                                venue=c.venue,
                                instrument_id=c.instrument_id,
                                event_id=c.event_id,
                                description=f"60s TWAP {'MATH-LOCK' if is_math_lock_n else 'LOCK'}{lvl_tag} ({info['locked_s']}s locked, miss={twap_missing_s}s, z={info['z']}): BUY NO@{raw_no_cost:.2f} vs fair {p_no:.3f} (+{edge*100:.1f}c)",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap, 2),
                                velocity_score=vel,
                                orders=(
                                    LiveOrderRequest(
                                        venue=c.venue,
                                        instrument_id=c.instrument_id,
                                        side="sell_yes",
                                        quantity=Fraction(qty_n),
                                        limit_price=max(Fraction(3, 100), worst_raw_bid - Fraction(1, 100)),
                                        time_in_force="ioc",
                                        strategy_tag="tier1_twap_60s",
                                        exchange_index=c.exchange_index,
                                    ),
                                ),
                                metadata={"event_id": c.event_id, "is_math_lock": is_math_lock_n, "levels_walked": lvls_used_n, "spot_age_s": round(spot_age, 3), **info},
                            )
                        )

        if has_pos or ev_used >= v_tot * 0.18:
            continue

        # ---- PILLAR 2C (Wave 10/16/26/30): Equity-Only Pre-Catalyst Spring-Coil Wings ----
        # Wave 30 Codex/Live Purge: RETIRED on crypto (-$28.94 realized across today's session);
        # retained strictly for equity index macro catalysts (SPX/NDX).
        now_dt_eval = datetime.fromtimestamp(now_ms / 1000.0, tz=timezone.utc)
        utc_hr_eval = now_dt_eval.hour + now_dt_eval.minute / 60.0
        asset_opra = (
            (opra_stress_equity if opra_stress_equity is not None else opra_stress)
            if c.asset in ("SPX", "NDX")
            else (opra_stress_crypto if opra_stress_crypto is not None else opra_stress)
        )
        crypto_vol_ok = c.asset in ("SPX", "NDX")
        if (
            secs_left >= 600.0
            and c.horizon_tag == "1h"
            and crypto_vol_ok
            and is_catalyst_spring_coil_window(utc_hr_eval, asset_opra, asset=c.asset)
            and b.best_ask is not None
            and b.best_bid is not None
        ):
            tail_vol = vol * min(1.50, max(1.25, asset_opra))
            p_tail, _ = asian_twap_binary_fair_prob(
                strike=c.strike,
                spot=spot,
                sigma_ann=tail_vol,
                secs_left=secs_left,
                observed_final_60s=None,
                vol_haircut=1.0,
            )
            # Cheap upside convex wing (YES 5-12c = 8x-20x payoff!)
            if 0.05 <= float(b.best_ask) <= 0.12 and float(b.best_ask - b.best_bid) >= 0.01:
                lim_w = max(Fraction(5, 100), b.best_ask - Fraction(1, 100))
                if lim_w >= b.best_bid and (p_tail - float(lim_w)) >= 0.035:
                    w_stake = min(2.50, avail_cash * 0.025)
                    q_w = int(w_stake / float(lim_w))
                    if q_w >= 2 and q_w * float(lim_w) >= 1.05:
                        cap_w = q_w * float(lim_w)
                        out.append(
                            FastSignal(
                                pillar="tier2_spring_coil_wing",
                                tier=2,
                                venue=c.venue,
                                instrument_id=c.instrument_id,
                                event_id=c.event_id,
                                description=f"SPRING-COIL {1.0/float(lim_w):.0f}x WING 0%-Maker BUY YES@{float(lim_w):.2f} (tail fair {p_tail:.2f}, OPRA={opra_stress:.2f})",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap_w, 2),
                                velocity_score=(q_w * (p_tail - float(lim_w))) / max(0.1, cap_w) + 25.0,
                                orders=(
                                    LiveOrderRequest(
                                        venue=c.venue, instrument_id=c.instrument_id, side="buy_yes",
                                        quantity=Fraction(q_w), limit_price=lim_w, time_in_force="gtc",
                                        post_only=(c.venue is VenueKind.KALSHI),
                                        strategy_tag="tier2_spring_coil_wing", exchange_index=c.exchange_index,
                                    ),
                                ),
                                metadata={"event_id": c.event_id, "p_tail": round(p_tail, 4), "opra_stress": round(opra_stress, 3)},
                            )
                        )
            # Cheap downside convex wing (NO 5-12c = YES 88-95c -> 8x-20x crash payoff!)
            raw_no_ask = 1.0 - float(b.best_bid)
            if 0.05 <= raw_no_ask <= 0.12 and float(b.best_ask - b.best_bid) >= 0.01:
                lim_yes_w = min(Fraction(95, 100), b.best_bid + Fraction(1, 100))
                no_cost_w = 1.0 - float(lim_yes_w)
                if lim_yes_w <= b.best_ask and ((1.0 - p_tail) - no_cost_w) >= 0.035:
                    w_stake = min(2.50, avail_cash * 0.025)
                    q_w = int(w_stake / max(0.05, no_cost_w))
                    if q_w >= 2 and q_w * no_cost_w >= 1.05:
                        cap_w = q_w * no_cost_w
                        out.append(
                            FastSignal(
                                pillar="tier2_spring_coil_wing",
                                tier=2,
                                venue=c.venue,
                                instrument_id=c.instrument_id,
                                event_id=c.event_id,
                                description=f"SPRING-COIL {1.0/no_cost_w:.0f}x CRASH WING 0%-Maker BUY NO@{no_cost_w:.2f} (tail NO {1-p_tail:.2f}, OPRA={opra_stress:.2f})",
                                hours_to_expiry=hrs,
                                capital_usd=round(cap_w, 2),
                                velocity_score=(q_w * ((1.0 - p_tail) - no_cost_w)) / max(0.1, cap_w) + 25.0,
                                orders=(
                                    LiveOrderRequest(
                                        venue=c.venue, instrument_id=c.instrument_id, side="sell_yes",
                                        quantity=Fraction(q_w), limit_price=lim_yes_w, time_in_force="gtc",
                                        post_only=(c.venue is VenueKind.KALSHI),
                                        strategy_tag="tier2_spring_coil_wing", exchange_index=c.exchange_index,
                                    ),
                                ),
                                metadata={"event_id": c.event_id, "p_tail_no": round(1.0 - p_tail, 4), "opra_stress": round(opra_stress, 3)},
                            )
                        )

        # ---- PILLAR 2B: REGIME-GATED MODEL-FREE 5Hz DELTA-IMPULSE LATENCY SNIPER! ----
        # Wave 10/29 Kill-Switch: BLOCKS normal-vol/chop AND retires Kalshi 5Hz sniping (-$30.06 FIFO!) when allow_kalshi_snipe=False!
        if c.venue is VenueKind.KALSHI and not allow_kalshi_snipe:
            continue
        asset_eff = compute_kaufman_efficiency(twap_1s_buffers.get(c.asset))
        if not is_directional_regime_allowed(vol=vol, kaufman_eff=asset_eff, asset=c.asset):
            continue
        if secs_left >= 70.0 and c.anchor_mid is not None and c.anchor_spot is not None and c.anchor_spot > 0:
            anchor_age = now_mono - c.anchor_mono
            if 0.05 <= anchor_age <= 25.0:
                delta_bs = digital_delta_per_dollar(
                    strike=c.strike,
                    spot=c.anchor_spot,
                    sigma_ann=max(0.50, vol),
                    secs_left=secs_left,
                )
                d_prob = delta_bs * (spot - c.anchor_spot)
                p_imp_raw = max(0.02, min(0.98, c.anchor_mid + d_prob))
                # Wave 25 Dual-Verification Guard: cap stale-anchor impulse against live 5Hz model fair (+4c tolerance)
                # Keeps 100% of real 5Hz breakouts (+$42.95 BTC 5m home run!) while blocking stale-anchor phantom bounces!
                p_imp_yes = min(p_imp_raw, min(0.98, p_fair + 0.04))
                p_imp_no = min(1.0 - p_imp_raw, min(0.98, (1.0 - p_fair) + 0.04))
                # Ruthlessly purged small 3.5c noise wiggles: require genuine >=5.5c sudden 5Hz impulse!
                min_edge_ioc = 0.065 if secs_left <= 180.0 else 0.075
                if c.venue is VenueKind.KALSHI:
                    min_edge_ioc += 0.015  # Only pay Kalshi taker fees on massive >=8-9c impulses; else 0%-fee maker!
                maker_min_edge = 0.050

                # BUY YES latency snipe (only when 5Hz spot ACTUALLY jumped UP: d_prob >= +5.5c! Wave 17: max cost <= 0.68!)
                if d_prob >= 0.055 and b.fee_adjusted_ladder.asks and b.best_ask is not None:
                    fee_ask = float(b.fee_adjusted_ladder.asks[0].price)
                    raw_ask = b.best_ask
                    p_imp = p_imp_yes
                    edge_yes = p_imp - fee_ask
                    use_taker = edge_yes >= (min_edge_ioc + (0.01 if c.venue is VenueKind.PMUS else 0.0)) and 0.08 <= float(raw_ask) <= 0.68
                    use_passive_maker = (
                        (not use_taker)
                        and 0.10 <= float(raw_ask) <= 0.68
                        and (p_imp - (float(raw_ask) - 0.01)) >= maker_min_edge
                    )
                    if use_taker or use_passive_maker:
                        if use_taker:
                            lim_px = min(Fraction(88, 100), raw_ask + (Fraction(1, 100) if c.venue is VenueKind.PMUS else Fraction(0)))
                            eval_cost = fee_ask + (0.01 if c.venue is VenueKind.PMUS else 0.0)
                            tif, po = "ioc", False
                        else:
                            lim_px = max(Fraction(8, 100), raw_ask - Fraction(1, 100))
                            eval_cost = float(lim_px)
                            tif, po = "gtc", (c.venue is VenueKind.KALSHI)
                        eff_edge = p_imp - eval_cost
                        if eff_edge >= 0.050:
                            stake = min(
                                avail_cash * 0.16,
                                max(0.0, v_tot * 0.22 - ev_used),
                                kelly_binary_stake_usd(
                                    model_prob=p_imp,
                                    entry_price=eval_cost,
                                    venue_equity_usd=avail_cash,
                                    kelly_fraction=kelly_fraction,
                                    max_single_trade_fraction=0.16,
                                    opra_tail_stress_mult=opra_stress,
                                ),
                            )
                            if stake >= 1.50:
                                avail_q = float(b.raw_ladder.asks[0].quantity) if use_taker else 50.0
                                qty_n = int(min(avail_q, stake / float(lim_px)))
                                if qty_n >= 2 and qty_n * float(lim_px) >= 1.05:
                                    cap = qty_n * float(lim_px)
                                    vel = (qty_n * eff_edge) / (max(0.1, cap) * hrs)
                                    out.append(
                                        FastSignal(
                                            pillar="tier2_5hz_snipe",
                                            tier=2,
                                            venue=c.venue,
                                            instrument_id=c.instrument_id,
                                            event_id=c.event_id,
                                            description=f"5Hz IMPULSE {'0%-Maker ' if po else 'IOC '}BUY YES@{float(lim_px):.2f} (dP={d_prob*100:+.1f}c -> imp {p_imp:.2f}, +{eff_edge*100:.1f}c, {c.horizon_tag})",
                                            hours_to_expiry=hrs,
                                            capital_usd=round(cap, 2),
                                            velocity_score=vel,
                                            orders=(
                                                LiveOrderRequest(
                                                    venue=c.venue,
                                                    instrument_id=c.instrument_id,
                                                    side="buy_yes",
                                                    quantity=Fraction(qty_n),
                                                    limit_price=lim_px,
                                                    time_in_force=tif,
                                                    post_only=po,
                                                    strategy_tag="tier2_5hz_snipe",
                                                    exchange_index=c.exchange_index,
                                                ),
                                            ),
                                            metadata={"event_id": c.event_id, "imp_fair": round(p_imp, 4), "d_prob": round(d_prob, 4), "spot": spot},
                                        )
                                    )

                # BUY NO (= SELL YES) latency snipe (only when 5Hz spot ACTUALLY dropped DOWN: d_prob <= -5.5c! Wave 17: max NO cost <= 0.68!)
                if d_prob <= -0.055 and b.fee_adjusted_ladder.bids and b.best_bid is not None:
                    fee_bid = float(b.fee_adjusted_ladder.bids[0].price)
                    raw_bid = b.best_bid
                    p_no = p_imp_no
                    no_fee_cost = 1.0 - fee_bid
                    raw_no_cost = 1.0 - float(raw_bid)
                    edge_no = p_no - no_fee_cost
                    use_taker = edge_no >= (min_edge_ioc + (0.01 if c.venue is VenueKind.PMUS else 0.0)) and 0.08 <= raw_no_cost <= 0.68
                    use_passive_maker = (
                        (not use_taker)
                        and 0.10 <= raw_no_cost <= 0.68
                        and (p_no - (raw_no_cost - 0.01)) >= maker_min_edge
                    )
                    if use_taker or use_passive_maker:
                        if use_taker:
                            lim_yes = max(Fraction(12, 100), raw_bid - (Fraction(1, 100) if c.venue is VenueKind.PMUS else Fraction(0)))
                            eval_no = no_fee_cost + (0.01 if c.venue is VenueKind.PMUS else 0.0)
                            tif, po = "ioc", False
                        else:
                            lim_yes = min(Fraction(92, 100), raw_bid + Fraction(1, 100))
                            eval_no = 1.0 - float(lim_yes)
                            tif, po = "gtc", (c.venue is VenueKind.KALSHI)
                        eff_edge = p_no - eval_no
                        no_px_lim = 1.0 - float(lim_yes)
                        if eff_edge >= 0.050:
                            stake = min(
                                avail_cash * 0.16,
                                max(0.0, v_tot * 0.22 - ev_used),
                                kelly_binary_stake_usd(
                                    model_prob=p_no,
                                    entry_price=eval_no,
                                    venue_equity_usd=avail_cash,
                                    kelly_fraction=kelly_fraction,
                                    max_single_trade_fraction=0.16,
                                    opra_tail_stress_mult=opra_stress,
                                ),
                            )
                            if stake >= 1.50:
                                avail_q = float(b.raw_ladder.bids[0].quantity) if use_taker else 50.0
                                qty_n = int(min(avail_q, stake / max(0.02, no_px_lim)))
                                if qty_n >= 2 and qty_n * no_px_lim >= 1.05:
                                    cap = qty_n * no_px_lim
                                    vel = (qty_n * eff_edge) / (max(0.1, cap) * hrs)
                                    out.append(
                                        FastSignal(
                                            pillar="tier2_5hz_snipe",
                                            tier=2,
                                            venue=c.venue,
                                            instrument_id=c.instrument_id,
                                            event_id=c.event_id,
                                            description=f"5Hz IMPULSE {'0%-Maker ' if po else 'IOC '}BUY NO@{no_px_lim:.2f} (dP={d_prob*100:+.1f}c -> imp {p_no:.2f}, +{eff_edge*100:.1f}c, {c.horizon_tag})",
                                            hours_to_expiry=hrs,
                                            capital_usd=round(cap, 2),
                                            velocity_score=vel,
                                            orders=(
                                                LiveOrderRequest(
                                                    venue=c.venue,
                                                    instrument_id=c.instrument_id,
                                                    side="sell_yes",
                                                    quantity=Fraction(qty_n),
                                                    limit_price=lim_yes,
                                                    time_in_force=tif,
                                                    post_only=po,
                                                    strategy_tag="tier2_5hz_snipe",
                                                    exchange_index=c.exchange_index,
                                                ),
                                            ),
                                            metadata={"event_id": c.event_id, "imp_no": round(p_no, 4), "d_prob": round(d_prob, 4), "spot": spot},
                                        )
                                    )

    # PURGED (Wave 8 Regression Audit):
    # - Generic tight-spread `tier2_maker_mm` on ATM binary books (adverse-selection magnet in chop!)
    # - Empty-book `tier2_pmus_monopoly_mm` (generated 400 code-9 errors while PMUS matching engine is paused!)
    # Replaced cleanly by exact model-free `tier1_replication_range_mm` + `tier1_kalshi_triangle` + `tier1_kalshi_monotonicity`!
    out.sort(key=lambda s: (-s.velocity_score, s.tier))
    return out


def evaluate_dynamic_exits(
    *,
    contracts: list[TrackedContract],
    position_details: dict[tuple[VenueKind, str], PositionDetail],
    live_spots: dict[str, float],
    live_vols: dict[str, float],
    twap_1s_buffers: dict[str, deque[tuple[int, float]]],
    venue_equity: dict[VenueKind, Fraction],
    now_ms: int,
    kelly_fraction: float = 0.55,
    opra_stress: float = 1.0,
    locked_above_qty: dict[str, int] | None = None,
) -> list[FastSignal]:
    """3-Pillar Alpha-Maximizing Dynamic Exit & Kelly Gamma-Harvesting Engine.

    Pillar E1 (`exit_edge_flip`): Close 100% immediately when live fee-adjusted exit proceeds
        exceed live 5Hz Asian-TWAP fair by >= +2.5c (strictly +EV profit capture on retail overshoots!).
    Pillar E2 (`exit_early_recycle`): Close 100% when exit proceeds >= $0.94 with >= 90s remaining
        (recycles dead winning capital immediately into high-velocity 5m/15m compounding!).
    Pillar E3 (`exit_kelly_harvest`): When a winning position spikes >= 1.80x entry (or >= 1.45x
        inside the final 15 min) AND grows over-Kelly (>= 1.5x optimal Kelly target) near fair,
        trim the excess back down to optimal Kelly — banking cash profit while letting house-money ride!
    Wave 11 Shield: NEVER touches contracts belonging to locked risk-free Range/Above triangles (`locked_above_qty`)!
    """
    if not position_details:
        return []
    contract_map = {(c.venue, c.instrument_id): c for c in contracts}
    locked_map = locked_above_qty or {}
    exits: list[FastSignal] = []

    for key, pos in position_details.items():
        locked_n = int(locked_map.get(key[1], 0)) if key[0] in (VenueKind.KALSHI, VenueKind.PMUS) else 0
        abs_qty = max(0, int(abs(float(pos.net_qty))) - locked_n)
        if abs_qty < 1:
            continue
        c = contract_map.get(key)
        if c is None or c.book is None or c.contract_kind == "range":
            continue
        b = c.book
        secs_left = (c.expiry_ms - now_ms) / 1000.0
        if secs_left < 5.0:
            continue
        spot = live_spots.get(c.asset)
        vol = live_vols.get(c.asset)
        if not spot or not vol:
            continue

        obs_60s: list[float] | None = None
        if secs_left <= 60.0:
            buf = twap_1s_buffers.get(c.asset)
            if buf:
                win_start = c.expiry_ms - 60_000
                obs_60s = [px for ts_ms, px in buf if win_start <= ts_ms <= now_ms]

        p_yes_fair, _ = asian_twap_binary_fair_prob(
            strike=c.strike,
            spot=spot,
            sigma_ann=vol,
            secs_left=secs_left,
            observed_final_60s=obs_60s,
            vol_haircut=0.88,
        )
        is_long_yes = pos.net_qty > 0
        avg_entry = float(pos.avg_entry_price)
        v_tot = max(10.0, float(venue_equity.get(c.venue, Fraction(100))))
        hrs = max(0.01, secs_left / 3600.0)

        if is_long_yes:
            if not b.fee_adjusted_ladder.bids or b.best_bid is None:
                continue
            p_held = p_yes_fair
            exit_proceeds = float(b.fee_adjusted_ladder.bids[0].price)
            raw_proceeds = float(b.best_bid)
            avail_exit_qty = int(float(b.raw_ladder.bids[0].quantity))
            close_side = "sell_yes"
            close_limit = b.best_bid
        else:
            if not b.fee_adjusted_ladder.asks or b.best_ask is None:
                continue
            p_held = 1.0 - p_yes_fair
            exit_proceeds = 1.0 - float(b.fee_adjusted_ladder.asks[0].price)
            raw_proceeds = 1.0 - float(b.best_ask)
            avail_exit_qty = int(float(b.raw_ladder.asks[0].quantity))
            close_side = "buy_yes"
            close_limit = b.best_ask

        if avail_exit_qty < 1 or exit_proceeds <= 0.02:
            continue

        mult = exit_proceeds / max(0.01, avg_entry)
        m2m_usd = abs_qty * exit_proceeds
        close_qty = 0
        pillar = ""
        reason = ""

        # E1: PROFIT-ONLY +EV Edge-Flip Exit (STRICTLY requires >= +20% profit `mult >= 1.20` — NEVER panic-dumps at a loss!)
        if mult >= 1.20 and exit_proceeds >= p_held + 0.025 and exit_proceeds >= 0.12:
            close_qty = min(abs_qty, avail_exit_qty)
            pillar = "exit_edge_flip"
            reason = f"PROFIT EDGE-FLIP +EV EXIT @ ${raw_proceeds:.2f} (net ${exit_proceeds:.2f} vs fair {p_held:.2f}, {mult:.2f}x cost)"

        # E2: Early Settlement Cash-Recycling (>= 95c with >= 3 min remaining & <= 3.5c discount to fair!)
        elif exit_proceeds >= 0.95 and secs_left >= 180.0 and exit_proceeds >= p_held - 0.035:
            close_qty = min(abs_qty, avail_exit_qty)
            pillar = "exit_early_recycle"
            reason = f"CASH RECYCLE @ ${raw_proceeds:.2f} ({secs_left/60:.1f}m left -> free ${close_qty*exit_proceeds:.2f} to re-compound!)"

        # E3: Optimal Kelly Variance-Harvesting / House-Money Gamma Lock
        # Wave 29 Codex FIFO Fix: Kelly harvest gave away -$116.40 vs holding (-$37.39 PMUS, -$79.01 Kalshi) on ordinary
        # 1.45-2.5x winners! Restrict strictly to extreme >= 3.0x lottery multi-baggers (e.g. 7.6x BTC 5m), letting
        # 0%-fee tier0_pmus_kalshi_exit_mm (+$121.35 vs hold!) manage ordinary winners!
        else:
            min_mult = 3.00
            if mult >= min_mult and exit_proceeds >= p_held - 0.035 and m2m_usd >= 3.00:
                if p_held > exit_proceeds + 0.005:
                    target_kelly = kelly_binary_stake_usd(
                        model_prob=p_held,
                        entry_price=exit_proceeds,
                        venue_equity_usd=v_tot,
                        kelly_fraction=kelly_fraction,
                        max_single_trade_fraction=0.14,
                        opra_tail_stress_mult=opra_stress,
                    )
                else:
                    target_kelly = 0.0
                if m2m_usd >= max(3.50, target_kelly * 1.45):
                    excess_usd = max(0.0, m2m_usd - target_kelly)
                    trim_n = max(1, int(round(excess_usd / max(0.02, exit_proceeds))))
                    close_qty = min(abs_qty, avail_exit_qty, trim_n)
                    pillar = "exit_kelly_harvest"
                    reason = (
                        f"KELLY GAMMA LOCK: Trim {close_qty}/{abs_qty} @ ${raw_proceeds:.2f} "
                        f"({mult:.2f}x entry ${avg_entry:.2f}, fair {p_held:.2f} -> bank ~${close_qty*exit_proceeds:.2f} cash!)"
                    )

        if close_qty >= 1 and pillar:
            exits.append(
                FastSignal(
                    pillar=pillar,
                    tier=0,  # Tier-0: Profit capture & risk-reduction ALWAYS executes ahead of new entries!
                    venue=c.venue,
                    instrument_id=c.instrument_id,
                    event_id=c.event_id,
                    description=reason,
                    hours_to_expiry=hrs,
                    capital_usd=round(close_qty * raw_proceeds, 2),
                    velocity_score=3000.0 + (exit_proceeds - p_held) * 100.0 + mult * 10.0,
                    orders=(
                        LiveOrderRequest(
                            venue=c.venue,
                            instrument_id=c.instrument_id,
                            side=close_side,
                            quantity=Fraction(close_qty),
                            limit_price=close_limit,
                            time_in_force="ioc",
                            post_only=False,
                            strategy_tag=pillar,
                            exchange_index=c.exchange_index,
                            reduce_only=True,
                        ),
                    ),
                    metadata={"event_id": c.event_id, "close_qty": close_qty, "mult": round(mult, 2), "fair_held": round(p_held, 4)},
                )
            )

    exits.sort(key=lambda s: -s.velocity_score)
    return exits


class FastDualWSSniper:
    """Persistent Dual-WebSocket Sub-Second Event-Driven Multi-Venue Trading Engine."""

    def __init__(
        self,
        *,
        profile: RiskProfile = RiskProfile.MOONSHOT_10X,
        live: bool = False,
        confirm_live_capital: bool = False,
        hours: float = 8.0,
        session_baseline_usd: float | None = None,
        out_dir: Path | None = None,
        history_path: Path | None = None,
        lock_path: Path | None = None,
    ) -> None:
        self.profile = profile
        self.params = PROFILE_CONFIGS[profile]
        self.mode = ExecutionMode.LIVE_ARMED if (live and confirm_live_capital) else ExecutionMode.PAPER_ONLY
        self.arm = LIVE_ARM_TOKEN if self.mode is ExecutionMode.LIVE_ARMED else ""
        self.hours = hours
        self.session_baseline_usd = session_baseline_usd

        root = Path(__file__).resolve().parents[2]
        self.dash_dir = out_dir or (root / "reports")
        self.hist_file = history_path or (root / "data" / "equity_history.jsonl")
        self.events_file = self.hist_file.parent / "order_events.jsonl"
        self.lock_file = lock_path or (self.hist_file.parent / "fast_sniper.lock")
        self._instance_lock_fd: int | None = None

        self.creds = load_credentials(execution_mode=self.mode)
        # Read last known live balances from disk so a transient venue 503 at boot NEVER fakes a -$45 drop!
        prev_state_bals: dict[VenueKind, Fraction] = {
            VenueKind.PMUS: Fraction(100),
            VenueKind.KALSHI: Fraction(100),
            VenueKind.PERP: Fraction(20),
        }
        try:
            prev_path = self.dash_dir / "live_trading_state.json"
            if prev_path.exists():
                prev_raw = json.loads(prev_path.read_text(encoding="utf-8")).get("live_balances_usd") or {}
                for vk in (VenueKind.PMUS, VenueKind.KALSHI, VenueKind.PERP):
                    pv = prev_raw.get(vk.value)
                    if isinstance(pv, (int, float)) and pv > 0:
                        prev_state_bals[vk] = Fraction(str(round(float(pv), 4)))
        except Exception:
            pass
        self.risk = LiveRiskController(
            starting_equity_by_venue=prev_state_bals,
            reserve_floor_fraction=self.params.reserve_floor_fraction,
            max_single_trade_fraction=Fraction(24, 100),
            min_order_notional_usd=Fraction(1),
        )
        self.router = UnifiedExecutionRouter(self.creds, self.risk, execution_mode=self.mode, arm_token=self.arm)
        # Dedicated read-only sync router so background balance/position polling NEVER shares an httpx.Client with hot execution!
        self.sync_router = UnifiedExecutionRouter(self.creds, self.risk, execution_mode=ExecutionMode.PAPER_ONLY)
        self.pmus = PolymarketUSFeed(self.creds.pmus)
        self.kalshi = KalshiFeed(self.creds.kalshi)
        self.opt_feed = CrossAssetMarketDataFeed()
        self.pm_intl = PMIntlLeadLagBridge()

        self.stop_flag = False
        self.t_start = time.perf_counter()
        self.started_at_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        self.starting_total = 0.0
        self.baseline_total = 0.0

        # Live shared in-memory state (updated at 5Hz by WS tasks!)
        self.bals: dict[VenueKind, Fraction] = {}
        self.positions: dict[tuple[VenueKind, str], Fraction] = {}
        self.position_details: dict[tuple[VenueKind, str], PositionDetail] = {}
        self.event_exposures: dict[tuple[VenueKind, str], Fraction] = {}
        self.open_orders: dict[VenueKind, list[dict[str, Any]]] = {VenueKind.PMUS: [], VenueKind.KALSHI: []}
        self.contracts: dict[tuple[VenueKind, str], TrackedContract] = {}
        self.live_spots: dict[str, float] = {"BTC": 52_800.0, "ETH": 1_520.0, "SOL": 64.5, "XRP": 0.88, "DOGE": 0.054}
        self.live_vols: dict[str, float] = {"BTC": 1.50, "ETH": 1.35, "SOL": 1.40, "XRP": 1.55, "DOGE": 1.65}
        self.fresh_spot_mono: dict[str, float] = {}
        self.twap_1s_buffers: dict[str, deque[tuple[int, float]]] = {
            sym: deque(maxlen=360) for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE", "SPX", "NDX")
        }
        self.impulse_buffers: dict[str, deque[tuple[float, float]]] = {
            sym: deque(maxlen=60) for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE", "SPX", "NDX")
        }
        self._last_1s_sec: dict[str, int] = {}
        self._equity_open_rebalanced = False

        # Execution locks & telemetry
        self.eval_event = asyncio.Event()
        self.exec_lock = asyncio.Lock()
        self.in_flight_until: dict[tuple[VenueKind, str], float] = {}
        self.error_cooldown_until: dict[tuple[VenueKind, str], float] = {}
        # Global correlated-crypto impulse cooldown: NEVER stack 5 simultaneous BUY NO bets across BTC/ETH/SOL/XRP/DOGE on one tick!
        self.correlated_impulse_until: dict[str, float] = {}
        # Wave 9 Sub-Second Resting Range Quote Ledger (for adverse-selection shield & anti-stacking!)
        self.resting_range_quotes: dict[str, dict[str, Any]] = {}
        # Wave 12 Sub-Second Resting PMUS Kalshi-Anchored Quote Ledger!
        self.resting_pmus_quotes: dict[str, dict[str, Any]] = {}
        # Wave 9B Exact Per-Range Locked Quantity Ledger (prevents 2x over-locking when A1/A2 starts opposite!)
        self.locked_range_qty: dict[str, int] = {}
        # Wave 11 Live Portfolio Net Unlocked Delta ($ per +1% underlying move)
        self.portfolio_delta_1pct: dict[str, float] = {}
        # Wave 18/25 Per-Asset Delta-Hedge Cooldown + 90s Direction-Reversal Lock (kills whipsaw oscillation!)
        self.delta_hedge_asset_until: dict[str, float] = {}
        self.delta_hedge_last_side: dict[str, tuple[str, float]] = {}
        self.ws_ticks_cfb = 0
        self.ws_cfb_reconnects = 0
        self.ws_cfb_last_downtime_s = 0.0
        self.ws_frames_pmus = 0
        self.ws_frames_kalshi = 0
        self.eval_runs = 0
        self.last_eval_ms = 0.0
        self.shield_cancels_by_reason: dict[str, int] = {}
        self.recently_canceled_pmus: dict[str, float] = {}
        # Wave 20 Real-Time Per-Pillar Markout Attribution & Autonomous Circuit-Breaker!
        self.scorecard = PillarScorecard()
        self.last_top_signals: list[FastSignal] = []
        self.orders_sent = 0
        self.orders_accepted = 0
        self.orders_rejected = 0
        self.rebalance_arbs_sent = 0
        self.order_log: list[dict[str, Any]] = []
        self.dashboard_cycle = 0
        self.opra_stress = 1.0
        self.opra_stress_crypto = 1.0
        self.opra_stress_equity = 1.0
        self.opra_metrics: dict[str, Any] = {"rf_apy_pct": 4.32, "ibit_spot": None, "ibit_es95_pct": None, "ibit_n_puts": 0, "spy_spot": None, "spy_es95_pct": None, "spy_n_puts": 0}
        self.pm_intl_telemetry: dict[str, Any] = {"executable": False, "active_markets_watched": 0, "clarifications_seen": 0, "top_markets": []}
        self._pmus_sub_set: set[str] = set()
        self._kalshi_sub_set: set[str] = set()

    def _discover_contracts_sync(self) -> dict[tuple[VenueKind, str], TrackedContract]:
        """Discover active 5m, 15m, and ATM 1h contracts across BOTH PMUS and Kalshi (runs in background thread!)."""
        now_ms = _now_ms()
        found: dict[tuple[VenueKind, str], TrackedContract] = {}

        # 1. Polymarket US: Deterministic slug lookup for active 5m, 15m, 1h UpDown across BTC, ETH, SOL, XRP!
        now_dt_utc = datetime.now(timezone.utc)
        m5 = (now_dt_utc.minute // 5) * 5
        m15 = (now_dt_utc.minute // 15) * 15
        stamps = {
            "5m": now_dt_utc.strftime(f"%Y-%m-%d-%H{m5:02d}z"),
            "15m": now_dt_utc.strftime(f"%Y-%m-%d-%H{m15:02d}z"),
            "1h": now_dt_utc.strftime("%Y-%m-%d-%H00z"),
        }
        for sym, queries in (
            ("BTC", (("btc-updown-5m", "5m"), ("btc-updown-15m", "15m"), ("btc-updown-1h", "1h"))),
            ("ETH", (("eth-updown-5m", "5m"), ("eth-updown-15m", "15m"), ("eth-updown-1h", "1h"))),
            ("SOL", (("sol-updown-5m", "5m"), ("sol-updown-15m", "15m"), ("sol-updown-1h", "1h"))),
            ("XRP", (("xrp-updown-5m", "5m"), ("xrp-updown-15m", "15m"))),
        ):
            for q, htag in queries:
                try:
                    evs_cand: list[dict[str, Any]] = []
                    # Try exact deterministic window slug first (avoids gateway search returning wrong market type!)
                    exact_slug = f"{q}-{stamps[htag]}"
                    try:
                        ev_exact = self.pmus.fetch_event(exact_slug)
                        if isinstance(ev_exact, dict) and ev_exact.get("markets"):
                            evs_cand.append(ev_exact)
                    except Exception:
                        pass
                    if not evs_cand:
                        evs_cand = [
                            e
                            for e in self.pmus.search_events(q, limit=6)
                            if q in str(e.get("slug") or "")
                        ]
                    for e in evs_cand:
                        end_ms = _parse_iso_ms(e.get("endDate"))
                        if end_ms is None or not (10_000 <= end_ms - now_ms <= 4_500_000):
                            continue
                        m = (e.get("markets") or [{}])[0]
                        slug = str(m.get("slug") or "")
                        if not slug:
                            continue
                        terms = _infer_pmus_price_terms(m, str(e.get("endDate") or ""))
                        if terms is None or terms.lower is None:
                            continue
                        fc = _frac(m.get("feeCoefficient")) or Fraction(95, 1000)
                        existing = self.contracts.get((VenueKind.PMUS, slug))
                        tc = TrackedContract(
                            venue=VenueKind.PMUS,
                            instrument_id=slug,
                            event_id=str(e.get("slug") or slug),
                            asset=sym,
                            horizon_tag=htag,
                            strike=float(terms.lower),
                            expiry_ms=end_ms,
                            fee_coeff=fc,
                            exchange_index=0,
                            price_terms=terms,
                            book=(existing.book if existing else None),
                            last_book_mono=(existing.last_book_mono if existing else 0.0),
                        )
                        if tc.book is None:
                            try:
                                tc.book = self.pmus.fetch_market_book(slug, event_id=tc.event_id, title=slug, fee_coeff=fc, price_terms=terms)
                                tc.last_book_mono = time.monotonic()
                            except Exception:
                                pass
                        found[(VenueKind.PMUS, slug)] = tc
                        break
                except Exception:
                    continue

        # 1B. Polymarket US: ATM hourly BTC, ETH, SOL, XRP `above-hr` contracts (unlocks 4-asset hourly PMUS<->Kalshi cross-arb!)
        for sym, q_above in (
            ("BTC", "btc-above-hr"),
            ("ETH", "eth-above-hr"),
            ("SOL", "sol-above-hr"),
            ("XRP", "xrp-above-hr"),
        ):
            try:
                spot = self.live_spots.get(sym, 0.0)
                if spot <= 0:
                    continue
                for e in self.pmus.search_events(q_above, limit=8):
                    eslug = str(e.get("slug") or "")
                    if "-above-hr-" not in eslug:
                        continue
                    end_iso = str(e.get("endDate") or "")
                    end_ms = _parse_iso_ms(end_iso)
                    if end_ms is None or not (30_000 <= end_ms - now_ms <= 5_400_000):
                        continue
                    cands_p: list[tuple[float, dict[str, Any], AssetPriceTerms]] = []
                    for m in e.get("markets") or []:
                        t = _infer_pmus_price_terms(m, end_iso)
                        if t is None or t.lower is None or t.upper is not None:
                            continue
                        mslug_p = str(m.get("slug") or "")
                        dist = abs(float(t.lower) - spot) / spot
                        is_held_p = (VenueKind.PMUS, mslug_p) in self.positions
                        if dist <= 0.045 or is_held_p:
                            cands_p.append((0.0 if is_held_p else dist, m, t))
                    cands_p.sort(key=lambda x: x[0])
                    held_p_cnt = sum(1 for d0, _, _ in cands_p if d0 == 0.0)
                    for _, m, t in cands_p[: max(8, held_p_cnt + 2)]:
                        slug = str(m.get("slug") or "")
                        if not slug:
                            continue
                        fc = _frac(m.get("feeCoefficient")) or Fraction(95, 1000)
                        existing = self.contracts.get((VenueKind.PMUS, slug))
                        tc = TrackedContract(
                            venue=VenueKind.PMUS,
                            instrument_id=slug,
                            event_id=eslug,
                            asset=sym,
                            horizon_tag="1h",
                            strike=float(t.lower),
                            expiry_ms=end_ms,
                            fee_coeff=fc,
                            exchange_index=0,
                            price_terms=t,
                            book=(existing.book if existing else None),
                            last_book_mono=(existing.last_book_mono if existing else 0.0),
                        )
                        if tc.book is None:
                            try:
                                tc.book = self.pmus.fetch_market_book(slug, event_id=eslug, title=slug, fee_coeff=fc, price_terms=t)
                                tc.last_book_mono = time.monotonic()
                            except Exception:
                                pass
                        found[(VenueKind.PMUS, slug)] = tc
                    break
            except Exception:
                continue

        # 2. Kalshi Shard 2: 5-Asset 15m + Scaled Multi-Bucket Hourly Above (KX*D) + Range (KXBTC/KXETH/KXXRP) for Wave 10 Structural Arb!
        k_meta_to_seed: dict[str, dict[str, Any]] = {}
        for sym, series, htag, ckind, max_atm in (
            ("BTC", "KXBTC15M", "15m", "above", 1),
            ("ETH", "KXETH15M", "15m", "above", 1),
            ("SOL", "KXSOL15M", "15m", "above", 1),
            ("XRP", "KXXRP15M", "15m", "above", 1),
            ("DOGE", "KXDOGE15M", "15m", "above", 1),
            ("BTC", "KXBTCD", "1h", "above", 10),
            ("BTC", "KXBTC", "1h", "range", 9),
            ("ETH", "KXETHD", "1h", "above", 10),
            ("ETH", "KXETH", "1h", "range", 9),
            ("SOL", "KXSOLD", "1h", "above", 5),
            ("XRP", "KXXRPD", "1h", "above", 6),
            ("XRP", "KXXRP", "1h", "range", 5),
        ):
            try:
                evs = self.kalshi.fetch_series_events(series, limit=1)
                if not evs:
                    continue
                spot = self.live_spots.get(sym, 0.0)
                cands_m: list[tuple[float, dict[str, Any]]] = []
                for m in evs[0].get("markets") or []:
                    fs = _frac(m.get("floor_strike"))
                    cs = _frac(m.get("cap_strike"))
                    end_ms = _parse_iso_ms(m.get("close_time"))
                    if fs is None or end_ms is None:
                        continue
                    if ckind == "range" and (cs is None or str(m.get("strike_type") or "") != "between"):
                        continue
                    if not (10_000 <= end_ms - now_ms <= 5_400_000):
                        continue
                    ref_px = (float(fs) + float(cs)) / 2.0 if (ckind == "range" and cs is not None) else float(fs)
                    dist = abs(ref_px - spot) / max(1.0, spot)
                    is_held = (VenueKind.KALSHI, str(m.get("ticker") or "")) in self.positions
                    if htag == "15m" or dist <= 0.045 or is_held:
                        cands_m.append((0.0 if is_held else dist, m))
                cands_m.sort(key=lambda x: x[0])
                held_cnt = sum(1 for d0, _ in cands_m if d0 == 0.0)
                for _, m in cands_m[: max(max_atm, held_cnt + 2)]:
                    tkr = str(m["ticker"])
                    end_ms = _parse_iso_ms(m.get("close_time")) or 0
                    terms = _infer_kalshi_price_terms(m)
                    existing = self.contracts.get((VenueKind.KALSHI, tkr))
                    cs_f = _frac(m.get("cap_strike"))
                    tc = TrackedContract(
                        venue=VenueKind.KALSHI,
                        instrument_id=tkr,
                        event_id=str(m.get("event_ticker") or evs[0].get("event_ticker") or series),
                        asset=sym,
                        horizon_tag=htag,
                        strike=float(_frac(m.get("floor_strike")) or Fraction(0)),
                        expiry_ms=end_ms,
                        fee_coeff=Fraction(7, 100),
                        exchange_index=int(m.get("exchange_index") or 2),
                        contract_kind=ckind,
                        cap_strike=(float(cs_f) if cs_f is not None else None),
                        price_terms=terms,
                        book=(existing.book if existing else None),
                        last_book_mono=(existing.last_book_mono if existing else 0.0),
                        anchor_mid=(existing.anchor_mid if existing else None),
                        anchor_spot=(existing.anchor_spot if existing else None),
                        anchor_mono=(existing.anchor_mono if existing else 0.0),
                    )
                    found[(VenueKind.KALSHI, tkr)] = tc
                    if tc.book is None:
                        k_meta_to_seed[tkr] = m
            except Exception:
                continue

        # 3. Wave 10 Vector-3 Pre-Market Macro & Cash US Equity Hours (13:20-21:00 UTC = 8:20 AM-4:00 PM EST):
        # Discover BOTH KXINXU (S&P 500, 60 strikes) & KXNASDAQ100U (Nasdaq-100, 400 strikes) on Shard 0!
        now_dt = datetime.now(timezone.utc)
        utc_hr = now_dt.hour + now_dt.minute / 60.0
        if 13.33 <= utc_hr <= 21.0:
            for eq_sym, eq_series, y_cash, y_fut, etf_key, etf_mult, eq_vol in (
                ("SPX", "KXINXU", "^GSPC", "ES=F", "spy_spot", 10.02, 0.22),
                ("NDX", "KXNASDAQ100U", "^NDX", "NQ=F", "qqq_spot", 41.15, 0.27),
            ):
                try:
                    # Live index spot: futures pre-market (before 14:30 UTC), cash index during regular session, OPRA fallback!
                    y_sym = y_cash if utc_hr >= 14.50 else y_fut
                    eq_spot = _fetch_yahoo_index_spot(y_sym) or _fetch_yahoo_index_spot(y_cash)
                    if eq_spot is None and self.opra_metrics.get(etf_key):
                        eq_spot = float(self.opra_metrics[etf_key]) * etf_mult
                    if not eq_spot or eq_spot <= 0:
                        continue
                    self.live_spots[eq_sym] = eq_spot
                    self.live_vols[eq_sym] = eq_vol
                    self.fresh_spot_mono[eq_sym] = time.monotonic()
                    evs = self.kalshi.fetch_series_events(eq_series, limit=1)
                    if not evs:
                        continue
                    cands_eq: list[tuple[float, dict[str, Any]]] = []
                    for m in evs[0].get("markets") or []:
                        fs = _frac(m.get("floor_strike"))
                        end_ms = _parse_iso_ms(m.get("close_time"))
                        if fs is None or end_ms is None or not (10_000 <= end_ms - now_ms <= 7_200_000):
                            continue
                        dist = abs(float(fs) - eq_spot) / max(1.0, eq_spot)
                        is_held_e = (VenueKind.KALSHI, str(m.get("ticker") or "")) in self.positions
                        if dist <= 0.020 or is_held_e:
                            cands_eq.append((0.0 if is_held_e else dist, m))
                    cands_eq.sort(key=lambda x: x[0])
                    for _, m in cands_eq[:8]:
                        tkr = str(m["ticker"])
                        existing = self.contracts.get((VenueKind.KALSHI, tkr))
                        found[(VenueKind.KALSHI, tkr)] = TrackedContract(
                            venue=VenueKind.KALSHI,
                            instrument_id=tkr,
                            event_id=str(m.get("event_ticker") or eq_series),
                            asset=eq_sym,
                            horizon_tag="1h",
                            strike=float(_frac(m.get("floor_strike")) or Fraction(0)),
                            expiry_ms=_parse_iso_ms(m.get("close_time")) or 0,
                            fee_coeff=Fraction(7, 100),
                            exchange_index=int(m.get("exchange_index") or 0),
                            price_terms=_infer_kalshi_price_terms(m),
                            book=(existing.book if existing else None),
                            last_book_mono=(existing.last_book_mono if existing else 0.0),
                            anchor_mid=(existing.anchor_mid if existing else None),
                            anchor_spot=(existing.anchor_spot if existing else None),
                            anchor_mono=(existing.anchor_mono if existing else 0.0),
                        )
                        if existing is None or existing.book is None:
                            k_meta_to_seed[tkr] = m
                except Exception:
                    continue

        # Seed any newly discovered Kalshi orderbooks in ONE single batch REST call!
        if k_meta_to_seed:
            try:
                snaps = self.kalshi.fetch_batch_orderbooks(list(k_meta_to_seed.keys()), market_meta=k_meta_to_seed)
                now_m = time.monotonic()
                for s in snaps:
                    tc = found.get((VenueKind.KALSHI, s.market_id))
                    if tc is not None:
                        tc.book = s
                        tc.last_book_mono = now_m
            except Exception:
                pass

        return found

    async def _cfb_5hz_ws_loop(self) -> None:
        """Wave 30 Dedicated Static CF Benchmarks 5Hz WebSocket (zero rollover teardowns, isolated from 4k/s orderbook delta!)."""
        backoff_s = 0.5
        disconnected_mono: float | None = None
        while not self.stop_flag:
            if self.creds.kalshi is None:
                await asyncio.sleep(5.0)
                return
            try:
                headers = self.creds.kalshi.sign_headers("GET", "/trade-api/ws/v2")
                headers["User-Agent"] = USER_AGENT
                async with websockets.connect(
                    KALSHI_WS,
                    additional_headers=headers,
                    open_timeout=10.0,
                    ping_interval=15.0,
                    ping_timeout=10.0,
                ) as ws:
                    await ws.send(
                        json.dumps({
                            "id": 1,
                            "cmd": "subscribe",
                            "params": {
                                "channels": ["cfbenchmarks_value_5hz"],
                                "index_ids": list(INDEX_TO_ASSET.keys()),
                            },
                        })
                    )
                    if disconnected_mono is not None:
                        dt_s = max(0.0, time.monotonic() - disconnected_mono)
                        self.ws_cfb_reconnects += 1
                        self.ws_cfb_last_downtime_s = dt_s
                        print(f"[cfb_5hz_ws] reconnected after {dt_s:.2f}s downtime (reconnect #{self.ws_cfb_reconnects})", flush=True)
                        disconnected_mono = None
                    backoff_s = 0.5
                    while not self.stop_flag:
                        try:
                            raw = await asyncio.wait_for(ws.recv(), timeout=5.0)
                        except asyncio.TimeoutError:
                            continue
                        mono = time.monotonic()
                        recv_ms = _now_ms()
                        try:
                            frame = json.loads(raw)
                        except Exception:
                            continue
                        mtype = str(frame.get("type") or "")
                        body = frame.get("msg") if isinstance(frame.get("msg"), dict) else frame
                        if mtype in ("cfbenchmarks_value", "cfbenchmarks_value_5hz") or "index_id" in body:
                            idx_id = str(body.get("index_id") or body.get("id") or "")
                            sym = INDEX_TO_ASSET.get(idx_id)
                            val = _frac(body.get("value_usd") or body.get("value") or body.get("price") or body.get("index_value"))
                            if sym and val is not None:
                                fv = float(val)
                                self.live_spots[sym] = fv
                                self.fresh_spot_mono[sym] = mono
                                self.ws_ticks_cfb += 1
                                self.impulse_buffers[sym].append((mono, fv))
                                # Bucket by exact integer UTC second (monotonic, immune to out-of-order replays!)
                                ts_ms = _parse_iso_ms(body.get("source_ts_ms") or body.get("ts") or body.get("timestamp")) or recv_ms
                                sec_bucket = ts_ms // 1000
                                if sec_bucket > self._last_1s_sec.get(sym, -1):
                                    self._last_1s_sec[sym] = sec_bucket
                                    self.twap_1s_buffers[sym].append((sec_bucket * 1000, fv))
                                self.eval_event.set()
            except Exception as exc:
                if disconnected_mono is None:
                    disconnected_mono = time.monotonic()
                    print(f"[cfb_5hz_ws] disconnected ({exc}); retrying in {backoff_s:.1f}s", flush=True)
                await asyncio.sleep(backoff_s)
                backoff_s = min(5.0, backoff_s * 2.0)

    async def _kalshi_ws_loop(self) -> None:
        """Persistent Kalshi Orderbook WebSocket (`orderbook_delta` ONLY — CFB 5Hz runs on dedicated `_cfb_5hz_ws_loop`!)."""
        while not self.stop_flag:
            if self.creds.kalshi is None:
                await asyncio.sleep(5.0)
                return
            tickers = sorted(c.instrument_id for (v, _), c in self.contracts.items() if v is VenueKind.KALSHI)
            if not tickers:
                await asyncio.sleep(1.0)
                continue
            self._kalshi_sub_set = set(tickers)
            yes_books: dict[str, dict[Fraction, Fraction]] = {}
            no_books: dict[str, dict[Fraction, Fraction]] = {}
            try:
                headers = self.creds.kalshi.sign_headers("GET", "/trade-api/ws/v2")
                headers["User-Agent"] = USER_AGENT
                async with websockets.connect(KALSHI_WS, additional_headers=headers, open_timeout=10.0, ping_interval=20.0) as ws:
                    await ws.send(
                        json.dumps({
                            "id": 1,
                            "cmd": "subscribe",
                            "params": {"channels": ["orderbook_delta"], "market_tickers": tickers},
                        })
                    )

                    frame_counter = 0
                    last_rebuild_mono: dict[str, float] = {}
                    while not self.stop_flag:
                        # If new contracts rolled over, reconnect cleanly to refresh orderbook subscriptions (never affects CFB 5Hz!)
                        cur_tickers = {c.instrument_id for (v, _), c in self.contracts.items() if v is VenueKind.KALSHI}
                        if cur_tickers and cur_tickers != self._kalshi_sub_set:
                            break
                        try:
                            raw = await asyncio.wait_for(ws.recv(), timeout=2.0)
                        except asyncio.TimeoutError:
                            continue
                        frame_counter += 1
                        if frame_counter % 25 == 0:
                            await asyncio.sleep(0)  # Never starve hot_eval, cfb_5hz_ws, or bg_sync during 4k msg/s bursts!
                        mono = time.monotonic()
                        recv_ms = _now_ms()
                        try:
                            frame = json.loads(raw)
                        except Exception:
                            continue
                        mtype = str(frame.get("type") or "")
                        body = frame.get("msg") if isinstance(frame.get("msg"), dict) else frame

                        if mtype in ("orderbook_snapshot", "orderbook_delta"):
                            tkr = str(body.get("market_ticker") or "")
                            tc = self.contracts.get((VenueKind.KALSHI, tkr))
                            if tc is None:
                                continue
                            if mtype == "orderbook_snapshot":
                                yb: dict[Fraction, Fraction] = {}
                                nb: dict[Fraction, Fraction] = {}
                                is_d = any(k in body for k in ("yes_dollars_fp", "no_dollars_fp", "yes_dollars", "no_dollars"))
                                sc = Fraction(1) if is_d else Fraction(1, 100)
                                for pair in body.get("yes_dollars_fp") or body.get("yes_dollars") or body.get("yes") or []:
                                    if len(pair) >= 2 and (p := _frac(pair[0])) is not None and (q := _frac(pair[1])) is not None and q > 0:
                                        yb[p * sc] = q
                                for pair in body.get("no_dollars_fp") or body.get("no_dollars") or body.get("no") or []:
                                    if len(pair) >= 2 and (p := _frac(pair[0])) is not None and (q := _frac(pair[1])) is not None and q > 0:
                                        nb[p * sc] = q
                                yes_books[tkr] = yb
                                no_books[tkr] = nb
                            else:
                                side = str(body.get("side") or "").lower()
                                px = _frac(body.get("price_dollars") if "price_dollars" in body else body.get("price"))
                                delta = _frac(body.get("delta_fp") if "delta_fp" in body else body.get("delta"))
                                if px is None or delta is None:
                                    continue
                                if "price_dollars" not in body and px > 1:
                                    px = px / 100
                                bk = yes_books.setdefault(tkr, {}) if side == "yes" else no_books.setdefault(tkr, {})
                                nq = bk.get(px, Fraction(0)) + delta
                                if nq <= 0:
                                    bk.pop(px, None)
                                else:
                                    bk[px] = nq
                            self.ws_frames_kalshi += 1
                            # Throttle full Fraction ladder rebuilds to <=10Hz/ticker so 1k delta/s bursts use <2% CPU!
                            if mtype == "orderbook_delta" and (mono - last_rebuild_mono.get(tkr, 0.0)) < 0.12:
                                continue
                            last_rebuild_mono[tkr] = mono
                            # Only sort/fee-adjust top 3 levels per side (O(k) instead of full book!)
                            top_bids = sorted(yes_books.get(tkr, {}).items(), key=lambda kv: kv[0], reverse=True)[:3]
                            top_asks = sorted(((Fraction(1) - p, q) for p, q in no_books.get(tkr, {}).items()), key=lambda kv: kv[0])[:3]
                            raw_l = _normalize_ladder(top_asks, top_bids)
                            tc.book = LiveBookSnapshot(
                                venue=VenueKind.KALSHI,
                                market_id=tkr,
                                event_id=tc.event_id,
                                title=tkr,
                                raw_ladder=raw_l,
                                fee_adjusted_ladder=kalshi_fee_adjusted_ladder(raw_l, tc.fee_coeff),
                                venue_ts_ms=_parse_iso_ms(body.get("ts")) or recv_ms,
                                recv_ts_ms=recv_ms,
                                mono_ns=time.monotonic_ns(),
                                executable=True,
                                carry_apy=KALSHI_CARRY_APY,
                                fee_coeff=tc.fee_coeff,
                                price_terms=tc.price_terms,
                                exchange_index=tc.exchange_index,
                            )
                            tc.last_book_mono = mono
                            # Exact book-change staleness anchor: ONLY reset anchor when book mid ACTUALLY moves
                            # (or exceeds 25s stale ceiling) so true multi-second impulses are never erased mid-move!
                            if tc.book.best_bid is not None and tc.book.best_ask is not None:
                                sp_now = self.live_spots.get(tc.asset)
                                cur_mid = float((tc.book.best_bid + tc.book.best_ask) / 2)
                                mid_moved = tc.anchor_mid is None or abs(cur_mid - tc.anchor_mid) >= 0.005
                                if sp_now and (mid_moved or (mono - tc.anchor_mono) >= 25.0):
                                    tc.anchor_mid = cur_mid
                                    tc.anchor_spot = sp_now
                                    tc.anchor_mono = mono
                            self.eval_event.set()
            except Exception:
                await asyncio.sleep(1.5)

    async def _pmus_ws_loop(self) -> None:
        """Persistent Polymarket US `MARKET_DATA` WebSocket across active 5m/15m/1h contracts!"""
        while not self.stop_flag:
            if self.creds.pmus is None:
                await asyncio.sleep(5.0)
                return
            slugs = sorted(c.instrument_id for (v, _), c in self.contracts.items() if v is VenueKind.PMUS)
            if not slugs:
                await asyncio.sleep(1.5)
                continue
            self._pmus_sub_set = set(slugs)
            try:
                headers = self.creds.pmus.sign_headers("GET", "/v1/ws/markets")
                headers["User-Agent"] = USER_AGENT
                async with websockets.connect(PMUS_WS_MARKETS, additional_headers=headers, open_timeout=10.0, ping_interval=20.0) as ws:
                    await ws.send(
                        json.dumps({
                            "subscribe": {
                                "request_id": f"semarb-fast-{_now_ms()}",
                                "subscription_type": 1,
                                "market_slugs": slugs,
                            }
                        })
                    )
                    p_frames = 0
                    while not self.stop_flag:
                        cur_slugs = {c.instrument_id for (v, _), c in self.contracts.items() if v is VenueKind.PMUS}
                        if cur_slugs and cur_slugs != self._pmus_sub_set:
                            break
                        try:
                            raw = await asyncio.wait_for(ws.recv(), timeout=2.0)
                        except asyncio.TimeoutError:
                            continue
                        p_frames += 1
                        if p_frames % 20 == 0:
                            await asyncio.sleep(0)
                        mono = time.monotonic()
                        recv_ms = _now_ms()
                        try:
                            data = json.loads(raw)
                        except Exception:
                            continue
                        md = data.get("marketData")
                        if not isinstance(md, dict):
                            continue
                        slug = str(md.get("marketSlug") or md.get("slug") or data.get("marketSlug") or "")
                        tc = self.contracts.get((VenueKind.PMUS, slug))
                        if tc is None:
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
                        tc.book = LiveBookSnapshot(
                            venue=VenueKind.PMUS,
                            market_id=slug,
                            event_id=tc.event_id,
                            title=slug,
                            raw_ladder=raw_l,
                            fee_adjusted_ladder=pmus_fee_adjusted_ladder(raw_l, tc.fee_coeff),
                            venue_ts_ms=_parse_iso_ms(md.get("transactTime")) or recv_ms,
                            recv_ts_ms=recv_ms,
                            mono_ns=time.monotonic_ns(),
                            executable=True,
                            carry_apy=PMUS_CARRY_APY,
                            fee_coeff=tc.fee_coeff,
                            price_terms=tc.price_terms,
                            exchange_index=0,
                        )
                        tc.last_book_mono = mono
                        if tc.book.best_bid is not None and tc.book.best_ask is not None:
                            sp_now = self.live_spots.get(tc.asset)
                            cur_mid = float((tc.book.best_bid + tc.book.best_ask) / 2)
                            mid_moved = tc.anchor_mid is None or abs(cur_mid - tc.anchor_mid) >= 0.005
                            if sp_now and (mid_moved or (mono - tc.anchor_mono) >= 25.0):
                                tc.anchor_mid = cur_mid
                                tc.anchor_spot = sp_now
                                tc.anchor_mono = mono
                        self.ws_frames_pmus += 1
                        self.eval_event.set()
            except Exception:
                await asyncio.sleep(1.5)

    async def _hot_eval_loop(self) -> None:
        """Sub-second event-driven evaluator & non-blocking order dispatcher (<150ms reaction!)."""
        while not self.stop_flag:
            try:
                await asyncio.wait_for(self.eval_event.wait(), timeout=0.5)
            except asyncio.TimeoutError:
                continue
            self.eval_event.clear()
            # Micro-debounce 100ms so bursty 5Hz frames coalesce cleanly!
            await asyncio.sleep(0.10)
            if self.stop_flag or self.risk.kill_switch_tripped:
                continue

            t0 = time.perf_counter()
            now_ms = _now_ms()
            now_mono = time.monotonic()

            # Wave 9 Sub-Second Adverse-Selection Shield: cancel stale/breached resting Range quotes IMMEDIATELY!
            if self.resting_range_quotes:
                stale_quotes = find_stale_resting_range_quotes(
                    resting_quotes=self.resting_range_quotes,
                    contracts=self.contracts,
                    positions=self.positions,
                    now_ms=now_ms,
                    now_mono=now_mono,
                )
                if stale_quotes:
                    async with self.exec_lock:
                        for oid, ex_idx, reason in stale_quotes:
                            self.resting_range_quotes.pop(oid, None)
                            rkey = reason.split("(")[0]
                            self.shield_cancels_by_reason[rkey] = self.shield_cancels_by_reason.get(rkey, 0) + 1
                            if self.router.is_live_armed:
                                try:
                                    await asyncio.to_thread(
                                        self.router.cancel_kalshi_order,
                                        oid,
                                        exchange_index=ex_idx,
                                        dry_run=False,
                                    )
                                except Exception:
                                    pass

            # Wave 12/18/19 Sub-Second Adverse-Selection & 5Hz CFB Lead Shield on resting PMUS quotes!
            if self.resting_pmus_quotes:
                stale_pmus = find_stale_resting_pmus_quotes(
                    resting_quotes=self.resting_pmus_quotes,
                    contracts=self.contracts,
                    positions=self.positions,
                    now_ms=now_ms,
                    now_mono=now_mono,
                    live_spots=self.live_spots,
                    live_vols=self.live_vols,
                )
                if stale_pmus:
                    async with self.exec_lock:
                        for oid, mslug, reason in stale_pmus:
                            self.resting_pmus_quotes.pop(oid, None)
                            self.recently_canceled_pmus[oid] = now_mono
                            rkey = reason.split("(")[0]
                            self.shield_cancels_by_reason[rkey] = self.shield_cancels_by_reason.get(rkey, 0) + 1
                            if self.router.is_live_armed:
                                try:
                                    await asyncio.to_thread(
                                        self.router.cancel_pmus_order,
                                        oid,
                                        market_slug=mslug,
                                        dry_run=False,
                                    )
                                except Exception:
                                    pass

            active_range_sides = {
                (str(q.get("instrument_id") or ""), str(q.get("side") or ""))
                for q in self.resting_range_quotes.values()
            }
            active_pmus_sides = {
                (str(q.get("instrument_id") or ""), str(q.get("side") or ""))
                for q in self.resting_pmus_quotes.values()
            }

            # Prune locked_range_qty for closed Range positions
            for rtkr in list(self.locked_range_qty):
                if abs(float(self.positions.get((VenueKind.KALSHI, rtkr), Fraction(0)))) < 1.0:
                    self.locked_range_qty.pop(rtkr, None)

            contracts_list = list(self.contracts.values())
            # Wave 11 Exact Locked-Triangle Ledger: shields EVERY locked A1/A2 leg from dynamic exits!
            locked_above_map, locked_range_map = compute_locked_triangle_quantities(contracts_list, self.positions)
            merged_locked_range = dict(self.locked_range_qty)
            for rtkr, lq in locked_range_map.items():
                merged_locked_range[rtkr] = max(merged_locked_range.get(rtkr, 0), lq)

            # Tier-0A: Wave 9/10/11 Range Inventory Auto-Hedger (1-Leg & 2-Leg Triangle Lock + 0%-Fee Maker Lock + Exit MM!)
            range_hedge_sigs = evaluate_range_inventory_hedges(
                contracts=contracts_list,
                position_details=self.position_details,
                positions=self.positions,
                kalshi_shard_cash=self.router.kalshi_shard_balances,
                now_ms=now_ms,
                active_range_quote_sides=active_range_sides,
                locked_range_qty=merged_locked_range,
            )
            # Tier-0B: Dynamic Alpha Exits on UNLOCKED Above/Binary positions (NEVER touches locked triangle legs!)
            exit_sigs = evaluate_dynamic_exits(
                contracts=contracts_list,
                position_details=self.position_details,
                live_spots=self.live_spots,
                live_vols=self.live_vols,
                twap_1s_buffers=self.twap_1s_buffers,
                venue_equity=self.bals,
                now_ms=now_ms,
                kelly_fraction=self.params.kelly_fraction,
                opra_stress=self.opra_stress,
                locked_above_qty=locked_above_map,
            )
            # Tier-0C: Wave 11/14/25 Dual-Venue Portfolio Netting & Persistent-Delta Neutralizer (18$/1% band, 5m excluded!)
            self.portfolio_delta_1pct, delta_hedge_sigs = evaluate_portfolio_delta_hedges(
                contracts=contracts_list,
                positions=self.positions,
                locked_above_qty=locked_above_map,
                locked_range_qty=merged_locked_range,
                live_spots=self.live_spots,
                live_vols=self.live_vols,
                kalshi_shard_cash=self.router.kalshi_shard_balances,
                now_ms=now_ms,
                active_quote_sides=(active_range_sides | active_pmus_sides),
                delta_threshold_usd_per_1pct=18.0,
                free_cash=self.router.free_cash_by_venue or self.bals,
            )
            # Tier-1E: Wave 14 Exact 15m <-> 1h Same-`:00`-Expiry Monotonicity & Collision Arbitrage (:45 -> :00!)
            same_exp_sigs = detect_same_expiry_15m_1h_arb(
                contracts_list,
                free_cash=self.router.free_cash_by_venue or self.bals,
                kalshi_shard_cash=self.router.kalshi_shard_balances,
                now_ms=now_ms,
            )
            # Tier-1G: Wave 16 Cross-Venue Kalshi Range <-> PMUS/Kalshi Above 3-Leg Triangle Arbitrage!
            xvenue_tri_sigs = detect_cross_venue_triangle_arb(
                contracts_list,
                free_cash=self.router.free_cash_by_venue or self.bals,
                kalshi_shard_cash=self.router.kalshi_shard_balances,
                now_ms=now_ms,
            )
            entry_sigs = evaluate_fast_signals(
                contracts=contracts_list,
                live_spots=self.live_spots,
                live_vols=self.live_vols,
                fresh_spot_mono=self.fresh_spot_mono,
                twap_1s_buffers=self.twap_1s_buffers,
                impulse_buffers=self.impulse_buffers,
                free_cash=self.router.free_cash_by_venue or self.bals,
                venue_equity=self.bals,
                kalshi_shard_cash=self.router.kalshi_shard_balances,
                positions=self.positions,
                event_exposures=self.event_exposures,
                now_ms=now_ms,
                now_mono=now_mono,
                kelly_fraction=self.params.kelly_fraction,
                opra_stress=self.opra_stress,
                opra_stress_crypto=self.opra_stress_crypto,
                opra_stress_equity=self.opra_stress_equity,
                active_range_quote_sides=active_range_sides,
                allow_kalshi_snipe=False,
            )
            # Wave 22/26/28 5Hz Velocity + 30bp/5m Drift Circuit-Breaker (blocks counter-trend passive MM during slides!)
            # Wave 24 Regression Purge: REMOVED tier1_pmus_kalshi_dislocation_snipe!
            breakout_paused = compute_breakout_pause_sides(self.twap_1s_buffers, now_ms)
            # Tier-1C: Wave 12-29 Dual-Anchor PMUS MM — strictly 35-65c sweet spot (+$24.69 post-W18 FIFO, cuts 65-85c trap!)
            pmus_x_mm_sigs = detect_pmus_kalshi_anchored_mm(
                contracts_list,
                free_cash=self.router.free_cash_by_venue or self.bals,
                venue_equity=self.bals,
                positions=self.positions,
                position_details=self.position_details,
                event_exposures=self.event_exposures,
                now_ms=now_ms,
                active_pmus_quote_sides=active_pmus_sides,
                live_vols=self.live_vols,
                live_spots=self.live_spots,
                portfolio_delta_1pct=self.portfolio_delta_1pct,
                size_mult=self.scorecard.size_multiplier("tier1_pmus_kalshi_mm", now_mono),
                breakout_paused_sides=breakout_paused,
                entry_cost_band=(0.35, 0.65),
            )
            # Tier-1D: Wave 13/16/17/29 PMUS-Internal Monotonicity Arbs + 0%-Fee 5m Exit MM!
            # Wave 29 Codex FIFO Purge: RETIRED `tier1_pmus_5m_mm` (-$21.88 FIFO, negative in ALL 3 eras!) to shadow!
            pmus_w13_sigs = [
                s
                for s in detect_pmus_monotonicity_and_5m_mm(
                    contracts_list,
                    free_cash=self.router.free_cash_by_venue or self.bals,
                    venue_equity=self.bals,
                    positions=self.positions,
                    event_exposures=self.event_exposures,
                    live_spots=self.live_spots,
                    live_vols=self.live_vols,
                    fresh_spot_mono=self.fresh_spot_mono,
                    now_ms=now_ms,
                    now_mono=now_mono,
                    active_pmus_quote_sides=active_pmus_sides,
                    portfolio_delta_1pct=self.portfolio_delta_1pct,
                    position_details=self.position_details,
                    breakout_paused_sides=breakout_paused,
                )
                if s.pillar != "tier1_pmus_5m_mm"
            ]
            # Tier-1F (Wave 29 Codex FIFO Purge): RETIRED `tier1_ladder_interp_mm` (-$16.86 PMUS / -$2.64 Kalshi FIFO!) to shadow!
            interp_mm_sigs: list[FastSignal] = []
            # Tier-1H: Wave 27 Vector-1 0%-Fee Same-Expiry (`15m/5m <-> 1h` Ladder) Passive Convergence MM!
            same_exp_conv_sigs = detect_same_expiry_convergence_mm(
                contracts_list,
                free_cash=self.router.free_cash_by_venue or self.bals,
                venue_equity=self.bals,
                positions=self.positions,
                event_exposures=self.event_exposures,
                live_vols=self.live_vols,
                live_spots=self.live_spots,
                now_ms=now_ms,
                active_pmus_quote_sides=active_pmus_sides,
                portfolio_delta_1pct=self.portfolio_delta_1pct,
                size_mult=self.scorecard.size_multiplier("tier1_same_expiry_convergence_mm", now_mono),
                breakout_paused_sides=breakout_paused,
            )
            # Tier-0D (Wave 28 Item-3): Standalone 5Hz-Anchored 0%-Fee Exit MM for unmatched PMUS 15m/1h positions!
            kalshi_exit_slugs = {
                s.orders[0].instrument_id
                for s in pmus_x_mm_sigs
                if s.pillar == "tier0_pmus_kalshi_exit_mm" and s.orders
            }
            standalone_exit_sigs = detect_pmus_standalone_exit_mm(
                contracts_list,
                positions=self.positions,
                position_details=self.position_details,
                live_spots=self.live_spots,
                live_vols=self.live_vols,
                fresh_spot_mono=self.fresh_spot_mono,
                now_ms=now_ms,
                now_mono=now_mono,
                active_pmus_quote_sides=active_pmus_sides,
                kalshi_exit_slugs=kalshi_exit_slugs,
                locked_above_qty=locked_above_map,
            )
            # Wave 27 CRITICAL PRIORITY FIX: lift 100%-WR tier1_twap_60s & exact structural arbs ABOVE passive MM quotes
            # so `sigs[:14]` NEVER truncates final-60s Multi-Strike TWAP Math-Lock sweeps at :59:25Z!
            priority_arb_pillars = frozenset({
                "tier1_twap_60s", "tier1_xvenue_arb", "tier1_kalshi_monotonicity",
                "tier1_kalshi_triangle", "tier1_kalshi_multibucket_arb",
            })
            priority_entry_sigs = [s for s in entry_sigs if s.pillar in priority_arb_pillars]
            other_entry_sigs = [s for s in entry_sigs if s.pillar not in priority_arb_pillars]
            sigs = (
                range_hedge_sigs
                + exit_sigs
                + standalone_exit_sigs
                + priority_entry_sigs
                + delta_hedge_sigs
                + xvenue_tri_sigs
                + same_exp_sigs
                + same_exp_conv_sigs
                + pmus_w13_sigs
                + pmus_x_mm_sigs
                + interp_mm_sigs
                + other_entry_sigs
            )
            self.last_eval_ms = round((time.perf_counter() - t0) * 1000.0, 3)
            self.eval_runs += 1
            self.last_top_signals = sigs[:10]

            if not sigs:
                continue

            async with self.exec_lock:
                submitted_by_venue: dict[VenueKind, int] = {VenueKind.PMUS: 0, VenueKind.KALSHI: 0}
                for sig in sigs[:14]:
                    if not self.scorecard.is_pillar_allowed(sig.pillar, now_mono):
                        continue
                    if sig.tier not in (0, 1) and submitted_by_venue.get(sig.venue, 0) >= 1:
                        continue
                    key = (sig.venue, sig.instrument_id)
                    if self.in_flight_until.get(key, 0.0) > now_mono:
                        continue
                    if self.error_cooldown_until.get(key, 0.0) > now_mono:
                        continue
                    # Correlated-crypto guard: allow AT MOST ONE directional 5Hz impulse entry per direction ("up"/"down") every 90s across ALL 5 correlated cryptos!
                    if sig.pillar == "tier2_5hz_snipe":
                        imp_dir = "up" if sig.orders[0].side == "buy_yes" else "down"
                        if self.correlated_impulse_until.get(imp_dir, 0.0) > now_mono:
                            continue
                    # Wave 18/25 Per-Asset Delta-Hedge Cooldown + 90s Direction-Reversal Hysteresis Lock!
                    if sig.pillar == "tier0_portfolio_delta_hedge":
                        dh_asset = str((sig.metadata or {}).get("asset") or "")
                        if dh_asset and self.delta_hedge_asset_until.get(dh_asset, 0.0) > now_mono:
                            continue
                        dh_side = sig.orders[0].side if sig.orders else ""
                        dh_d = abs(float((sig.metadata or {}).get("delta_1pct") or 0.0))
                        prev_dh = self.delta_hedge_last_side.get(dh_asset)
                        if prev_dh and prev_dh[0] != dh_side and (now_mono - prev_dh[1]) < 90.0 and dh_d < 38.0:
                            continue
                    # High-frequency cooldowns on pure structural/latency alpha (spam-ready!):
                    if sig.pillar in ("tier1_xvenue_arb", "tier1_xvenue_triangle", "tier1_kalshi_monotonicity", "tier1_pmus_monotonicity", "tier1_same_expiry_15m_1h_arb", "tier1_kalshi_triangle", "tier1_kalshi_multibucket_arb", "tier0_range_triangle_lock"):
                        self.in_flight_until[key] = now_mono + 8.0
                    elif sig.pillar == "tier1_twap_60s":
                        # Wave 28 Item-2: 4s micro-cooldown on >=98% Math-Locks to re-sweep refilling final-34s books!
                        self.in_flight_until[key] = now_mono + (4.0 if (sig.metadata or {}).get("is_math_lock") else 12.0)
                    elif sig.pillar == "tier0_portfolio_delta_hedge":
                        self.in_flight_until[key] = now_mono + 25.0
                        dh_asset = str((sig.metadata or {}).get("asset") or "")
                        if dh_asset:
                            self.delta_hedge_asset_until[dh_asset] = now_mono + 25.0
                            if sig.orders:
                                self.delta_hedge_last_side[dh_asset] = (sig.orders[0].side, now_mono)
                    elif sig.pillar in ("tier0_range_exit_mm", "tier0_range_maker_lock", "tier0_pmus_kalshi_exit_mm", "tier0_pmus_5m_exit_mm", "tier0_pmus_1h_standalone_exit_mm"):
                        self.in_flight_until[key] = now_mono + (20.0 if sig.pillar == "tier0_pmus_5m_exit_mm" else 25.0)
                    elif sig.tier == 0:
                        self.in_flight_until[key] = now_mono + 15.0
                    elif sig.pillar == "tier1_pmus_kalshi_dislocation_snipe":
                        self.in_flight_until[key] = now_mono + 25.0
                    elif sig.pillar in ("tier1_replication_range_mm", "tier1_pmus_kalshi_mm", "tier1_pmus_kalshi_mm_l2", "tier1_same_expiry_convergence_mm", "tier1_pmus_5m_mm", "tier1_ladder_interp_mm"):
                        self.in_flight_until[key] = now_mono + 20.0
                    elif sig.pillar == "tier2_spring_coil_wing":
                        self.in_flight_until[key] = now_mono + 300.0
                    elif sig.pillar == "tier2_5hz_snipe":
                        self.in_flight_until[key] = now_mono + 45.0
                        imp_dir = "up" if sig.orders[0].side == "buy_yes" else "down"
                        self.correlated_impulse_until[imp_dir] = now_mono + 90.0
                    else:
                        self.in_flight_until[key] = now_mono + 45.0

                    any_ok = False
                    # Wave 29/31A/31B-hotfix: Three-state Exchange-Confirmed Fill Reconciliation + Fail-Closed Residual Recovery!
                    bundle_id = f"b-{now_ms}-{sig.pillar[:10]}"
                    matched_qty: Fraction | None = None
                    leg_fills: list[tuple[LiveOrderRequest, Fraction | None, bool]] = []
                    is_multi_leg_arb = sig.pillar in ("tier1_xvenue_arb", "tier1_xvenue_triangle", "tier1_kalshi_monotonicity", "tier1_pmus_monotonicity", "tier1_same_expiry_15m_1h_arb", "tier1_kalshi_triangle", "tier1_kalshi_multibucket_arb", "tier0_range_triangle_lock") and len(sig.orders) >= 2
                    for leg_idx, oreq in enumerate(sig.orders):
                        # Wave 29 P1 #5: Strict local reduce_only enforcement (PMUS lacks native reduce_only; never flip/open inventory!)
                        if oreq.reduce_only:
                            cur_pos_q = float(self.positions.get((oreq.venue, oreq.instrument_id), Fraction(0)))
                            valid_dir = (cur_pos_q > 0 and oreq.side == "sell_yes") or (cur_pos_q < 0 and oreq.side == "buy_yes")
                            reducible = int(abs(cur_pos_q))
                            if (not valid_dir) or reducible < 1:
                                continue
                            if float(oreq.quantity) > reducible:
                                oreq = LiveOrderRequest(
                                    venue=oreq.venue, instrument_id=oreq.instrument_id, side=oreq.side,
                                    quantity=Fraction(reducible), limit_price=oreq.limit_price,
                                    time_in_force=oreq.time_in_force, post_only=oreq.post_only,
                                    strategy_tag=oreq.strategy_tag, exchange_index=oreq.exchange_index,
                                    reduce_only=True,
                                )
                        if is_multi_leg_arb and leg_idx >= 1:
                            if matched_qty is None or matched_qty < 1:
                                break  # Prior leg filled 0 or unknown -> abort hedge legs cleanly (zero unhedged skew!)
                            # Wave 31A: Adaptive Leg-2 slippage headroom capped to preserve >= +0.5c guaranteed arb profit!
                            adj_px = compute_leg2_hedge_limit_price(
                                oreq,
                                net_edge=float((sig.metadata or {}).get("net_edge") or 0.0),
                            )
                            oreq = LiveOrderRequest(
                                venue=oreq.venue,
                                instrument_id=oreq.instrument_id,
                                side=oreq.side,
                                quantity=matched_qty,
                                limit_price=adj_px,
                                time_in_force=oreq.time_in_force,
                                post_only=oreq.post_only,
                                strategy_tag=oreq.strategy_tag,
                                exchange_index=oreq.exchange_index,
                                reduce_only=oreq.reduce_only,
                            )
                        try:
                            res = await asyncio.to_thread(
                                self.router.submit_order,
                                oreq,
                                dry_run=(not self.router.is_live_armed),
                            )
                        except Exception as exc:
                            self.orders_rejected += 1
                            ev_rec = {
                                "ts": datetime.now(timezone.utc).strftime("%H:%M:%SZ"),
                                "ts_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                                "cycle": self.dashboard_cycle,
                                "venue": oreq.venue.value,
                                "pillar": sig.pillar,
                                "instrument_id": oreq.instrument_id,
                                "side": oreq.side,
                                "qty": float(oreq.quantity),
                                "limit_price": float(oreq.limit_price),
                                "exchange_index": int(oreq.exchange_index),
                                "status": f"network_err:{type(exc).__name__}",
                                "accepted": False,
                                "order_id": None,
                                "description": sig.description,
                                "error": str(exc)[:180],
                            }
                            self.order_log.append(ev_rec)
                            _append_equity_history(ev_rec, self.events_file)
                            if is_multi_leg_arb:
                                # Network error -> fill state is UNKNOWN (False), NEVER assume 0 for Leg-2 recovery!
                                leg_fills.append((oreq, None, False))
                                if leg_idx == 0:
                                    matched_qty = Fraction(0)
                            continue
                        self.orders_sent += 1
                        filled_opt: Fraction | None = None
                        fill_confirmed = False
                        filled_leg = Fraction(0)
                        if res.accepted:
                            any_ok = True
                            self.orders_accepted += 1
                            self.scorecard.record_submission(
                                pillar=sig.pillar,
                                venue=oreq.venue,
                                instrument_id=oreq.instrument_id,
                                side=oreq.side,
                                limit_price=float(oreq.limit_price),
                                now_mono=now_mono,
                            )
                            if oreq.time_in_force == "ioc":
                                filled_opt, is_term = _parse_filled_qty_strict(oreq.venue, res.response_body, oreq.quantity)
                                # Wave 31B-hotfix: PMUS POST /v1/orders returns ack-only; query GET /v1/order/{id}
                                # to get exchange-confirmed terminal cumQuantity before journaling or Leg-2 recovery!
                                if (filled_opt is None or not is_term) and res.order_id and self.router.is_live_armed:
                                    for _poll in range(2):
                                        ord_body = await asyncio.to_thread(
                                            self.router.fetch_order_fill_state,
                                            oreq.venue,
                                            res.order_id,
                                            exchange_index=oreq.exchange_index,
                                        )
                                        if ord_body is not None:
                                            filled_opt, is_term = _parse_filled_qty_strict(oreq.venue, ord_body, oreq.quantity)
                                            if filled_opt is not None and is_term:
                                                break
                                        if _poll == 0:
                                            await asyncio.sleep(0.12)
                                fill_confirmed = (filled_opt is not None and is_term)
                                filled_leg = filled_opt if filled_opt is not None else Fraction(0)
                            if is_multi_leg_arb:
                                # Leg 1 -> Leg 2 sizing stays strictly fail-closed (unknown = 0 so Leg 2 never opens naked!)
                                eff_f = filled_opt if (filled_opt is not None and fill_confirmed) else Fraction(0)
                                matched_qty = eff_f if leg_idx == 0 else min(matched_qty or Fraction(0), eff_f)
                            # Track resting 0%-fee Kalshi quotes (Range + Maker-Lock + Delta-Hedge + Ladder-Interp) for sub-second shield!
                            if (
                                oreq.venue is VenueKind.KALSHI
                                and sig.pillar in ("tier1_replication_range_mm", "tier0_range_exit_mm", "tier0_range_maker_lock", "tier0_portfolio_delta_hedge", "tier1_ladder_interp_mm")
                                and res.order_id
                                and oreq.post_only
                            ):
                                md = sig.metadata or {}
                                self.resting_range_quotes[res.order_id] = {
                                    "instrument_id": oreq.instrument_id,
                                    "side": oreq.side,
                                    "limit_price": float(oreq.limit_price),
                                    "exchange_index": int(oreq.exchange_index),
                                    "tag": sig.pillar,
                                    "a1": str(md.get("a1") or ""),
                                    "a2": str(md.get("a2") or ""),
                                    "lo_id": str(md.get("lo_id") or ""),
                                    "hi_id": str(md.get("hi_id") or ""),
                                    "w_hi": float(md.get("w_hi") or 0.5),
                                    "range_ticker": str(md.get("range_ticker") or oreq.instrument_id),
                                    "entry_cost": float(md.get("entry_cost") or md.get("entry") or 0.0),
                                    "is_long_range": bool(md.get("is_long_range", True)),
                                    "created_mono": now_mono,
                                }
                            # Track resting 0%-fee PMUS quotes (Kalshi-anchored + 5m entry/exit + PMUS delta-hedge + Ladder-Interp) for sub-second cancel shield!
                            if (
                                oreq.venue is VenueKind.PMUS
                                and sig.pillar in ("tier1_pmus_kalshi_mm", "tier1_pmus_kalshi_mm_l2", "tier1_same_expiry_convergence_mm", "tier0_pmus_kalshi_exit_mm", "tier0_pmus_1h_standalone_exit_mm", "tier1_pmus_5m_mm", "tier0_pmus_5m_exit_mm", "tier0_portfolio_delta_hedge", "tier1_ladder_interp_mm")
                                and res.order_id
                                and oreq.time_in_force == "gtc"
                            ):
                                md = sig.metadata or {}
                                tc_q = self.contracts.get((VenueKind.PMUS, oreq.instrument_id))
                                sp_q = float(self.live_spots.get(tc_q.asset, 0.0)) if tc_q is not None else 0.0
                                self.resting_pmus_quotes[res.order_id] = {
                                    "instrument_id": oreq.instrument_id,
                                    "side": oreq.side,
                                    "limit_price": float(oreq.limit_price),
                                    "tag": sig.pillar,
                                    "k_anchor": str(md.get("k_anchor") or ""),
                                    "lo_id": str(md.get("lo_id") or ""),
                                    "hi_id": str(md.get("hi_id") or ""),
                                    "lo_venue": str(md.get("lo_venue") or "pmus"),
                                    "hi_venue": str(md.get("hi_venue") or "pmus"),
                                    "w_hi": float(md.get("w_hi") or 0.5),
                                    "spot_at_quote": sp_q,
                                    "created_mono": now_mono,
                                }
                            if sig.pillar == "tier1_xvenue_arb" and (sig.metadata or {}).get("rebalance_to") and leg_idx == 0:
                                self.rebalance_arbs_sent += 1
                            if sig.pillar == "tier0_range_triangle_lock" and filled_leg and filled_leg > 0:
                                # Optimistically update locked A1/A2 leg inventory AND locked_range_qty so we NEVER over-lock!
                                delta_q = filled_leg if oreq.side == "buy_yes" else -filled_leg
                                pk = (oreq.venue, oreq.instrument_id)
                                self.positions[pk] = self.positions.get(pk, Fraction(0)) + delta_q
                                if leg_idx == 0:
                                    rtkr = str((sig.metadata or {}).get("range_ticker") or "")
                                    if rtkr:
                                        self.locked_range_qty[rtkr] = self.locked_range_qty.get(rtkr, 0) + int(filled_leg)
                            elif sig.tier == 0 and oreq.time_in_force == "ioc":
                                # Optimistically reduce tracked position immediately until next 10s sync!
                                self.position_details.pop((oreq.venue, oreq.instrument_id), None)
                            elif sig.event_id and sig.tier != 0:
                                # Optimistically reserve exposure until next 10s balance sync!
                                self.event_exposures[(oreq.venue, sig.event_id)] = (
                                    self.event_exposures.get((oreq.venue, sig.event_id), Fraction(0))
                                    + Fraction(str(round(sig.capital_usd, 2)))
                                )
                        else:
                            filled_opt = Fraction(0)
                            fill_confirmed = True  # Exchange rejected -> confirmed zero filled!
                            filled_leg = Fraction(0)
                            self.orders_rejected += 1
                            err_s = str(res.error or "").lower()
                            if "insufficient_balance" in err_s or "insufficient" in err_s:
                                self.error_cooldown_until[(oreq.venue, oreq.instrument_id)] = now_mono + 120.0
                                self.error_cooldown_until[key] = now_mono + 120.0
                            elif res.status in ("http_400", "http_404", "http_422"):
                                self.error_cooldown_until[(oreq.venue, oreq.instrument_id)] = now_mono + 90.0
                        fill_state_str = (
                            "confirmed"
                            if fill_confirmed
                            else ("partial_live" if filled_opt is not None else ("resting_gtc" if oreq.time_in_force != "ioc" else "unknown"))
                        )
                        ev_rec = {
                            "ts": datetime.now(timezone.utc).strftime("%H:%M:%SZ"),
                            "ts_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                            "cycle": self.dashboard_cycle,
                            "bundle_id": bundle_id,
                            "filled_qty": (float(filled_opt) if filled_opt is not None else None),
                            "fill_state": fill_state_str,
                            "venue": res.venue.value,
                            "pillar": sig.pillar,
                            "instrument_id": res.instrument_id,
                            "side": oreq.side,
                            "qty": float(oreq.quantity),
                            "limit_price": float(oreq.limit_price),
                            "exchange_index": int(oreq.exchange_index),
                            "status": res.status,
                            "accepted": bool(res.accepted),
                            "order_id": res.order_id,
                            "description": sig.description,
                            "error": res.error,
                        }
                        self.order_log.append(ev_rec)
                        _append_equity_history(ev_rec, self.events_file)
                        if is_multi_leg_arb:
                            leg_fills.append((oreq, filled_opt, fill_confirmed))
                    # Wave 31A/31B-hotfix Fail-Closed Residual Recovery: ONLY unwind Leg 1 when BOTH legs have
                    # exchange-confirmed terminal fills (NEVER unwind on an unknown Leg-2 ack!).
                    if sig.pillar == "tier1_xvenue_arb" and len(leg_fills) >= 2:
                        leg1_req, leg1_opt, leg1_conf = leg_fills[0]
                        leg2_req, leg2_opt, leg2_conf = leg_fills[1]
                        if leg1_conf and leg1_opt is not None and leg1_opt >= 1:
                            d1 = leg1_opt if leg1_req.side == "buy_yes" else -leg1_opt
                            pk1 = (leg1_req.venue, leg1_req.instrument_id)
                            self.positions[pk1] = self.positions.get(pk1, Fraction(0)) + d1
                        if leg2_conf and leg2_opt is not None and leg2_opt >= 1:
                            d2 = leg2_opt if leg2_req.side == "buy_yes" else -leg2_opt
                            pk2 = (leg2_req.venue, leg2_req.instrument_id)
                            self.positions[pk2] = self.positions.get(pk2, Fraction(0)) + d2
                        residual_q = should_submit_xarb_residual_recovery(leg1_opt, leg1_conf, leg2_opt, leg2_conf)
                        if leg1_conf and (leg1_opt or Fraction(0)) >= 1 and not leg2_conf:
                            # Unknown Leg-2 fill state -> DO NOT unwind Leg 1 (could destroy a completed hedge!); defer to sync!
                            def_ev = {
                                "ts": datetime.now(timezone.utc).strftime("%H:%M:%SZ"),
                                "ts_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                                "cycle": self.dashboard_cycle,
                                "bundle_id": bundle_id,
                                "filled_qty": None,
                                "fill_state": "unknown",
                                "venue": leg1_req.venue.value,
                                "pillar": "tier0_xarb_residual_recovery",
                                "instrument_id": leg1_req.instrument_id,
                                "side": leg1_req.side,
                                "qty": float(leg1_opt or Fraction(0)),
                                "limit_price": float(leg1_req.limit_price),
                                "exchange_index": int(leg1_req.exchange_index),
                                "status": "deferred_unknown_leg2_fill",
                                "accepted": False,
                                "order_id": None,
                                "description": f"DEFERRED RECOVERY: Leg 2 fill unknown for {bundle_id} — refusing to unwind Leg 1 until exchange sync!",
                                "error": None,
                            }
                            self.order_log.append(def_ev)
                            _append_equity_history(def_ev, self.events_file)
                            self.eval_event.set()
                        elif residual_q >= 1:
                            tc_l1 = self.contracts.get((leg1_req.venue, leg1_req.instrument_id))
                            rec_req = build_xarb_residual_recovery_order(
                                leg1_req,
                                residual_qty=residual_q,
                                book=(tc_l1.book if tc_l1 is not None else None),
                            )
                            if rec_req is not None:
                                try:
                                    rec_res = await asyncio.to_thread(
                                        self.router.submit_order,
                                        rec_req,
                                        dry_run=(not self.router.is_live_armed),
                                    )
                                    self.orders_sent += 1
                                    if rec_res.accepted:
                                        self.orders_accepted += 1
                                    else:
                                        self.orders_rejected += 1
                                    rec_ev = {
                                        "ts": datetime.now(timezone.utc).strftime("%H:%M:%SZ"),
                                        "ts_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
                                        "cycle": self.dashboard_cycle,
                                        "bundle_id": bundle_id,
                                        "filled_qty": None,
                                        "fill_state": "resting_gtc",
                                        "venue": rec_res.venue.value,
                                        "pillar": "tier0_xarb_residual_recovery",
                                        "instrument_id": rec_res.instrument_id,
                                        "side": rec_req.side,
                                        "qty": float(rec_req.quantity),
                                        "limit_price": float(rec_req.limit_price),
                                        "exchange_index": int(rec_req.exchange_index),
                                        "status": rec_res.status,
                                        "accepted": bool(rec_res.accepted),
                                        "order_id": rec_res.order_id,
                                        "description": f"0%-FEE XARB RESIDUAL RECOVERY ({int(residual_q)} confirmed unhedged from {bundle_id}) -> {rec_req.side}@{float(rec_req.limit_price):.2f}",
                                        "error": rec_res.error,
                                    }
                                    self.order_log.append(rec_ev)
                                    _append_equity_history(rec_ev, self.events_file)
                                    self.eval_event.set()
                                except Exception:
                                    pass
                    if any_ok:
                        submitted_by_venue[sig.venue] = submitted_by_venue.get(sig.venue, 0) + 1

    async def _equity_futures_loop(self) -> None:
        """Wave 15 Dedicated Sub-5s Async US Equity Futures/Index Loop (`ES=F`/`NQ=F` pre-market -> `^GSPC`/`^NDX` cash)."""
        while not self.stop_flag:
            now_dt = datetime.now(timezone.utc)
            utc_hr = now_dt.hour + now_dt.minute / 60.0
            if 13.25 <= utc_hr <= 21.10:
                updated_any = False
                for eq_sym, y_cash, y_fut in (("SPX", "^GSPC", "ES=F"), ("NDX", "^NDX", "NQ=F")):
                    try:
                        y_s = y_cash if utc_hr >= 14.50 else y_fut
                        epx = await asyncio.to_thread(_fetch_yahoo_index_spot, y_s)
                        if epx is not None and epx > 0:
                            now_m = time.monotonic()
                            self.live_spots[eq_sym] = epx
                            self.fresh_spot_mono[eq_sym] = now_m
                            self.twap_1s_buffers[eq_sym].append((_now_ms(), epx))
                            self.impulse_buffers[eq_sym].append((now_m, epx))
                            updated_any = True
                    except Exception:
                        pass
                if updated_any:
                    self.eval_event.set()
                await asyncio.sleep(4.0)
            else:
                await asyncio.sleep(20.0)

    async def _background_sync_loop(self) -> None:
        """Non-blocking 10-second sync of balances, positions, vols, rollovers, OPRA, and live dashboard!"""
        boot_mono = time.monotonic()
        # Boot already seeded vols & contracts — don't stall cycle #1 re-fetching them!
        last_vol_ts = boot_mono
        last_disc_ts = boot_mono
        last_opra_ts = boot_mono - 285.0  # Run OPRA ~15s after cycle #1 writes dashboard!
        last_intl_ts = boot_mono - 110.0  # Run PM_INTL ~10s after cycle #1 writes dashboard!
        deadline = boot_mono + self.hours * 3600.0

        while not self.stop_flag and time.monotonic() < deadline:
            self.dashboard_cycle += 1
            now_mono = time.monotonic()

            # 1. Sync live M2M balances, positions, event exposures, and open orders on dedicated sync_router!
            try:
                self.bals = await asyncio.to_thread(self.sync_router.sync_live_balances)
                self.router.free_cash_by_venue = dict(self.sync_router.free_cash_by_venue)
                if self.sync_router.kalshi_shard_balances:
                    self.router.kalshi_shard_balances = dict(self.sync_router.kalshi_shard_balances)
                prev_positions = dict(self.positions)
                self.positions = await asyncio.to_thread(self.sync_router.fetch_positions)
                self.position_details = await asyncio.to_thread(self.sync_router.fetch_position_details)
                self.event_exposures = await asyncio.to_thread(self.sync_router.fetch_event_exposures)
                self.open_orders = await asyncio.to_thread(self.sync_router.fetch_open_orders)
                # Wave 20 Real-Time Per-Pillar Markout Attribution on synced position deltas!
                all_pk = set(prev_positions) | set(self.positions)
                for pk in all_pk:
                    pq = float(prev_positions.get(pk, Fraction(0)))
                    nq = float(self.positions.get(pk, Fraction(0)))
                    if abs(nq - pq) >= 0.99:
                        tc_m = self.contracts.get(pk)
                        lm = (
                            float((tc_m.book.best_bid + tc_m.book.best_ask) / 2)
                            if (tc_m and tc_m.book and tc_m.book.best_bid is not None and tc_m.book.best_ask is not None)
                            else None
                        )
                        self.scorecard.on_position_delta(
                            venue=pk[0], instrument_id=pk[1], prev_qty=pq, new_qty=nq, live_mid=lm, now_mono=now_mono
                        )
                self.scorecard.evaluate_markouts(self.contracts, now_mono)
            except Exception as exc:
                print(f"[bg_sync] sync error: {exc}", flush=True)

            cur_total = float(sum(self.bals.values(), Fraction(0)))
            if self.risk.kill_switch_tripped or (self.baseline_total > 0 and cur_total <= float(self.risk.hard_equity_floor)):
                async with self.exec_lock:
                    await asyncio.to_thread(self.router.cancel_all_open_orders, dry_run=(not self.router.is_live_armed))
                self.stop_flag = True
                break

            # 2. Refresh 60s realized vol every 180 seconds across all 5 crypto assets!
            if now_mono - last_vol_ts >= 180.0:
                for sym, cid in (("BTC", "BRTI"), ("ETH", "ETHUSD_RTI"), ("SOL", "SOLUSD_RTI"), ("XRP", "XRPUSD_RTI"), ("DOGE", "DOGEUSD_RTI")):
                    try:
                        v, px = await asyncio.to_thread(compute_blended_cfb_vol, self.kalshi, cid, fallback_sigma=self.live_vols[sym])
                        self.live_vols[sym] = v
                        if px is not None and sym not in self.fresh_spot_mono:
                            self.live_spots[sym] = px
                    except Exception:
                        pass
                    await asyncio.sleep(0.35)
                last_vol_ts = now_mono

            # 2B. Auto-rebalance 35% of Kalshi Shard 2 cash -> Shard 0 at 13:15 UTC (8:15 AM EST) ahead of 8:30 AM Macro & 9:30 AM Equity Open!
            now_utc_dt = datetime.now(timezone.utc)
            utc_hr_now = now_utc_dt.hour + now_utc_dt.minute / 60.0
            if (
                not self._equity_open_rebalanced
                and self.router.is_live_armed
                and 13.25 <= utc_hr_now <= 15.0
            ):
                s2_cash = float(self.router.kalshi_shard_balances.get(2, Fraction(0)))
                s0_cash = float(self.router.kalshi_shard_balances.get(0, Fraction(0)))
                if s2_cash >= 25.0 and s0_cash < 25.0:
                    move_amt = round(min(35.0, s2_cash * 0.35), 2)
                    try:
                        async with self.exec_lock:
                            await asyncio.to_thread(
                                self.router.transfer_kalshi_shard,
                                move_amt,
                                source_shard=2,
                                destination_shard=0,
                                dry_run=False,
                            )
                        self._equity_open_rebalanced = True
                        print(f"[bg_sync] Auto-rebalanced ${move_amt:.2f} Kalshi Shard 2 -> Shard 0 for 8:30 AM macro & US equity open!", flush=True)
                    except Exception as exc:
                        print(f"[bg_sync] shard rebalance err: {exc}", flush=True)

            # 2C. Refresh live SPX/NDX equity index spots every 20s during pre-market macro & cash session (13:15-21:05 UTC)!
            if 13.25 <= utc_hr_now <= 21.10 and self.dashboard_cycle % 2 == 0:
                for eq_sym, y_cash, y_fut in (("SPX", "^GSPC", "ES=F"), ("NDX", "^NDX", "NQ=F")):
                    try:
                        y_s = y_cash if utc_hr_now >= 14.50 else y_fut
                        epx = await asyncio.to_thread(_fetch_yahoo_index_spot, y_s)
                        if epx is not None and epx > 0:
                            self.live_spots[eq_sym] = epx
                            self.fresh_spot_mono[eq_sym] = time.monotonic()
                            self.twap_1s_buffers[eq_sym].append((_now_ms(), epx))
                            self.eval_event.set()
                    except Exception:
                        pass

            # 3. Instant boundary rollover rediscovery (within 5s of ANY contract expiring!) OR every 40s!
            now_ms_bg = _now_ms()
            has_expired_contract = any(c.expiry_ms <= now_ms_bg for c in self.contracts.values())
            if has_expired_contract or (now_mono - last_disc_ts >= 40.0) or not self.contracts:
                try:
                    self.contracts = await asyncio.to_thread(self._discover_contracts_sync)
                    self.eval_event.set()
                except Exception as exc:
                    print(f"[bg_sync] discover error: {exc}", flush=True)
                last_disc_ts = now_mono

            # 4. Wave 19 Surgical Exchange-Reconciled Orphan Sweeper & Dead-Quote Pruner (replaces blunt 40s cancel_all nuke!)
            # Preserves front-of-book queue priority on healthy 5Hz-shielded quotes while guaranteeing ZERO untracked orphans!
            if self.router.is_live_armed:
                # Prune >15s old recently-canceled IDs so orphan_pmus reflects ONLY true exchange orphans!
                self.recently_canceled_pmus = {k: ts for k, ts in self.recently_canceled_pmus.items() if (now_mono - ts) <= 15.0}
                pm_orphans, k_orphans, dead_pm, dead_k = find_orphan_exchange_orders(
                    open_orders=self.open_orders,
                    tracked_pmus_quotes=self.resting_pmus_quotes,
                    tracked_kalshi_quotes=self.resting_range_quotes,
                    contracts=self.contracts,
                    now_mono=now_mono,
                    recently_canceled_pmus=set(self.recently_canceled_pmus),
                )
                if pm_orphans or k_orphans or dead_pm or dead_k:
                    try:
                        async with self.exec_lock:
                            for oid in dead_pm:
                                self.resting_pmus_quotes.pop(oid, None)
                            for oid in dead_k:
                                self.resting_range_quotes.pop(oid, None)
                            for oid, mslug in pm_orphans:
                                self.shield_cancels_by_reason["orphan_pmus"] = self.shield_cancels_by_reason.get("orphan_pmus", 0) + 1
                                try:
                                    await asyncio.to_thread(
                                        self.router.cancel_pmus_order,
                                        oid,
                                        market_slug=mslug,
                                        dry_run=False,
                                    )
                                except Exception:
                                    pass
                            for oid, ex_idx in k_orphans:
                                self.shield_cancels_by_reason["orphan_kalshi"] = self.shield_cancels_by_reason.get("orphan_kalshi", 0) + 1
                                try:
                                    await asyncio.to_thread(
                                        self.router.cancel_kalshi_order,
                                        oid,
                                        exchange_index=ex_idx,
                                        dry_run=False,
                                    )
                                except Exception:
                                    pass
                    except Exception as exc:
                        print(f"[bg_sync] orphan reconcile error: {exc}", flush=True)

            # 5. Refresh live OPRA IBIT + SPY + QQQ 95% ES every 5 minutes (wires equity crash stress into opra_stress!)
            if now_mono - last_opra_ts >= 300.0:
                try:
                    rf = await asyncio.to_thread(self.opt_feed.fetch_fred_yield_apy, "DGS3MO")
                    self.opra_metrics["rf_apy_pct"] = round(float(rf) * 100.0, 2)
                    stress_cands = [1.0]
                    crypto_stress_cands = [1.0]
                    equity_stress_cands = [1.0]
                    ib = await asyncio.to_thread(self.opt_feed.fetch_live_option_es_bound, "IBIT", risk_free_apy=rf)
                    if ib is not None:
                        es_pct = float(ib.bound_rn_100.upper_bound_per_share / ib.spot_price) * 100.0
                        crypto_stress_cands.append(es_pct / 12.0)
                        self.opra_metrics.update({"ibit_spot": round(float(ib.spot_price), 2), "ibit_es95_pct": round(es_pct, 2), "ibit_n_puts": int(ib.quotes_used)})
                    sp = await asyncio.to_thread(self.opt_feed.fetch_live_option_es_bound, "SPY", risk_free_apy=rf)
                    if sp is not None:
                        sp_es = float(sp.bound_rn_100.upper_bound_per_share / sp.spot_price) * 100.0
                        equity_stress_cands.append(sp_es / 3.5)
                        self.opra_metrics.update({"spy_spot": round(float(sp.spot_price), 2), "spy_es95_pct": round(sp_es, 2), "spy_n_puts": int(sp.quotes_used)})
                    qq = await asyncio.to_thread(self.opt_feed.fetch_live_option_es_bound, "QQQ", risk_free_apy=rf)
                    if qq is not None:
                        qq_es = float(qq.bound_rn_100.upper_bound_per_share / qq.spot_price) * 100.0
                        equity_stress_cands.append(qq_es / 4.5)
                        self.opra_metrics.update({"qqq_spot": round(float(qq.spot_price), 2), "qqq_es95_pct": round(qq_es, 2), "qqq_n_puts": int(qq.quotes_used)})
                    self.opra_stress_crypto = round(min(2.5, max(crypto_stress_cands)), 4)
                    self.opra_stress_equity = round(min(2.5, max(equity_stress_cands)), 4)
                    self.opra_stress = max(self.opra_stress_crypto, self.opra_stress_equity)
                except Exception:
                    pass
                last_opra_ts = now_mono

            # 6. Read-only PM_INTL_SIGNAL oracle every 120s (strictly executable=False!)
            if now_mono - last_intl_ts >= 120.0:
                try:
                    mkts = await asyncio.to_thread(self.pm_intl.fetch_active_pm_intl_markets, "Bitcoin", limit=4)
                    self.pm_intl_telemetry["active_markets_watched"] = len(mkts)
                    mids = [m["market_id"] for m in mkts[:4] if m.get("market_id")]
                    if mids:
                        alerts = await asyncio.to_thread(self.pm_intl.poll_new_clarifications, mids)
                        self.pm_intl_telemetry["clarifications_seen"] = int(self.pm_intl_telemetry.get("clarifications_seen", 0)) + len(alerts)
                except Exception:
                    pass
                last_intl_ts = now_mono

            # 7. Write live state JSON + Markdown + equity_history.jsonl for the web dashboard!
            now_iso = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            net_pnl = cur_total - self.baseline_total
            roi_pct = (net_pnl / self.baseline_total * 100.0) if self.baseline_total > 0 else 0.0
            target_10x = self.baseline_total * 10.0
            progress_10x = max(0.0, min(100.0, (cur_total - self.baseline_total) / max(1.0, target_10x - self.baseline_total) * 100.0))

            _append_equity_history(
                {
                    "ts_utc": now_iso,
                    "cycle": self.dashboard_cycle,
                    "total_usd": round(cur_total, 4),
                    "pmus_usd": round(float(self.bals.get(VenueKind.PMUS, Fraction(0))), 4),
                    "kalshi_usd": round(float(self.bals.get(VenueKind.KALSHI, Fraction(0))), 4),
                    "coinbase_usd": round(float(self.bals.get(VenueKind.PERP, Fraction(0))), 4),
                    "btc": round(self.live_spots["BTC"], 2),
                    "eth": round(self.live_spots["ETH"], 2),
                    "sol": round(self.live_spots["SOL"], 2),
                    "vol_btc": round(self.live_vols["BTC"], 4),
                    "orders_accepted": self.orders_accepted,
                    "open_positions": len(self.positions),
                },
                self.hist_file,
            )

            top_preview = [
                {
                    "venue": s.venue.value,
                    "pillar": s.pillar,
                    "tier": s.tier,
                    "instrument_id": s.instrument_id,
                    "description": s.description,
                    "hours_to_expiry": round(s.hours_to_expiry, 3),
                    "capital_usd": s.capital_usd,
                    "velocity_score": round(s.velocity_score, 3),
                }
                for s in self.last_top_signals[:10]
            ]

            open_orders_preview: list[dict[str, Any]] = []
            for o in self.open_orders.get(VenueKind.PMUS, [])[:10]:
                open_orders_preview.append({
                    "venue": "pmus",
                    "instrument_id": str(o.get("marketSlug") or ""),
                    "side": str(o.get("intent") or ""),
                    "price": (o.get("price") or {}).get("value") if isinstance(o.get("price"), dict) else o.get("price"),
                    "qty": o.get("quantity") or o.get("leavesQty"),
                    "order_id": str(o.get("id") or "")[:12],
                })
            for o in self.open_orders.get(VenueKind.KALSHI, [])[:10]:
                open_orders_preview.append({
                    "venue": "kalshi",
                    "instrument_id": str(o.get("ticker") or ""),
                    "side": str(o.get("side") or o.get("action") or ""),
                    "price": o.get("yes_price_dollars") or o.get("price"),
                    "qty": o.get("remaining_count") or o.get("count"),
                    "order_id": str(o.get("order_id") or "")[:12],
                })

            state = {
                "engine": "fast_dual_ws_sniper_v6",
                "started_at_utc": self.started_at_utc,
                "updated_at_utc": now_iso,
                "execution_mode": self.mode.value,
                "live_armed": self.router.is_live_armed,
                "profile": self.profile.value,
                "cycle": self.dashboard_cycle,
                "elapsed_hours": round((time.perf_counter() - self.t_start) / 3600.0, 4),
                "target_hours": self.hours,
                "session_baseline_usd": round(self.baseline_total, 4),
                "starting_total_usd": round(self.starting_total, 4),
                "current_total_usd": round(cur_total, 4),
                "net_pnl_usd": round(net_pnl, 4),
                "roi_pct": round(roi_pct, 3),
                "target_10x_usd": round(target_10x, 2),
                "target_10x_progress_pct": round(progress_10x, 3),
                "hard_reserve_floor_usd": round(float(self.risk.hard_equity_floor), 4),
                "floor_headroom_usd": round(cur_total - float(self.risk.hard_equity_floor), 4),
                "live_balances_usd": {k.value: round(float(v), 4) for k, v in self.bals.items()},
                "venue_rebalance": compute_venue_rebalance_status(
                    self.bals,
                    self.router.free_cash_by_venue,
                    self.router.kalshi_shard_balances,
                    rebalance_arbs_sent=self.rebalance_arbs_sent,
                ),
                "free_cash_usd": {k.value: round(float(v), 4) for k, v in self.router.free_cash_by_venue.items()},
                "kalshi_shard_balances": {str(k): round(float(v), 4) for k, v in self.router.kalshi_shard_balances.items()},
                "live_spots": {k: round(v, 4 if v < 10 else 2) for k, v in self.live_spots.items()},
                "live_vols": {k: round(v, 4) for k, v in self.live_vols.items()},
                "live_kaufman_eff": {
                    sym: (round(eff, 4) if (eff := compute_kaufman_efficiency(self.twap_1s_buffers.get(sym))) is not None else None)
                    for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE")
                },
                "directional_gate_open": {
                    sym: is_directional_regime_allowed(
                        vol=self.live_vols.get(sym, 0.0),
                        kaufman_eff=compute_kaufman_efficiency(self.twap_1s_buffers.get(sym)),
                        asset=sym,
                    )
                    for sym in ("BTC", "ETH", "SOL", "XRP", "DOGE", "SPX", "NDX")
                    if sym in self.live_vols
                },
                "ws_telemetry": {
                    "pid": os.getpid(),
                    "cfb_5hz_ticks": self.ws_ticks_cfb,
                    "cfb_ws_reconnects": self.ws_cfb_reconnects,
                    "cfb_last_downtime_s": round(self.ws_cfb_last_downtime_s, 3),
                    "pmus_book_frames": self.ws_frames_pmus,
                    "kalshi_book_frames": self.ws_frames_kalshi,
                    "hot_eval_runs": self.eval_runs,
                    "last_eval_ms": self.last_eval_ms,
                    "tracked_contracts": len(self.contracts),
                    "shield_cancels": dict(self.shield_cancels_by_reason),
                    "tracked_resting_pmus": len(self.resting_pmus_quotes),
                },
                "opra_tail_stress_mult": round(self.opra_stress, 4),
                "opra_stress_crypto": round(self.opra_stress_crypto, 4),
                "opra_stress_equity": round(self.opra_stress_equity, 4),
                "opra_metrics": self.opra_metrics,
                "portfolio_delta_1pct_usd": self.portfolio_delta_1pct,
                "pillar_scorecard": self.scorecard.snapshot(now_mono),
                "pm_intl_signal": self.pm_intl_telemetry,
                "kalshi_write_enabled": True,
                "kill_switch_tripped": self.risk.kill_switch_tripped,
                "orders_sent": self.orders_sent,
                "orders_accepted": self.orders_accepted,
                "orders_rejected": self.orders_rejected,
                "open_positions": {f"{v.value}:{m}": float(q) for (v, m), q in self.positions.items()},
                "open_orders_count": {
                    "pmus": len(self.open_orders.get(VenueKind.PMUS, [])),
                    "kalshi": max(len(self.open_orders.get(VenueKind.KALSHI, [])), len(self.router._tracked_kalshi_orders)),
                },
                "open_orders_preview": open_orders_preview,
                "candidates_evaluated_last_cycle": len(self.contracts),
                "top_candidates": top_preview,
                "order_log": self.order_log[-80:],
            }
            _write_live_dashboard(state, self.dash_dir)
            # Wave 24 Vector-3 Fast 2.5s Fill-to-Exit Micro-Poll Loop (cuts fill -> tier0_exit_mm latency 10s -> <=2.5s!)
            for _sub in range(3):
                await asyncio.sleep(2.5)
                if self.stop_flag or time.monotonic() >= deadline:
                    break
                try:
                    prev_sub = dict(self.positions)
                    new_pos = await asyncio.to_thread(self.sync_router.fetch_positions)
                    if new_pos != prev_sub:
                        self.positions = new_pos
                        self.position_details = await asyncio.to_thread(self.sync_router.fetch_position_details)
                        now_m2 = time.monotonic()
                        for pk in set(prev_sub) | set(new_pos):
                            pq = float(prev_sub.get(pk, Fraction(0)))
                            nq = float(new_pos.get(pk, Fraction(0)))
                            if abs(nq - pq) >= 0.99:
                                tc_m = self.contracts.get(pk)
                                lm = (
                                    float((tc_m.book.best_bid + tc_m.book.best_ask) / 2)
                                    if (tc_m and tc_m.book and tc_m.book.best_bid is not None and tc_m.book.best_ask is not None)
                                    else None
                                )
                                self.scorecard.on_position_delta(
                                    venue=pk[0], instrument_id=pk[1], prev_qty=pq, new_qty=nq, live_mid=lm, now_mono=now_m2
                                )
                        self.eval_event.set()
                except Exception:
                    pass
            await asyncio.sleep(2.5)

        self.stop_flag = True

    async def run(self) -> None:
        def _on_sig(_s: int, _f: Any) -> None:
            self.stop_flag = True

        try:
            signal.signal(signal.SIGTERM, _on_sig)
            signal.signal(signal.SIGINT, _on_sig)
        except ValueError:
            pass

        try:
            # Wave 30 OS-level single-instance lock: prevent two live engines from EVER running concurrently!
            if self.router.is_live_armed and self.lock_file is not None:
                self._instance_lock_fd = acquire_single_instance_lock(self.lock_file)

            # Initial synchronous balance + contract bootstrap before firing WS tasks
            start_bals = await asyncio.to_thread(self.router.sync_live_balances)
            self.bals = dict(start_bals)
            self.risk.starting_equity_by_venue = dict(start_bals)
            self.starting_total = float(sum(start_bals.values(), Fraction(0)))
            self.baseline_total = (
                float(self.session_baseline_usd)
                if (self.session_baseline_usd is not None and self.session_baseline_usd > 0)
                else self.starting_total
            )
            if self.session_baseline_usd and self.session_baseline_usd > 0 and self.starting_total > 0:
                sc = Fraction(str(round(self.baseline_total, 4))) / sum(start_bals.values(), Fraction(0))
                self.risk.starting_equity_by_venue = {k: v * sc for k, v in start_bals.items()}

            # Seed initial vols & spots across ALL 5 crypto assets (BTC, ETH, SOL, XRP, DOGE)!
            for sym, cid in (("BTC", "BRTI"), ("ETH", "ETHUSD_RTI"), ("SOL", "SOLUSD_RTI"), ("XRP", "XRPUSD_RTI"), ("DOGE", "DOGEUSD_RTI")):
                try:
                    v, px = await asyncio.to_thread(compute_blended_cfb_vol, self.kalshi, cid, fallback_sigma=self.live_vols[sym])
                    self.live_vols[sym] = v
                    if px is not None:
                        self.live_spots[sym] = px
                except Exception:
                    pass
                await asyncio.sleep(0.30)

            # Wave 19 Boot-Time Clean Sweep: cancel ANY stale GTC orders inherited from prior daemon BEFORE starting trading!
            if self.router.is_live_armed:
                try:
                    await asyncio.to_thread(self.router.cancel_all_open_orders, dry_run=False)
                except Exception as exc:
                    print(f"[boot] clean sweep warning: {exc}", flush=True)

            # Seed initial positions BEFORE discovering contracts so ALL held positions are pinned on WS!
            self.positions = await asyncio.to_thread(self.sync_router.fetch_positions)
            self.position_details = await asyncio.to_thread(self.sync_router.fetch_position_details)
            self.event_exposures = await asyncio.to_thread(self.sync_router.fetch_event_exposures)
            self.contracts = await asyncio.to_thread(self._discover_contracts_sync)
            print(
                f"FastDualWSSniper booted ({self.mode.value}/{self.profile.value}): "
                f"equity=${self.starting_total:.2f}, tracking {len(self.contracts)} live contracts across PMUS+Kalshi",
                flush=True,
            )

            tasks = [
                asyncio.create_task(self._cfb_5hz_ws_loop(), name="cfb_5hz_ws"),
                asyncio.create_task(self._kalshi_ws_loop(), name="kalshi_ws"),
                asyncio.create_task(self._pmus_ws_loop(), name="pmus_ws"),
                asyncio.create_task(self._equity_futures_loop(), name="eq_futures"),
                asyncio.create_task(self._hot_eval_loop(), name="hot_eval"),
                asyncio.create_task(self._background_sync_loop(), name="bg_sync"),
            ]
            # Wait until background_sync finishes or stop_flag is triggered
            while not self.stop_flag:
                if any(t.done() for t in tasks if t.get_name() == "bg_sync"):
                    break
                await asyncio.sleep(0.5)
            self.stop_flag = True
            for t in tasks:
                t.cancel()
            await asyncio.gather(*tasks, return_exceptions=True)
        finally:
            if self.router.is_live_armed:
                await asyncio.to_thread(self.router.cancel_all_open_orders, dry_run=False)
            self.router.close()
            self.sync_router.close()
            self.pmus.close()
            self.kalshi.close()
            self.opt_feed.close()
            self.pm_intl.close()
            release_single_instance_lock(self._instance_lock_fd)
            self._instance_lock_fd = None


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 6 Persistent Dual-WS Sub-Second Event-Driven Multi-Venue Sniper.")
    parser.add_argument("--profile", choices=[p.value for p in RiskProfile], default=RiskProfile.MOONSHOT_10X.value)
    parser.add_argument("--live", action="store_true")
    parser.add_argument("--confirm-live-capital", action="store_true")
    parser.add_argument("--hours", type=float, default=8.0)
    parser.add_argument("--session-baseline-usd", type=float, default=0.0)
    args = parser.parse_args()
    engine = FastDualWSSniper(
        profile=RiskProfile(args.profile),
        live=args.live,
        confirm_live_capital=args.confirm_live_capital,
        hours=args.hours,
        session_baseline_usd=(args.session_baseline_usd if args.session_baseline_usd > 0 else None),
    )
    asyncio.run(engine.run())


if __name__ == "__main__":
    main()
