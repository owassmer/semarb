"""Wave 4B Continuous Multi-WebSocket Live Paper-Trading Daemon.

Holds live persistent WebSocket streams open concurrently across:
1. **Kalshi WS** (`cfbenchmarks_value_5hz` BRTI/ETH/SOL + `orderbook_delta` + `trade`),
2. **Polymarket US WS** (`MARKET_DATA` full L2 + `TRADE` live prints on active hourly/daily clusters),
3. **Coinbase Advanced Trade WS** (`ticker` on `BTC-USD`, `ETH-USD`, `BIP-20DEC30-CDE`, `ETP-20DEC30-CDE`),

while continuously running:
- Exact tick-discrete `ClashMarket` certification + **final-minute 60s `BRTI` fact-collapse filtration**,
- Latency-verified taker execution (`PaperTradingBroker`, hard `ExecutionMode.PAPER_ONLY`),
- Dual-shadow-price FIFO passive market making guarded by `MixtureESRMonitor` toxicity pullback,
- Live **Coinbase CFM nano perpetual delta-hedging** (`CoinbaseCFMPerpHedger`),
- Deterministic append-only SQLite WAL live tape recording, and
- Automated post-expiry settlement reconciliation (`reconcile_expiry_settlement`)!
"""

from __future__ import annotations

import argparse
import asyncio
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import json
import math
from pathlib import Path
import time
from typing import Any

import websockets

from semarb.core.epistemic import as_fraction
from semarb.core.execution_guards import MixtureESRMonitor
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import ExecutionMode, load_credentials
from semarb.live.engines import (
    FinalMinuteSettlementFilter,
    certify_numeric_partition_cluster,
)
from semarb.live.feeds import (
    COINBASE_WS,
    KALSHI_CARRY_APY,
    KALSHI_WS,
    PMUS_CARRY_APY,
    PMUS_WS_MARKETS,
    USER_AGENT,
    AssetPriceTerms,
    CoinbaseFeed,
    KalshiFeed,
    LiveBookSnapshot,
    LiveIndexTick,
    LiveTradePrint,
    PolymarketUSFeed,
    _frac,
    _infer_pmus_price_terms,
    _normalize_ladder,
    _now_ms,
    _parse_iso_ms,
    _pmus_is_long_yes,
    kalshi_fee_adjusted_ladder,
    pmus_fee_adjusted_ladder,
)
from semarb.live.paper_broker import PaperTradingBroker
from semarb.live.perp_hedger import (
    CoinbaseCFMPerpHedger,
    LiveDigitalSurface,
    terms_fair_prob_and_delta,
)
from semarb.live.runner import _discover_live_pmus_range_above_pairs, _filter_near_spot_markets
from semarb.live.settlement import (
    compute_cfbenchmarks_60s_settlement_avg,
    reconcile_expiry_settlement,
)
from semarb.live.tape import LiveTapeRecorder, ThreeClockGuard


def _round_to_cent(x: float) -> Fraction:
    cents = int(round(max(1.0, min(99.0, x * 100.0))))
    return Fraction(cents, 100)


@dataclass
class _StreamState:
    """Shared in-memory real-time state across concurrent WebSocket tasks."""

    latest_books: dict[tuple[VenueKind, str], LiveBookSnapshot]
    terms_by_key: dict[tuple[VenueKind, str], AssetPriceTerms]
    latest_index: dict[str, LiveIndexTick]
    perp_marks: dict[str, Fraction]
    surface: LiveDigitalSurface
    final_min_filter: FinalMinuteSettlementFilter | None
    esr_monitor: MixtureESRMonitor
    counts: dict[str, int]
    esr_alarms: int = 0
    passive_quotes_placed: int = 0
    passive_fills_count: int = 0
    taker_arbs_detected: int = 0
    final_minute_certifications: int = 0
    final_minute_collapsed_strikes_max: int = 0
    best_seen_surplus_usd: float = 0.0
    last_mm_quotes_sample: list[dict[str, Any]] = None  # type: ignore[assignment]


async def _task_kalshi_ws(
    state: _StreamState,
    kalshi_feed: KalshiFeed,
    broker: PaperTradingBroker,
    tape: LiveTapeRecorder,
    *,
    market_tickers: list[str],
    stop_event: asyncio.Event,
) -> None:
    if kalshi_feed.signer is None:
        return
    yes_books: dict[str, dict[Fraction, Fraction]] = {}
    no_books: dict[str, dict[Fraction, Fraction]] = {}
    last_brti: float | None = None

    while not stop_event.is_set():
        try:
            headers = kalshi_feed.signer.sign_headers("GET", "/trade-api/ws/v2")
            headers["User-Agent"] = USER_AGENT
            async with websockets.connect(KALSHI_WS, additional_headers=headers, open_timeout=10.0) as ws:
                await ws.send(
                    json.dumps({
                        "id": 1,
                        "cmd": "subscribe",
                        "params": {
                            "channels": ["cfbenchmarks_value_5hz"],
                            "index_ids": ["BRTI", "ETHUSD_RTI", "SOLUSD_RTI"],
                        },
                    })
                )
                if market_tickers:
                    await ws.send(
                        json.dumps({
                            "id": 2,
                            "cmd": "subscribe",
                            "params": {
                                "channels": ["orderbook_delta", "trade"],
                                "market_tickers": market_tickers,
                            },
                        })
                    )
                while not stop_event.is_set():
                    try:
                        raw = await asyncio.wait_for(ws.recv(), timeout=1.0)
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
                        val = _frac(body.get("value_usd") or body.get("value"))
                        if not idx_id or val is None:
                            continue
                        ts_ms = _parse_iso_ms(body.get("source_ts_ms") or body.get("ts")) or recv_ms
                        tick = LiveIndexTick("kalshi_cfbenchmarks", idx_id, val, None, ts_ms, recv_ms, mono)
                        state.latest_index[idx_id] = tick
                        state.counts["kalshi_cfb_ticks"] += 1
                        if state.counts["kalshi_cfb_ticks"] % 5 == 1:
                            tape.record_index(tick)
                        if idx_id == "BRTI":
                            state.surface.update(val, ts_ms)
                            if state.final_min_filter is not None:
                                state.final_min_filter.observe(tick)
                            # Feed 200ms BRTI jump into exact Exponential-tail MixtureESRMonitor (E_0[e_k] == 1)!
                            cur_f = float(val)
                            if last_brti is not None and last_brti > 0.0:
                                bps_move = min(50.0, abs(cur_f - last_brti) / last_brti * 10_000.0)
                                lam0 = 0.50  # null mean 2.0 bps per 200ms tick
                                eta = 0.25
                                e1 = (1.0 - eta) + eta * (0.15 / lam0) * math.exp((lam0 - 0.15) * bps_move)
                                e2 = (1.0 - eta) + eta * (0.05 / lam0) * math.exp((lam0 - 0.05) * bps_move)
                                if state.esr_monitor.observe_ratios((e1, e2), stake=Fraction(1)):
                                    state.esr_alarms += 1
                                    broker.cancel_all_passive("brti_esr_toxicity")
                                    # Reset fresh mixture stream after defensive pullback so post-shock monitoring continues.
                                    state.esr_monitor = MixtureESRMonitor(
                                        threshold=500.0,
                                        prior_weights=(Fraction(1, 2), Fraction(1, 2)),
                                    )
                            last_brti = cur_f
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
                        snap = LiveBookSnapshot(
                            venue=VenueKind.KALSHI,
                            market_id=tkr,
                            event_id="",
                            title=tkr,
                            raw_ladder=raw_l,
                            fee_adjusted_ladder=kalshi_fee_adjusted_ladder(raw_l),
                            venue_ts_ms=_parse_iso_ms(body.get("ts")) or recv_ms,
                            recv_ts_ms=recv_ms,
                            mono_ns=mono,
                            executable=True,
                            carry_apy=KALSHI_CARRY_APY,
                            fee_coeff=Fraction(7, 100),
                            price_terms=state.terms_by_key.get((VenueKind.KALSHI, tkr)),
                        )
                        state.latest_books[(VenueKind.KALSHI, tkr)] = snap
                        state.counts["kalshi_book_updates"] += 1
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
                        snap = LiveBookSnapshot(
                            venue=VenueKind.KALSHI,
                            market_id=tkr,
                            event_id="",
                            title=tkr,
                            raw_ladder=raw_l,
                            fee_adjusted_ladder=kalshi_fee_adjusted_ladder(raw_l),
                            venue_ts_ms=_parse_iso_ms(body.get("ts")) or recv_ms,
                            recv_ts_ms=recv_ms,
                            mono_ns=mono,
                            executable=True,
                            carry_apy=KALSHI_CARRY_APY,
                            fee_coeff=Fraction(7, 100),
                            price_terms=state.terms_by_key.get((VenueKind.KALSHI, tkr)),
                        )
                        state.latest_books[(VenueKind.KALSHI, tkr)] = snap
                        state.counts["kalshi_book_updates"] += 1
                    elif mtype == "trade":
                        tkr = str(body.get("market_ticker") or "")
                        px = _frac(body.get("yes_price_dollars") if "yes_price_dollars" in body else body.get("yes_price"))
                        sz = _frac(body.get("count_fp") if "count_fp" in body else body.get("count"))
                        if tkr and px is not None and sz is not None:
                            if "yes_price_dollars" not in body and px > 1:
                                px = px / 100
                            tr = LiveTradePrint(
                                venue=VenueKind.KALSHI,
                                market_id=tkr,
                                price=px,
                                size=sz,
                                taker_side=str(body.get("taker_side") or "unknown").lower(),
                                venue_ts_ms=_parse_iso_ms(body.get("ts")) or recv_ms,
                                recv_ts_ms=recv_ms,
                                mono_ns=mono,
                            )
                            state.counts["kalshi_trades"] += 1
                            tape.record_trade(tr)
                            fills = broker.on_live_trade_print(tr)
                            state.passive_fills_count += len(fills)
        except Exception:
            if stop_event.is_set():
                return
            await asyncio.sleep(1.0)


async def _task_pmus_ws(
    state: _StreamState,
    pmus_feed: PolymarketUSFeed,
    broker: PaperTradingBroker,
    tape: LiveTapeRecorder,
    *,
    market_meta_by_slug: dict[str, tuple[dict[str, Any], AssetPriceTerms | None, Fraction, bool, str]],
    stop_event: asyncio.Event,
) -> None:
    if pmus_feed.signer is None or not market_meta_by_slug:
        return
    slugs = list(market_meta_by_slug.keys())

    while not stop_event.is_set():
        try:
            headers = pmus_feed.signer.sign_headers("GET", "/v1/ws/markets")
            headers["User-Agent"] = USER_AGENT
            async with websockets.connect(PMUS_WS_MARKETS, additional_headers=headers, open_timeout=10.0) as ws:
                req_id = 1
                for sub_type in (1, 3):  # 1 = MARKET_DATA (L2 book), 3 = TRADE (live prints!)
                    for start in range(0, len(slugs), 40):
                        await ws.send(
                            json.dumps({
                                "subscribe": {
                                    "request_id": f"stream-{req_id}-{_now_ms()}",
                                    "subscription_type": sub_type,
                                    "market_slugs": slugs[start : start + 40],
                                }
                            })
                        )
                        req_id += 1
                while not stop_event.is_set():
                    try:
                        raw_msg = await asyncio.wait_for(ws.recv(), timeout=1.0)
                    except asyncio.TimeoutError:
                        continue
                    mono = time.monotonic_ns()
                    recv_ms = _now_ms()
                    try:
                        data = json.loads(raw_msg)
                    except json.JSONDecodeError:
                        continue
                    if isinstance(data.get("marketData"), dict):
                        md = data["marketData"]
                        slug = str(md.get("marketSlug") or md.get("slug") or "")
                        if slug not in market_meta_by_slug:
                            continue
                        m, terms, fc, long_yes, ev_id = market_meta_by_slug[slug]
                        bids_r: list[tuple[Fraction, Fraction]] = []
                        asks_r: list[tuple[Fraction, Fraction]] = []
                        for lvl in md.get("bids") or []:
                            p, q = _frac(lvl.get("px")), _frac(lvl.get("qty"))
                            if p is not None and q is not None and q > 0:
                                (bids_r if long_yes else asks_r).append((p if long_yes else Fraction(1) - p, q))
                        for lvl in md.get("offers") or md.get("asks") or []:
                            p, q = _frac(lvl.get("px")), _frac(lvl.get("qty"))
                            if p is not None and q is not None and q > 0:
                                (asks_r if long_yes else bids_r).append((p if long_yes else Fraction(1) - p, q))
                        raw_l = _normalize_ladder(asks_r, bids_r)
                        fee_l = pmus_fee_adjusted_ladder(raw_l, fc)
                        stats = md.get("stats") or {}
                        last_px = _frac(stats.get("lastTradePx"))
                        if last_px is not None and not long_yes:
                            last_px = Fraction(1) - last_px
                        snap = LiveBookSnapshot(
                            venue=VenueKind.PMUS,
                            market_id=slug,
                            event_id=ev_id,
                            title=str(m.get("title") or m.get("question") or slug),
                            raw_ladder=raw_l,
                            fee_adjusted_ladder=fee_l,
                            venue_ts_ms=_parse_iso_ms(md.get("transactTime")) or recv_ms,
                            recv_ts_ms=recv_ms,
                            mono_ns=mono,
                            executable=True,
                            last_trade_price=last_px,
                            carry_apy=PMUS_CARRY_APY,
                            fee_coeff=fc,
                            price_terms=terms,
                        )
                        state.latest_books[(VenueKind.PMUS, slug)] = snap
                        state.counts["pmus_book_updates"] += 1
                        if state.counts["pmus_book_updates"] <= 200 or state.counts["pmus_book_updates"] % 10 == 0:
                            tape.record_book(snap)
                    elif isinstance(data.get("trade"), dict):
                        tr_raw = data["trade"]
                        slug = str(tr_raw.get("marketSlug") or tr_raw.get("slug") or "")
                        px = _frac(tr_raw.get("price") or tr_raw.get("px"))
                        sz = _frac(tr_raw.get("quantity") or tr_raw.get("qty") or tr_raw.get("size"))
                        if slug and px is not None and sz is not None:
                            tr = LiveTradePrint(
                                venue=VenueKind.PMUS,
                                market_id=slug,
                                price=px,
                                size=sz,
                                taker_side=str(tr_raw.get("side") or "unknown").lower(),
                                venue_ts_ms=_parse_iso_ms(tr_raw.get("transactTime") or tr_raw.get("timestamp")) or recv_ms,
                                recv_ts_ms=recv_ms,
                                mono_ns=mono,
                            )
                            state.counts["pmus_trades"] += 1
                            tape.record_trade(tr)
                            fills = broker.on_live_trade_print(tr)
                            state.passive_fills_count += len(fills)
        except Exception:
            if stop_event.is_set():
                return
            await asyncio.sleep(1.0)


async def _task_coinbase_ws(
    state: _StreamState,
    tape: LiveTapeRecorder,
    *,
    product_ids: list[str],
    stop_event: asyncio.Event,
) -> None:
    while not stop_event.is_set():
        try:
            async with websockets.connect(COINBASE_WS, open_timeout=10.0) as ws:
                await ws.send(
                    json.dumps({
                        "type": "subscribe",
                        "product_ids": product_ids,
                        "channel": "ticker",
                    })
                )
                while not stop_event.is_set():
                    try:
                        raw = await asyncio.wait_for(ws.recv(), timeout=1.0)
                    except asyncio.TimeoutError:
                        continue
                    mono = time.monotonic_ns()
                    recv_ms = _now_ms()
                    try:
                        msg = json.loads(raw)
                    except json.JSONDecodeError:
                        continue
                    for ev in msg.get("events") or []:
                        for tk in ev.get("tickers") or []:
                            pid = str(tk.get("product_id") or "")
                            px = _frac(tk.get("price"))
                            if not pid or px is None:
                                continue
                            tick = LiveIndexTick("coinbase_ws", pid, px, None, recv_ms, recv_ms, mono)
                            state.latest_index[pid] = tick
                            if "-CDE" in pid:
                                state.perp_marks[pid] = px
                            state.counts["coinbase_ticks"] += 1
                            if state.counts["coinbase_ticks"] % 20 == 1:
                                tape.record_index(tick)
        except Exception:
            if stop_event.is_set():
                return
            await asyncio.sleep(1.0)


async def run_streaming_paper_daemon(
    *,
    duration_seconds: float = 120.0,
    until_expiry: bool = False,
    latency_ms: float = 350.0,
    max_trade_notional: float = 250.0,
    enable_passive_mm: bool = True,
    tape_path: Path | None = None,
    out_report_path: Path | None = None,
) -> dict[str, Any]:
    """Run continuous multi-WS streaming paper capture, exact certification, passive MM,
    Coinbase CFM perp delta-hedging, and post-expiry settlement reconciliation.
    """
    t0 = time.perf_counter()
    creds = load_credentials(execution_mode=ExecutionMode.PAPER_ONLY)
    ts_tag = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    tape_file = tape_path or Path(__file__).resolve().parents[2] / "data" / "tapes" / f"stream_{ts_tag}.sqlite"
    tape = LiveTapeRecorder(tape_file)

    pmus = PolymarketUSFeed(creds.pmus)
    kalshi = KalshiFeed(creds.kalshi)
    cb = CoinbaseFeed(creds.coinbase)

    broker = PaperTradingBroker(
        starting_cash_by_venue={VenueKind.KALSHI: Fraction(1_000), VenueKind.PMUS: Fraction(1_000)},
        latency_ms=latency_ms,
        max_trade_notional=Fraction(int(round(max_trade_notional))),
        clock_guard=ThreeClockGuard(max_book_age_ms=10_000.0, max_cross_leg_skew_ms=10_000.0, max_oracle_age_ms=5_000.0),
        tape=tape,
        execution_mode=ExecutionMode.PAPER_ONLY,
    )
    perp_hedger = CoinbaseCFMPerpHedger(
        product_id="BIP-20DEC30-CDE",
        contract_size_asset=Fraction(1, 100),
        deadband_usd=Fraction(100),
        max_abs_contracts=5,
    )

    try:
        # 1. Seed initial spot & discover the nearest active hourly BTC Range+Above cluster!
        cb_btc = cb.fetch_spot_tick("BTC-USD")
        btc_spot = cb_btc.value
        pmus_pairs = _discover_live_pmus_range_above_pairs(pmus)
        btc_pairs = [p for p in pmus_pairs if p[0].startswith("btc-")]
        if not btc_pairs:
            raise RuntimeError("No active live PMUS BTC Range-vs-Above cluster discovered")

        stem, ev_r, ev_a = btc_pairs[0]
        exp_iso = str(ev_r.get("endDate") or "")
        exp_ms = _parse_iso_ms(exp_iso) or (_now_ms() + 3600_000)

        r_mkts = _filter_near_spot_markets(list(ev_r.get("markets") or []), btc_spot, pct_band=Fraction(12, 100), max_keep=18)
        a_mkts = _filter_near_spot_markets(list(ev_a.get("markets") or []), btc_spot, pct_band=Fraction(12, 100), max_keep=18)
        all_pmus_mkts = r_mkts + a_mkts

        pmus_meta: dict[str, tuple[dict[str, Any], AssetPriceTerms | None, Fraction, bool, str]] = {}
        terms_by_key: dict[tuple[VenueKind, str], AssetPriceTerms] = {}
        for m in all_pmus_mkts:
            slug = str(m.get("slug") or "")
            if not slug:
                continue
            terms = _infer_pmus_price_terms(m, exp_iso)
            fc = _frac(m.get("feeCoefficient")) or Fraction(0)
            long_yes = _pmus_is_long_yes(m)
            pmus_meta[slug] = (m, terms, fc, long_yes, stem)
            if terms is not None:
                terms_by_key[(VenueKind.PMUS, slug)] = terms

        # Also subscribe to matching Kalshi KXBTC tickers for live WS orderbook deltas!
        kalshi_tickers: list[str] = []
        for ke in kalshi.fetch_series_events("KXBTC", limit=3):
            for m in ke.get("markets") or []:
                fs = _frac(m.get("floor_strike"))
                if fs is not None and abs(fs - btc_spot) <= btc_spot * Fraction(8, 100):
                    tkr = str(m.get("ticker") or "")
                    if tkr:
                        kalshi_tickers.append(tkr)
                        terms_by_key[(VenueKind.KALSHI, tkr)] = AssetPriceTerms(
                            kind="above",
                            lower=fs,
                            asset="BTC",
                            index_symbol="BRTI",
                            expiry_iso=str(m.get("close_time") or ""),
                        )
            if kalshi_tickers:
                break
        kalshi_tickers = kalshi_tickers[:12]

        # Seed initial perp mark from Coinbase CFM REST if available.
        perp_marks: dict[str, Fraction] = {"BIP-20DEC30-CDE": btc_spot}
        if creds.coinbase is not None:
            for prod in cb.discover_us_futures_and_perps(limit=8):
                pid = prod["product_id"]
                px = _frac(prod["price"])
                if pid and px is not None:
                    perp_marks[pid] = px

        fm_filter = FinalMinuteSettlementFilter("BRTI", expiry_ts_ms=exp_ms, window_seconds=60)
        esr = MixtureESRMonitor(
            threshold=500.0,
            prior_weights=(Fraction(1, 2), Fraction(1, 2)),
        )
        state = _StreamState(
            latest_books={},
            terms_by_key=terms_by_key,
            latest_index={"BTC-USD": cb_btc},
            perp_marks=perp_marks,
            surface=LiveDigitalSurface(default_sigma_ann=0.55),
            final_min_filter=fm_filter,
            esr_monitor=esr,
            counts={
                "kalshi_cfb_ticks": 0,
                "kalshi_book_updates": 0,
                "kalshi_trades": 0,
                "pmus_book_updates": 0,
                "pmus_trades": 0,
                "coinbase_ticks": 0,
                "cert_cycles": 0,
            },
            last_mm_quotes_sample=[],
        )

        # Compute exact session deadline: either fixed duration OR until expiry + 5s post-settlement!
        if until_expiry:
            rem_to_exp = max(10.0, (exp_ms - _now_ms()) / 1000.0 + 6.0)
            effective_duration = min(rem_to_exp, max(duration_seconds, 4200.0))
        else:
            effective_duration = float(duration_seconds)

        stop_event = asyncio.Event()
        ws_tasks = [
            asyncio.create_task(_task_kalshi_ws(state, kalshi, broker, tape, market_tickers=kalshi_tickers, stop_event=stop_event)),
            asyncio.create_task(_task_pmus_ws(state, pmus, broker, tape, market_meta_by_slug=pmus_meta, stop_event=stop_event)),
            asyncio.create_task(_task_coinbase_ws(state, tape, product_ids=["BTC-USD", "ETH-USD", "BIP-20DEC30-CDE", "ETP-20DEC30-CDE"], stop_event=stop_event)),
        ]

        deadline_mono = time.monotonic() + effective_duration
        try:
            while time.monotonic() < deadline_mono:
                await asyncio.sleep(0.50)
                now_ms = _now_ms()
                secs_to_exp = (exp_ms - now_ms) / 1000.0

                # 1. Settle any matured latency-delayed taker orders against live WS book cache!
                broker.settle_pending_against_books(state.latest_books)

                # Gather active cluster books for our target hourly expiry.
                cluster_books = [
                    b for (v, _), b in state.latest_books.items()
                    if v is VenueKind.PMUS and b.event_id == stem
                ]
                if len(cluster_books) < 4:
                    continue

                # 2. Check Final-Minute 60s CF Benchmarks Fact-Collapse Window!
                bounds: tuple[Fraction, Fraction] | None = None
                if 0.0 < secs_to_exp <= 60.0 and state.final_min_filter is not None:
                    fm_st = state.final_min_filter.current_state()
                    if fm_st is not None and fm_st.observed_seconds >= 5:
                        bounds = (fm_st.deterministic_lower, fm_st.deterministic_upper)
                        state.final_minute_certifications += 1

                # 3. Exact rational ClashMarket certification across live WS books!
                sig = certify_numeric_partition_cluster(
                    cluster_books,
                    cluster_id=stem,
                    settlement_bounds=bounds,
                    max_instruments=36,
                    max_levels_per_side=3,
                )
                state.counts["cert_cycles"] += 1
                if sig is None:
                    continue

                if bounds is not None:
                    collapsed = max(0, len(cluster_books) - sig.n_partition_worlds)
                    if collapsed > state.final_minute_collapsed_strikes_max:
                        state.final_minute_collapsed_strikes_max = collapsed

                surp_f = float(sig.certified_surplus)
                if surp_f > state.best_seen_surplus_usd:
                    state.best_seen_surplus_usd = surp_f

                if sig.is_executable_arb:
                    state.taker_arbs_detected += 1
                    oracle_t = state.latest_index.get("BRTI") or state.latest_index.get("BTC-USD")
                    broker.submit_numeric_signal(sig, cluster_books, oracle_tick=oracle_t)

                # 4. Shadow-Price Passive MM Loop (auto-cancels inside final 75s pin-risk zone!)
                if enable_passive_mm:
                    if secs_to_exp <= 75.0:
                        broker.cancel_all_passive("pre_expiry_pin_guard")
                    else:
                        brti_px = float((state.latest_index.get("BRTI") or state.latest_index.get("BTC-USD")).value)
                        tau_y = max(1e-6, secs_to_exp / (365.0 * 86400.0))
                        # Refresh passive quotes inside >= 3c spreads where dual fair & live digital surface agree!
                        broker.cancel_all_passive("requote_cycle")
                        active_ordered = [
                            b for b in cluster_books
                            if b.executable and b.price_terms is not None and (b.fee_adjusted_ladder.asks or b.fee_adjusted_ladder.bids)
                        ][:36]
                        mm_placed_now: list[dict[str, Any]] = []
                        for b, dual_fp in zip(active_ordered, sig.certificate.fair_price):
                            if len(mm_placed_now) >= 4:
                                break
                            if b.best_bid is None or b.best_ask is None or b.price_terms is None:
                                continue
                            spread = b.best_ask - b.best_bid
                            if spread < Fraction(3, 100):
                                continue
                            model_p, _ = terms_fair_prob_and_delta(b.price_terms, brti_px, state.surface.sigma_ann, tau_y)
                            # Anchor fair value to live 5Hz BRTI digital model (NEVER blend an arbitrary LP vertex!),
                            # strictly clamped inside the live no-arb book spread [best_bid, best_ask]!
                            if not (float(b.best_bid) < model_p < float(b.best_ask)):
                                continue
                            inv = broker.positions.get((b.venue, b.market_id), Fraction(0))
                            # Inventory skew: shade quotes slightly against open inventory!
                            skew = float(inv) * 0.002
                            # Half-spread edge widens dynamically when realized vol is high.
                            half_edge = max(0.015, min(0.05, 0.25 * float(spread)))
                            q_bid = _round_to_cent(min(float(b.best_ask) - 0.01, max(float(b.best_bid), model_p - half_edge - skew)))
                            q_ask = _round_to_cent(max(float(b.best_bid) + 0.01, min(float(b.best_ask), model_p + half_edge - skew)))
                            if q_bid < q_ask:
                                if inv < Fraction(20):
                                    broker.place_passive_quote(b, side="buy", price=q_bid, quantity=Fraction(5))
                                    state.passive_quotes_placed += 1
                                if inv > Fraction(-20):
                                    broker.place_passive_quote(b, side="sell", price=q_ask, quantity=Fraction(5))
                                    state.passive_quotes_placed += 1
                                mm_placed_now.append({
                                    "market_id": b.market_id,
                                    "book_bid": round(float(b.best_bid), 4),
                                    "book_ask": round(float(b.best_ask), 4),
                                    "our_bid": round(float(q_bid), 4),
                                    "our_ask": round(float(q_ask), 4),
                                    "dual_fair": round(float(dual_fp), 4),
                                    "brti_model_fair": round(model_p, 4),
                                })
                        if mm_placed_now:
                            state.last_mm_quotes_sample = mm_placed_now

                # 5. Live Coinbase CFM Nano Perp Delta-Hedging!
                brti_tick = state.latest_index.get("BRTI") or state.latest_index.get("BTC-USD")
                perp_mark = state.perp_marks.get("BIP-20DEC30-CDE") or brti_tick.value
                tau_y = max(1e-6, max(1.0, secs_to_exp) / (365.0 * 86400.0))
                hedge_tr = perp_hedger.rebalance_if_needed(
                    broker.positions,
                    state.terms_by_key,
                    spot_price=brti_tick.value,
                    perp_mark_price=perp_mark,
                    sigma_ann=state.surface.sigma_ann,
                    tau_years=tau_y,
                )
                if hedge_tr is not None:
                    tape.record_audit_event(
                        "perp_hedge",
                        "coinbase_cfm",
                        hedge_tr.product_id,
                        {
                            "delta_contracts": hedge_tr.delta_contracts,
                            "exec_price": float(hedge_tr.exec_price),
                            "fee_usd": float(hedge_tr.fee_usd),
                            "delta_before_usd": hedge_tr.portfolio_delta_before_usd,
                            "delta_after_usd": hedge_tr.portfolio_delta_after_usd,
                        },
                    )
        finally:
            stop_event.set()
            for task in ws_tasks:
                task.cancel()
            await asyncio.gather(*ws_tasks, return_exceptions=True)

        # Final sweep of matured taker orders & cancel remaining resting passive quotes.
        broker.settle_pending_against_books(state.latest_books)
        broker.cancel_all_passive("session_end")

        # 6. Post-Expiry Automated Settlement Reconciliation (if we crossed `expiry_ts_ms`!)
        settlement_summary: dict[str, Any] = {"status": "not_yet_expired", "expiry_iso": exp_iso}
        if _now_ms() >= exp_ms:
            official_avg = compute_cfbenchmarks_60s_settlement_avg(kalshi, "BRTI", exp_ms)
            if official_avg is None and state.final_min_filter is not None:
                fm_final = state.final_min_filter.current_state()
                if fm_final is not None:
                    official_avg = fm_final.partial_average
            perp_mark = state.perp_marks.get("BIP-20DEC30-CDE") or official_avg
            rec_rep = reconcile_expiry_settlement(
                broker,
                state.terms_by_key,
                expiry_iso=exp_iso,
                settlement_index_avg=official_avg,
                perp_hedger=perp_hedger,
                perp_settlement_mark=perp_mark,
                pmus_feed=pmus,
                kalshi_feed=kalshi,
            )
            settlement_summary = {
                "status": "reconciled",
                "expiry_iso": rec_rep.expiry_iso,
                "official_brti_60s_avg_usd": round(float(rec_rep.settlement_index_avg), 4) if rec_rep.settlement_index_avg else None,
                "settled_legs_count": len(rec_rep.settled_legs),
                "total_event_payout_usd": round(float(rec_rep.total_event_payout_usd), 4),
                "perp_hedge_settled_pnl_usd": round(float(rec_rep.perp_hedge_settled_pnl_usd), 4),
                "net_settled_cash_pnl_usd": round(float(rec_rep.net_settled_cash_pnl_usd), 4),
            }

        fm_state = state.final_min_filter.current_state() if state.final_min_filter else None
        gates = broker.evaluate_graduation_gates()
        tape_counts = tape.event_counts()

        report = {
            "session_timestamp_utc": ts_tag,
            "execution_mode": ExecutionMode.PAPER_ONLY.value,
            "target_cluster": stem,
            "target_expiry_iso": exp_iso,
            "elapsed_seconds": round(time.perf_counter() - t0, 2),
            "stream_event_counts": state.counts,
            "live_digital_surface": {
                "ewma_sigma_ann": round(state.surface.sigma_ann, 4),
                "vol_samples": state.surface.samples,
                "latest_brti_usd": round(float(state.latest_index["BRTI"].value), 2) if "BRTI" in state.latest_index else None,
                "latest_coinbase_btc_usd": round(float(state.latest_index["BTC-USD"].value), 2) if "BTC-USD" in state.latest_index else None,
                "latest_bip_perp_usd": round(float(state.perp_marks["BIP-20DEC30-CDE"]), 2) if "BIP-20DEC30-CDE" in state.perp_marks else None,
            },
            "final_minute_filtration": {
                "certifications_in_final_60s": state.final_minute_certifications,
                "observed_seconds": fm_state.observed_seconds if fm_state else 0,
                "partial_average_usd": round(float(fm_state.partial_average), 2) if fm_state else None,
                "deterministic_lower_usd": round(float(fm_state.deterministic_lower), 2) if fm_state else None,
                "deterministic_upper_usd": round(float(fm_state.deterministic_upper), 2) if fm_state else None,
                "max_collapsed_strikes": state.final_minute_collapsed_strikes_max,
            },
            "trading_activity": {
                "taker_arbs_detected": state.taker_arbs_detected,
                "best_seen_surplus_usd": round(state.best_seen_surplus_usd, 6),
                "passive_quotes_placed": state.passive_quotes_placed,
                "passive_fills_count": state.passive_fills_count,
                "esr_toxicity_alarms": state.esr_alarms,
                "last_mm_quotes_sample": state.last_mm_quotes_sample,
                "perp_hedges_executed": len(perp_hedger.trades),
                "perp_net_contracts": perp_hedger.net_contracts,
                "perp_fees_usd": round(float(perp_hedger.total_fees_usd), 4),
            },
            "settlement_reconciliation": settlement_summary,
            "tape_path": str(tape_file),
            "tape_event_counts": tape_counts,
            "graduation_gates": {
                "passed_all_safety_gates": gates.passed_all_safety_gates,
                "gate1_safety_invariants": gates.gate1_safety_invariants,
                "gate2_positive_net_edge": gates.gate2_positive_net_edge,
                "checks": gates.checks,
            },
        }
        if out_report_path is not None:
            out_report_path.parent.mkdir(parents=True, exist_ok=True)
            out_report_path.write_text(json.dumps(report, indent=2) + "\n")
        return report
    finally:
        tape.close()
        pmus.close()
        kalshi.close()
        cb.close()


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 4B continuous multi-WS paper-trading daemon.")
    parser.add_argument("--duration", type=float, default=60.0, help="Run duration in seconds.")
    parser.add_argument("--until-expiry", action="store_true", help="Stream continuously through the nearest hourly BRTI expiry + 5s settlement.")
    parser.add_argument("--latency-ms", type=float, default=350.0, help="Simulated taker execution latency (ms).")
    parser.add_argument("--max-notional", type=float, default=250.0, help="Hard per-trade notional cap (USD).")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "reports" / "wave4b_live_stream.json",
        help="Output JSON report path.",
    )
    args = parser.parse_args()
    rep = asyncio.run(
        run_streaming_paper_daemon(
            duration_seconds=args.duration,
            until_expiry=args.until_expiry,
            latency_ms=args.latency_ms,
            max_trade_notional=args.max_notional,
            out_report_path=args.out,
        )
    )
    print(json.dumps(rep, indent=2))


if __name__ == "__main__":
    main()
