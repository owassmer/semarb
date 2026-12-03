"""Wave 4A Live Multi-Venue Paper-Trading Runner & Burn-In CLI.

Orchestrates real-time authenticated read-only market data across:
- **Kalshi** (RSA-PSS/Ed25519 REST + WS `orderbook_delta` + **CF Benchmarks 5Hz** `BRTI`/`ETHUSD_RTI`/`SOLUSD_RTI`),
- **Polymarket US** (Ed25519 WS batch L2 snapshots for live `Range` + `Above` clusters),
- **Coinbase Advanced / CFM** (CDP Ed25519 JWT spot + US nano perps),
- **Polymarket International** (`executable=False` read-only signal).

Runs exact rational finite-depth certification (`certify_numeric_partition_cluster` +
`certify_live_calendar_ladder`), enforces 3-clock freshness + latency-delayed taker
verification (`PaperTradingBroker`), records an append-only deterministic SQLite WAL
tape, and emits a complete Graduation Gate Scorecard JSON.
"""

from __future__ import annotations

import argparse
import asyncio
from datetime import datetime, timezone
from fractions import Fraction
import json
from pathlib import Path
import time
from typing import Any

from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import ExecutionMode, load_credentials
from semarb.live.engines import (
    FinalMinuteSettlementFilter,
    certify_live_calendar_ladder,
    certify_numeric_partition_cluster,
)
from semarb.live.feeds import (
    CoinbaseFeed,
    KalshiFeed,
    LiveBookSnapshot,
    LiveIndexTick,
    PolymarketIntlSignalFeed,
    PolymarketUSFeed,
    _infer_pmus_price_terms,
)
from semarb.live.paper_broker import PaperTradingBroker
from semarb.live.tape import LiveTapeRecorder, ThreeClockGuard


def _filter_near_spot_markets(
    markets: list[dict[str, Any]],
    spot: Fraction,
    *,
    pct_band: Fraction = Fraction(15, 100),
    max_keep: int = 28,
) -> list[dict[str, Any]]:
    lo_cut = spot * (Fraction(1) - pct_band)
    hi_cut = spot * (Fraction(1) + pct_band)
    scored: list[tuple[Fraction, dict[str, Any]]] = []
    for m in markets:
        if m.get("closed") is True or m.get("active") is False:
            continue
        terms = _infer_pmus_price_terms(m)
        if terms is None:
            continue
        ref = terms.lower if terms.lower is not None else terms.upper
        if terms.lower is not None and terms.upper is not None:
            ref = (terms.lower + terms.upper) / 2
        if ref is None:
            continue
        if lo_cut <= ref <= hi_cut:
            scored.append((abs(ref - spot), m))
    scored.sort(key=lambda kv: kv[0])
    return [m for _, m in scored[:max_keep]]


def _discover_live_pmus_range_above_pairs(pmus: PolymarketUSFeed) -> list[tuple[str, dict[str, Any], dict[str, Any]]]:
    """Discover active same-expiry PMUS `Range` + `Above` event pairs on BTC/ETH."""
    by_slug: dict[str, dict[str, Any]] = {}
    for q in ("Bitcoin price", "Ethereum price"):
        try:
            for ev in pmus.search_events(q, limit=12):
                slug = str(ev.get("slug") or "")
                if slug:
                    by_slug[slug] = ev
        except Exception:
            continue

    pairs: list[tuple[str, dict[str, Any], dict[str, Any]]] = []
    for slug, ev_r in by_slug.items():
        if "-range-" in slug:
            partner = slug.replace("-range-", "-above-", 1)
            ev_a = by_slug.get(partner)
            if ev_a is not None:
                stem = slug.replace("-range-", "-{range|above}-", 1)
                pairs.append((stem, ev_r, ev_a))
    # Prioritize daily/hourly pairs (shortest expiry & highest cross-venue overlap with Kalshi!).
    pairs.sort(key=lambda t: (str(t[1].get("endDate") or "9999"), t[0]))
    return pairs


async def run_live_paper_session(
    *,
    rounds: int = 3,
    latency_ms: float = 350.0,
    max_trade_notional: float = 250.0,
    tape_path: Path | None = None,
    out_report_path: Path | None = None,
) -> dict[str, Any]:
    """Run an end-to-end live authenticated read-only burn-in & latency-penalized paper session."""
    t_start = time.perf_counter()
    creds = load_credentials(execution_mode=ExecutionMode.PAPER_ONLY)

    ts_tag = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    tape_file = tape_path or Path(__file__).resolve().parents[2] / "data" / "tapes" / f"live_paper_{ts_tag}.sqlite"
    tape = LiveTapeRecorder(tape_file)

    pmus = PolymarketUSFeed(creds.pmus)
    kalshi = KalshiFeed(creds.kalshi)
    cb = CoinbaseFeed(creds.coinbase)
    pm_intl = PolymarketIntlSignalFeed()

    broker = PaperTradingBroker(
        starting_cash_by_venue={
            VenueKind.KALSHI: Fraction(1_000),
            VenueKind.PMUS: Fraction(1_000),
        },
        latency_ms=latency_ms,
        max_trade_notional=Fraction(int(round(max_trade_notional))),
        clock_guard=ThreeClockGuard(max_book_age_ms=8000.0, max_cross_leg_skew_ms=6000.0, max_oracle_age_ms=8000.0),
        tape=tape,
        execution_mode=ExecutionMode.PAPER_ONLY,
    )

    try:
        # 1. Live authentication & CF Benchmarks 5Hz + Coinbase spot/perp verification.
        auth_status = {
            "pmus": pmus.verify_auth() if creds.pmus else {"ok": False, "reason": "no_key"},
            "kalshi": kalshi.verify_auth() if creds.kalshi else {"ok": False, "reason": "no_key"},
            "coinbase_cdp": cb.verify_auth() if creds.coinbase else {"ok": False, "reason": "no_key"},
        }

        cfb_ticks: list[LiveIndexTick] = []
        if creds.kalshi is not None:
            async for ev in kalshi.stream_ws(
                cf_index_ids=("BRTI", "ETHUSD_RTI", "SOLUSD_RTI"),
                use_5hz=True,
                duration_seconds=2.5,
            ):
                if isinstance(ev, LiveIndexTick):
                    cfb_ticks.append(ev)
                    tape.record_index(ev)
                    if len(cfb_ticks) >= 12:
                        break

        latest_index: dict[str, LiveIndexTick] = {t.index_id: t for t in cfb_ticks}
        cb_btc = cb.fetch_spot_tick("BTC-USD")
        tape.record_index(cb_btc)
        cb_eth = cb.fetch_spot_tick("ETH-USD")
        tape.record_index(cb_eth)
        cfm_products = cb.discover_us_futures_and_perps(limit=8) if creds.coinbase else []

        btc_spot = latest_index["BRTI"].value if "BRTI" in latest_index else cb_btc.value
        eth_spot = latest_index["ETHUSD_RTI"].value if "ETHUSD_RTI" in latest_index else cb_eth.value

        # 2. Discover live PMUS Range-vs-Above pairs + matching Kalshi KXBTC event!
        pmus_pairs = _discover_live_pmus_range_above_pairs(pmus)
        kalshi_btc_events = kalshi.fetch_series_events("KXBTC", limit=5)

        # Match Kalshi KXBTC event with same close_time as any PMUS BTC cluster (exact same BRTI expiry!).
        kalshi_by_expiry: dict[str, tuple[str, list[dict[str, Any]]]] = {}
        for ke in kalshi_btc_events:
            mkts = ke.get("markets") or []
            if not mkts:
                continue
            close_iso = str(mkts[0].get("close_time") or "")[:16]
            if close_iso:
                kalshi_by_expiry[close_iso] = (str(ke.get("event_ticker") or ""), mkts)

        round_summaries: list[dict[str, Any]] = []
        target_pairs = pmus_pairs[:2]  # Run live certification across top 2 active clusters per round!

        for r_idx in range(rounds):
            r_start = time.perf_counter()
            cluster_results: list[dict[str, Any]] = []
            for stem, ev_r, ev_a in target_pairs:
                is_eth = stem.startswith("eth-")
                spot_ref = eth_spot if is_eth else btc_spot
                idx_sym = "ETHUSD_RTI" if is_eth else "BRTI"
                exp_iso = str(ev_r.get("endDate") or "")
                r_mkts = _filter_near_spot_markets(list(ev_r.get("markets") or []), spot_ref, max_keep=18)
                a_mkts = _filter_near_spot_markets(list(ev_a.get("markets") or []), spot_ref, max_keep=18)
                all_pmus_mkts = r_mkts + a_mkts

                # Fetch ALL PMUS L2 books in ONE authenticated WS round trip!
                pmus_books = await pmus.fetch_ws_book_snapshots(
                    all_pmus_mkts,
                    event_id=stem,
                    event_expiry=exp_iso,
                    timeout_seconds=3.0,
                )

                # Attach matching-expiry Kalshi KXBTC legs if expiry aligns to the minute!
                kalshi_books: list[LiveBookSnapshot] = []
                exp_key = exp_iso[:16]
                if not is_eth and exp_key in kalshi_by_expiry:
                    k_ev_id, k_mkts = kalshi_by_expiry[exp_key]
                    k_near = [
                        m for m in k_mkts
                        if m.get("floor_strike") is not None
                        and abs(Fraction(str(m["floor_strike"])) - spot_ref) <= spot_ref * Fraction(15, 100)
                    ][:16]
                    k_meta = {str(m["ticker"]): {**m, "event_ticker": k_ev_id} for m in k_near if m.get("ticker")}
                    if k_meta:
                        kalshi_books = kalshi.fetch_batch_orderbooks(list(k_meta.keys()), market_meta=k_meta)

                combined_books = pmus_books + kalshi_books
                for b in combined_books:
                    tape.record_book(b)

                sig = certify_numeric_partition_cluster(combined_books, cluster_id=stem, max_instruments=48, max_levels_per_side=4)
                # Extract top passive MM spread opportunities straddling the exact dual fair price p* in P_N!
                mm_opps: list[dict[str, Any]] = []
                if sig is not None:
                    active_books = [
                        b for b in combined_books
                        if b.executable and b.venue is not VenueKind.PM_INTL_SIGNAL and b.price_terms is not None
                        and (b.fee_adjusted_ladder.asks or b.fee_adjusted_ladder.bids)
                    ][:48]
                    for b, fp in zip(active_books, sig.certificate.fair_price):
                        if b.best_bid is not None and b.best_ask is not None:
                            sp = b.best_ask - b.best_bid
                            if sp >= Fraction(2, 100) and b.best_bid <= fp <= b.best_ask:
                                mm_opps.append({
                                    "venue": b.venue.value,
                                    "market_id": b.market_id,
                                    "bid": round(float(b.best_bid), 4),
                                    "ask": round(float(b.best_ask), 4),
                                    "spread_cents": round(float(sp) * 100.0, 2),
                                    "dual_fair_price": round(float(fp), 4),
                                })
                    mm_opps.sort(key=lambda x: -x["spread_cents"])

                sig_rec: dict[str, Any] = {
                    "cluster_id": stem,
                    "expiry_iso": exp_iso,
                    "pmus_books_fetched": len(pmus_books),
                    "kalshi_matched_books": len(kalshi_books),
                    "n_partition_worlds": sig.n_partition_worlds if sig else 0,
                    "certified_surplus_usd": round(float(sig.certified_surplus), 6) if sig else 0.0,
                    "solve_ms": round(sig.solve_ms, 3) if sig else 0.0,
                    "n_active_legs": len(sig.legs) if sig else 0,
                    "passive_mm_opportunities_count": len(mm_opps),
                    "top_passive_mm_quotes": mm_opps[:3],
                }

                if sig is not None and sig.is_executable_arb:
                    oracle_t = latest_index.get(idx_sym) or cb_btc
                    sub = broker.submit_numeric_signal(sig, combined_books, oracle_tick=oracle_t)
                    if hasattr(sub, "scheduled_exec_mono_ns"):
                        # Honest latency verification: sleep `latency_ms`, re-fetch LIVE surviving books, then execute!
                        await asyncio.sleep(latency_ms / 1000.0)
                        surviving_map: dict[tuple[VenueKind, str], LiveBookSnapshot] = {}
                        pmus_re = await pmus.fetch_ws_book_snapshots(all_pmus_mkts, event_id=stem, event_expiry=exp_iso, timeout_seconds=2.5)
                        for b in pmus_re:
                            tape.record_book(b)
                            surviving_map[(b.venue, b.market_id)] = b
                        if kalshi_books:
                            k_re = kalshi.fetch_batch_orderbooks([b.market_id for b in kalshi_books])
                            for b in k_re:
                                tape.record_book(b)
                                surviving_map[(b.venue, b.market_id)] = b
                        recs = broker.settle_pending_against_books(surviving_map)
                        if recs:
                            sig_rec["paper_execution"] = {
                                "status": recs[0].status,
                                "realized_surplus_usd": round(float(recs[0].realized_surplus), 6),
                                "unwind_loss_usd": round(float(recs[0].unwind_loss), 6),
                                "scale_filled": round(float(recs[0].scale_filled), 4),
                                "latency_ms": round(recs[0].latency_ms, 2),
                            }
                cluster_results.append(sig_rec)

            round_summaries.append({
                "round": r_idx + 1,
                "elapsed_s": round(time.perf_counter() - r_start, 3),
                "clusters": cluster_results,
            })

        # 3. Live Kalshi staggered-deadline calendar check on active multi-expiry series (KX10YRRATEEVENT / KXFED / KXBTC).
        calendar_check: dict[str, Any] = {"status": "no_multi_expiry_strike_overlap"}
        for cal_series in ("KX10YRRATEEVENT", "KX2YRRATEEVENT", "KXBTC"):
            cal_evs = kalshi_btc_events if cal_series == "KXBTC" else kalshi.fetch_series_events(cal_series, limit=8)
            if len(cal_evs) < 2:
                continue
            strike_buckets: dict[str, list[tuple[str, dict[str, Any]]]] = {}
            for ke in cal_evs:
                for m in ke.get("markets") or []:
                    if str(m.get("strike_type") or "") in ("greater", "greater_or_equal") and m.get("floor_strike") is not None:
                        sk = str(m["floor_strike"])
                        strike_buckets.setdefault(sk, []).append((str(m.get("close_time") or ""), m))
            best_sk = None
            best_list: list[tuple[str, dict[str, Any]]] = []
            for sk, items in strike_buckets.items():
                uniq = sorted({c: m for c, m in items}.items(), key=lambda kv: kv[0])
                if len(uniq) >= 2 and len(uniq) > len(best_list):
                    best_sk, best_list = sk, uniq[:6]
            if best_sk is not None and len(best_list) >= 2:
                now_dt = datetime.now(timezone.utc)
                k_meta = {str(m["ticker"]): m for _, m in best_list}
                cal_books = kalshi.fetch_batch_orderbooks(list(k_meta.keys()), market_meta=k_meta)
                for b in cal_books:
                    tape.record_book(b)
                if len(cal_books) >= 2:
                    exp_days = []
                    for b in cal_books:
                        ct = str(b.metadata.get("close_time") or "")
                        try:
                            dt = datetime.fromisoformat(ct.replace("Z", "+00:00"))
                            d = max(Fraction(1, 24), Fraction(max(3600, int((dt - now_dt).total_seconds())), 86400))
                        except Exception:
                            d = Fraction(1)
                        exp_days.append(d)
                    cal_sig = certify_live_calendar_ladder(cal_books, exp_days, series_id=f"{cal_series}_strike_{best_sk}")
                    if cal_sig is not None:
                        calendar_check = {
                            "status": "certified",
                            "series_id": cal_sig.series_id,
                            "expiries_count": len(cal_books),
                            "funded_npv_usd": round(float(cal_sig.funded_npv), 6),
                            "dual_npv_usd": round(float(cal_sig.dual_npv), 6),
                            "exact_zero_gap": cal_sig.funded_npv == cal_sig.dual_npv,
                            "solve_ms": round(cal_sig.solve_ms, 3),
                        }
                        break

        # 4. Final-minute CF Benchmarks filtration sanity demo on live captured BRTI ticks!
        brti_ticks = [t for t in cfb_ticks if t.index_id == "BRTI"]
        fm_demo: dict[str, Any] = {"captured_5hz_ticks": len(cfb_ticks)}
        if brti_ticks:
            t_last_ms = brti_ticks[-1].venue_ts_ms or brti_ticks[-1].recv_ts_ms
            fm = FinalMinuteSettlementFilter("BRTI", expiry_ts_ms=t_last_ms + 10_000, window_seconds=60)
            st = None
            for idx_k, tk in enumerate(brti_ticks):
                # Map live captured BRTI ticks onto seconds [45..50] to demonstrate exact envelope shrinkage.
                synthetic_ts = (t_last_ms + 10_000) - (15 - idx_k) * 1000
                st = fm.observe(
                    LiveIndexTick(
                        source=tk.source,
                        index_id=tk.index_id,
                        value=tk.value,
                        trailing_60s_avg=tk.trailing_60s_avg,
                        venue_ts_ms=synthetic_ts,
                        recv_ts_ms=tk.recv_ts_ms,
                        mono_ns=tk.mono_ns,
                    )
                )
            if st is not None:
                fm_demo.update({
                    "latest_brti_usd": round(float(st.latest_tick), 2),
                    "coinbase_btc_usd": round(float(cb_btc.value), 2),
                    "brti_vs_coinbase_bps": round(float((st.latest_tick - cb_btc.value) / cb_btc.value) * 10_000.0, 2),
                    "window_lower_usd": round(float(st.deterministic_lower), 2),
                    "window_upper_usd": round(float(st.deterministic_upper), 2),
                })

        gates = broker.evaluate_graduation_gates()
        tape_counts = tape.event_counts()

        report = {
            "session_timestamp_utc": ts_tag,
            "execution_mode": ExecutionMode.PAPER_ONLY.value,
            "total_elapsed_s": round(time.perf_counter() - t_start, 3),
            "credentials_summary": creds.summary(),
            "live_auth_checks": auth_status,
            "coinbase_cfm_us_perps_sample": cfm_products[:4],
            "cfbenchmarks_5hz_live": fm_demo,
            "discovered_pmus_range_above_pairs": [p[0] for p in pmus_pairs[:6]],
            "rounds": round_summaries,
            "kalshi_calendar_check": calendar_check,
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
        pm_intl.close()


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 4A live multi-venue paper-trading burn-in runner.")
    parser.add_argument("--rounds", type=int, default=2, help="Number of live multi-venue scan rounds.")
    parser.add_argument("--latency-ms", type=float, default=350.0, help="Simulated taker execution latency (ms).")
    parser.add_argument("--max-notional", type=float, default=250.0, help="Hard per-trade notional cap (USD).")
    parser.add_argument(
        "--out",
        type=Path,
        default=Path(__file__).resolve().parents[2] / "reports" / "wave4a_live_burnin.json",
        help="Output JSON session report path.",
    )
    args = parser.parse_args()
    rep = asyncio.run(
        run_live_paper_session(
            rounds=args.rounds,
            latency_ms=args.latency_ms,
            max_trade_notional=args.max_notional,
            out_report_path=args.out,
        )
    )
    print(json.dumps(rep, indent=2))


if __name__ == "__main__":
    main()
