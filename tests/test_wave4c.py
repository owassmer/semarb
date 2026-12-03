"""Wave 4C offline unit tests: live cross-asset OPRA options + FRED yield feed,
persistent multi-session SQLite paper ledger, drawdown accounting, and Gate 1–2 scorecards.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path

import httpx

from semarb.live import (
    CrossAssetMarketDataFeed,
    PersistentPaperLedger,
)


def test_cross_asset_options_and_fred_feed_offline() -> None:
    def handler(request: httpx.Request) -> httpx.Response:
        if "stlouisfed.org" in str(request.url):
            return httpx.Response(
                200,
                json={"observations": [{"date": "2026-12-02", "value": "."}, {"date": "2026-12-01", "value": "4.32"}]},
            )
        if "api.massive.com" in str(request.url):
            return httpx.Response(
                200,
                json={
                    "results": [
                        {"details": {"strike_price": 24, "expiration_date": "2026-12-18"}, "last_quote": {"bid": 0.04, "ask": 0.06}, "underlying_asset": {"price": 31.50}},
                        {"details": {"strike_price": 26, "expiration_date": "2026-12-18"}, "last_quote": {"bid": 0.14, "ask": 0.18}, "underlying_asset": {"price": 31.50}},
                        {"details": {"strike_price": 28, "expiration_date": "2026-12-18"}, "last_quote": {"bid": 0.40, "ask": 0.44}, "underlying_asset": {"price": 31.50}},
                        {"details": {"strike_price": 30, "expiration_date": "2026-12-18"}, "last_quote": {"bid": 1.05, "ask": 1.15}, "underlying_asset": {"price": 31.50}},
                        {"details": {"strike_price": 32, "expiration_date": "2026-12-18"}, "last_quote": {"bid": 2.25, "ask": 2.35}, "underlying_asset": {"price": 31.50}},
                    ]
                },
            )
        return httpx.Response(404)

    client = httpx.Client(transport=httpx.MockTransport(handler))
    feed = CrossAssetMarketDataFeed(fred_key="test-fred", massive_key="test-massive", databento_key="", client=client)
    assert "test-fred" not in repr(feed) and "test-massive" not in repr(feed)

    rf = feed.fetch_fred_yield_apy("DGS3MO")
    assert rf == Fraction(432, 10_000)

    es_rep = feed.fetch_live_option_es_bound("IBIT", risk_free_apy=rf)
    assert es_rep is not None
    assert es_rep.underlying == "IBIT"
    assert es_rep.spot_price == Fraction(63, 2)
    assert es_rep.quotes_used == 5
    # Monotonicity in Radon–Nikodym ceiling lambda_bar: 1.0 < 1.25 < 1.50!
    assert es_rep.bound_rn_100.upper_bound_per_share < es_rep.bound_rn_125.upper_bound_per_share < es_rep.bound_rn_150.upper_bound_per_share
    assert es_rep.bound_rn_100.binding_strike < es_rep.spot_price
    summary = es_rep.to_summary_dict()
    assert summary["risk_free_apy_pct"] == 4.32
    assert 10.0 < summary["es95_bound_rn_100_pct"] < 40.0
    client.close()


def test_persistent_paper_ledger_drawdown_and_gate_graduation(tmp_path: Path) -> None:
    ledger = PersistentPaperLedger(tmp_path / "ledger.sqlite")
    out_dir = tmp_path / "reports"

    ledger.record_option_es({
        "underlying": "IBIT",
        "expiration_date": "2026-12-18",
        "spot_usd": 31.50,
        "risk_free_apy_pct": 4.32,
        "quotes_used": 5,
        "binding_strike_rn_100": 26.0,
        "es95_bound_rn_100_pct": 27.6,
        "es95_bound_rn_125_pct": 30.1,
        "es95_bound_rn_150_pct": 32.7,
        "retrieved_at_utc": "2026-12-03T09:00:00Z",
    })

    # Simulate 25 clean 2-hour sessions (= 50h uptime >= 48h, 75 settled fills >= 50, net +$34, max DD $3.50 < 5%)!
    for idx in range(25):
        pnl = -3.50 if idx == 10 else 1.50
        rep = {
            "target_cluster": f"btc-hr-{idx}",
            "target_expiry_iso": "2026-12-03T10:00:00Z",
            "elapsed_seconds": 7200.0,
            "stream_event_counts": {"kalshi_cfb_ticks": 1000, "pmus_book_updates": 500, "cert_cycles": 200},
            "trading_activity": {"taker_arbs_detected": 1, "passive_fills_count": 2, "perp_hedges_executed": 0},
            "settlement_reconciliation": {
                "status": "reconciled",
                "settled_legs_count": 1,
                "perp_hedge_settled_pnl_usd": 0.0,
                "net_settled_cash_pnl_usd": pnl,
            },
            "graduation_gates": {
                "checks": {
                    "pm_intl_violations": 0,
                    "equity_floor_breaches": 0,
                    "stale_rejections": 0,
                }
            },
        }
        ledger.record_session(rep, started_utc="2026-12-03T09:00:00Z", finished_utc="2026-12-03T11:00:00Z")

    sc = ledger.write_scorecard_files(out_dir)
    assert sc.total_sessions == 25
    assert sc.total_uptime_hours == 50.0
    assert sc.cumulative_net_pnl_usd == 32.5  # 24 * 1.50 - 3.50 = 32.50
    assert sc.max_drawdown_usd == 3.5
    assert sc.gate1_safety_clean is True
    assert sc.gate1_48h_complete is True
    assert sc.gate2_ready is True
    assert (out_dir / "live_paper_scorecard.md").exists()
    assert json.loads((out_dir / "live_paper_scorecard.json").read_text())["gates"]["gate2_positive_paper_alpha"] is True

    # A single crash immediately fails Gate 1 & Gate 2 loudly!
    ledger.record_crash("2026-12-05T00:00:00Z", "2026-12-05T00:00:01Z", "RuntimeError: test")
    sc2 = ledger.compute_scorecard()
    assert sc2.total_crashes == 1
    assert sc2.gate1_safety_clean is False
    assert sc2.gate2_ready is False
    ledger.close()
