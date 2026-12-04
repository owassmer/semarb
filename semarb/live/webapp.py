"""SemArb Live Institutional Web App Dashboard (Pure Stdlib, Zero External Dependencies).

Serves a real-time dark-mode trading console on `http://127.0.0.1:8765`:
  - `GET /`                — Live auto-refreshing institutional dashboard UI
  - `GET /api/state`       — Merged JSON telemetry (`live_trading_state.json`, `equity_history.jsonl`, scorecard)
  - `GET /api/health`      — Lightweight liveness probe
  - `POST /api/cancel-all` — Confirmed emergency cancel-all across live venues (NEVER creates orders!)
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
from fractions import Fraction
from http import HTTPStatus
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
from pathlib import Path
from typing import Any
from urllib.parse import urlparse

from semarb.live.auth import ExecutionMode, load_credentials
from semarb.live.universal_executor import LIVE_ARM_TOKEN, UniversalExecutionEngine


def _read_json_safe(path: Path) -> dict[str, Any]:
    try:
        if path.exists():
            return json.loads(path.read_text(encoding="utf-8"))
    except Exception:
        pass
    return {}


def _read_jsonl_tail(path: Path, limit: int = 400) -> list[dict[str, Any]]:
    if not path.exists():
        return []
    out: list[dict[str, Any]] = []
    try:
        lines = path.read_text(encoding="utf-8").splitlines()
        for raw in lines[-limit:]:
            raw = raw.strip()
            if not raw:
                continue
            try:
                obj = json.loads(raw)
                if isinstance(obj, dict):
                    out.append(obj)
            except Exception:
                continue
    except Exception:
        return []
    return out


def build_dashboard_payload(
    *,
    reports_dir: Path,
    data_dir: Path,
) -> dict[str, Any]:
    """Assemble live dashboard JSON payload from disk artifacts safely."""
    now_dt = datetime.now(timezone.utc)
    live_state = _read_json_safe(reports_dir / "live_trading_state.json")
    history = _read_jsonl_tail(data_dir / "equity_history.jsonl", limit=500)
    windows = _read_jsonl_tail(data_dir / "window_analyses.jsonl", limit=60)
    synthesis: dict[str, Any] = {}
    scorecard = _read_json_safe(reports_dir / "live_paper_scorecard.json")
    universal_executor_state = _read_json_safe(data_dir / "universal_executor_state.json")

    age_seconds: float | None = None
    upd = live_state.get("updated_at_utc") or universal_executor_state.get("updated_at_utc")
    if isinstance(upd, str) and upd:
        try:
            dt = datetime.fromisoformat(upd.replace("Z", "+00:00"))
            age_seconds = round(max(0.0, (now_dt - dt).total_seconds()), 1)
        except Exception:
            age_seconds = None

    return {
        "server_time_utc": now_dt.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "age_seconds": age_seconds,
        "daemon_healthy": (age_seconds is not None and age_seconds <= 120.0),
        "live_state": live_state,
        "equity_history": history,
        "window_analyses": windows,
        "window_synthesis": synthesis,
        "paper_scorecard": scorecard,
        "universal_executor_state": universal_executor_state,
    }


def execute_emergency_cancel_all() -> dict[str, Any]:
    """Cancel all open resting orders across PMUS and Kalshi via UniversalExecutionEngine."""
    creds = load_credentials(execution_mode=ExecutionMode.LIVE_ARMED)
    engine = UniversalExecutionEngine(
        creds=creds,
        execution_mode=ExecutionMode.LIVE_ARMED,
        arm_token=LIVE_ARM_TOKEN,
    )
    try:
        return engine.cancel_all_open_orders(dry_run=False)
    finally:
        engine.close()


DASHBOARD_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>SEMARB // Live Multi-Venue Quant Terminal</title>
<style>
  :root {
    --bg-0: #070a10;
    --bg-1: #0d121c;
    --bg-2: #121926;
    --bg-3: #182234;
    --border: rgba(148, 163, 184, 0.14);
    --border-hi: rgba(99, 102, 241, 0.42);
    --text-0: #f8fafc;
    --text-1: #cbd5e1;
    --text-2: #64748b;
    --green: #10b981;
    --green-soft: rgba(16, 185, 129, 0.14);
    --red: #f43f5e;
    --red-soft: rgba(244, 63, 94, 0.14);
    --amber: #f59e0b;
    --amber-soft: rgba(245, 158, 11, 0.14);
    --blue: #38bdf8;
    --blue-soft: rgba(56, 189, 248, 0.14);
    --violet: #a855f7;
    --violet-soft: rgba(168, 85, 247, 0.16);
    --mono: ui-monospace, "SFMono-Regular", Menlo, Monaco, Consolas, monospace;
    --sans: -apple-system, BlinkMacSystemFont, "Inter", "Segoe UI", Roboto, sans-serif;
  }
  * { box-sizing: border-box; margin: 0; padding: 0; }
  body {
    background: radial-gradient(circle at 12% 0%, #101930 0%, var(--bg-0) 45%, #05070c 100%);
    color: var(--text-0);
    font-family: var(--sans);
    min-height: 100vh;
    line-height: 1.45;
    -webkit-font-smoothing: antialiased;
  }
  .shell {
    max-width: 1520px;
    margin: 0 auto;
    padding: 18px 22px 42px;
  }

  /* Header Bar */
  .topbar {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 12px;
    padding: 14px 18px;
    background: rgba(13, 18, 28, 0.85);
    backdrop-filter: blur(12px);
    border: 1px solid var(--border);
    border-radius: 14px;
    margin-bottom: 18px;
  }
  .brand {
    display: flex;
    align-items: center;
    gap: 12px;
  }
  .logo-mark {
    width: 34px;
    height: 34px;
    border-radius: 9px;
    background: linear-gradient(135deg, #10b981 0%, #38bdf8 52%, #a855f7 100%);
    display: grid;
    place-items: center;
    font-weight: 800;
    font-family: var(--mono);
    font-size: 14px;
    color: #04070d;
    box-shadow: 0 0 22px rgba(56, 189, 248, 0.25);
  }
  .brand h1 {
    font-size: 16px;
    font-weight: 700;
    letter-spacing: 0.04em;
  }
  .brand small {
    display: block;
    font-size: 11px;
    color: var(--text-2);
    letter-spacing: 0.03em;
  }
  .topbar-right {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    gap: 10px;
  }
  .pill {
    display: inline-flex;
    align-items: center;
    gap: 7px;
    padding: 5px 11px;
    border-radius: 999px;
    font-size: 11px;
    font-weight: 600;
    font-family: var(--mono);
    letter-spacing: 0.04em;
    border: 1px solid var(--border);
    background: var(--bg-2);
    color: var(--text-1);
  }
  .pill.live { background: var(--green-soft); border-color: rgba(16, 185, 129, 0.45); color: #34d399; }
  .pill.paper { background: var(--amber-soft); border-color: rgba(245, 158, 11, 0.45); color: #fbbf24; }
  .pill.danger { background: var(--red-soft); border-color: rgba(244, 63, 94, 0.5); color: #fb7185; }
  .pill.violet { background: var(--violet-soft); border-color: rgba(168, 85, 247, 0.45); color: #d8b4fe; }
  .pill.blue { background: var(--blue-soft); border-color: rgba(56, 189, 248, 0.4); color: #7dd3fc; }
  .dot {
    width: 8px; height: 8px; border-radius: 50%; background: var(--green);
    box-shadow: 0 0 10px var(--green);
    animation: pulse 1.8s infinite;
  }
  .dot.stale { background: var(--amber); box-shadow: 0 0 8px var(--amber); animation: none; }
  .dot.dead { background: var(--red); box-shadow: 0 0 8px var(--red); animation: none; }
  @keyframes pulse {
    0%, 100% { opacity: 1; transform: scale(1); }
    50% { opacity: 0.4; transform: scale(0.82); }
  }
  .btn-kill {
    background: rgba(244, 63, 94, 0.12);
    color: #fda4af;
    border: 1px solid rgba(244, 63, 94, 0.45);
    padding: 6px 12px;
    border-radius: 9px;
    font-size: 11px;
    font-weight: 700;
    font-family: var(--mono);
    cursor: pointer;
    transition: all 0.15s ease;
  }
  .btn-kill:hover { background: rgba(244, 63, 94, 0.25); color: #fff; border-color: var(--red); }

  /* KPI Strip */
  .kpi-grid {
    display: grid;
    grid-template-columns: repeat(5, minmax(0, 1fr));
    gap: 14px;
    margin-bottom: 18px;
  }
  @media (max-width: 1180px) { .kpi-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
  @media (max-width: 640px)  { .kpi-grid { grid-template-columns: 1fr; } }
  .card {
    background: linear-gradient(180deg, rgba(18, 25, 38, 0.92), rgba(11, 16, 26, 0.94));
    border: 1px solid var(--border);
    border-radius: 14px;
    padding: 16px 18px;
    position: relative;
    overflow: hidden;
  }
  .card-title {
    font-size: 11px;
    text-transform: uppercase;
    letter-spacing: 0.09em;
    color: var(--text-2);
    font-weight: 600;
    display: flex;
    align-items: center;
    justify-content: space-between;
    margin-bottom: 8px;
  }
  .kpi-val {
    font-family: var(--mono);
    font-size: 28px;
    font-weight: 800;
    letter-spacing: -0.02em;
    font-variant-numeric: tabular-nums;
  }
  .kpi-sub {
    margin-top: 6px;
    font-size: 12px;
    color: var(--text-1);
    font-family: var(--mono);
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
  }
  .pos { color: #34d399; }
  .neg { color: #fb7185; }
  .muted { color: var(--text-2); }
  .bar-track {
    width: 100%;
    height: 6px;
    border-radius: 999px;
    background: rgba(148, 163, 184, 0.14);
    margin-top: 10px;
    overflow: hidden;
  }
  .bar-fill {
    height: 100%;
    border-radius: 999px;
    transition: width 0.45s ease;
  }

  /* Main 2-col layout */
  .main-grid {
    display: grid;
    grid-template-columns: minmax(0, 1.85fr) minmax(0, 1fr);
    gap: 16px;
    margin-bottom: 16px;
  }
  @media (max-width: 1060px) { .main-grid { grid-template-columns: 1fr; } }

  /* Chart */
  .chart-header {
    display: flex;
    flex-wrap: wrap;
    align-items: center;
    justify-content: space-between;
    gap: 10px;
    margin-bottom: 10px;
  }
  .tab-group {
    display: inline-flex;
    background: var(--bg-0);
    border: 1px solid var(--border);
    border-radius: 9px;
    padding: 3px;
    gap: 2px;
  }
  .tab-btn {
    background: transparent;
    border: none;
    color: var(--text-2);
    font-family: var(--mono);
    font-size: 11px;
    font-weight: 600;
    padding: 4px 10px;
    border-radius: 6px;
    cursor: pointer;
  }
  .tab-btn.active {
    background: var(--bg-3);
    color: var(--text-0);
  }
  .chart-wrap {
    position: relative;
    width: 100%;
    height: 280px;
  }
  .chart-wrap svg {
    width: 100%;
    height: 100%;
    display: block;
  }
  .tooltip {
    position: absolute;
    pointer-events: none;
    background: rgba(7, 10, 16, 0.96);
    border: 1px solid var(--border-hi);
    border-radius: 10px;
    padding: 8px 11px;
    font-family: var(--mono);
    font-size: 11px;
    color: var(--text-0);
    box-shadow: 0 12px 28px rgba(0, 0, 0, 0.55);
    display: none;
    z-index: 10;
    white-space: nowrap;
  }

  /* Venue stack */
  .venue-stack {
    display: grid;
    gap: 10px;
  }
  .venue-row {
    background: rgba(15, 22, 35, 0.72);
    border: 1px solid var(--border);
    border-radius: 11px;
    padding: 12px 14px;
  }
  .venue-top {
    display: flex;
    align-items: center;
    justify-content: space-between;
    gap: 8px;
  }
  .venue-name {
    font-weight: 700;
    font-size: 13px;
    display: flex;
    align-items: center;
    gap: 8px;
  }
  .venue-bal {
    font-family: var(--mono);
    font-size: 17px;
    font-weight: 800;
  }
  .venue-meta {
    margin-top: 6px;
    font-size: 11px;
    font-family: var(--mono);
    color: var(--text-2);
    display: flex;
    flex-wrap: wrap;
    gap: 8px;
    justify-content: space-between;
  }

  /* Market Intelligence Strip */
  .market-grid {
    display: grid;
    grid-template-columns: repeat(4, minmax(0, 1fr));
    gap: 14px;
    margin-bottom: 16px;
  }
  @media (max-width: 1060px) { .market-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
  @media (max-width: 600px)  { .market-grid { grid-template-columns: 1fr; } }
  .spot-price {
    font-family: var(--mono);
    font-size: 22px;
    font-weight: 800;
  }
  .vol-badge {
    font-family: var(--mono);
    font-size: 11px;
    padding: 2px 7px;
    border-radius: 6px;
    font-weight: 700;
  }

  /* Lower 2-col Tables */
  .lower-grid {
    display: grid;
    grid-template-columns: minmax(0, 1.3fr) minmax(0, 1fr);
    gap: 16px;
    margin-bottom: 16px;
  }
  @media (max-width: 1060px) { .lower-grid { grid-template-columns: 1fr; } }

  table {
    width: 100%;
    border-collapse: collapse;
    font-size: 12px;
  }
  th {
    text-align: left;
    font-size: 10px;
    text-transform: uppercase;
    letter-spacing: 0.08em;
    color: var(--text-2);
    font-weight: 600;
    padding: 8px 8px;
    border-bottom: 1px solid var(--border);
  }
  td {
    padding: 8px 8px;
    border-bottom: 1px solid rgba(148, 163, 184, 0.07);
    font-family: var(--mono);
    font-size: 11.5px;
    color: var(--text-1);
    vertical-align: top;
  }
  tr:hover td { background: rgba(56, 189, 248, 0.04); }
  .scroll-box {
    max-height: 310px;
    overflow-y: auto;
  }
  .badge {
    display: inline-block;
    padding: 2px 7px;
    border-radius: 5px;
    font-size: 10px;
    font-weight: 700;
    font-family: var(--mono);
    letter-spacing: 0.03em;
  }
  .b-pmus   { background: rgba(56, 189, 248, 0.15); color: #7dd3fc; }
  .b-kalshi { background: rgba(16, 185, 129, 0.16); color: #6ee7b7; }
  .b-perp   { background: rgba(168, 85, 247, 0.16); color: #d8b4fe; }
  .b-ok     { background: rgba(16, 185, 129, 0.18); color: #34d399; }
  .b-warn   { background: rgba(245, 158, 11, 0.18); color: #fbbf24; }
  .b-err    { background: rgba(244, 63, 94, 0.18); color: #fb7185; }
  .b-pillar { background: rgba(99, 102, 241, 0.16); color: #a5b4fc; }
  .empty-note {
    padding: 22px 10px;
    text-align: center;
    color: var(--text-2);
    font-family: var(--mono);
    font-size: 12px;
  }
  .toast {
    position: fixed;
    bottom: 20px;
    right: 22px;
    background: rgba(13, 18, 28, 0.96);
    border: 1px solid var(--border-hi);
    padding: 10px 15px;
    border-radius: 10px;
    font-family: var(--mono);
    font-size: 12px;
    display: none;
    z-index: 100;
    box-shadow: 0 10px 30px rgba(0,0,0,0.5);
  }
</style>
</head>
<body>
<div class="shell">
  <!-- TOP BAR -->
  <header class="topbar">
    <div class="brand">
      <div class="logo-mark">SA</div>
      <div>
        <h1>SEMARB // LIVE MULTI-VENUE QUANT TERMINAL</h1>
        <small>Unified 10-Initiative Semantic + Structural Arbitrage &amp; Realized-Vol Engine</small>
      </div>
    </div>
    <div class="topbar-right">
      <span id="pill-mode" class="pill live"><span id="dot-health" class="dot"></span><span id="txt-mode">CONNECTING...</span></span>
      <span id="pill-profile" class="pill violet">PROFILE: --</span>
      <span id="pill-sync" class="pill">SYNC: --</span>
      <button class="btn-kill" onclick="emergencyCancelAll()">EMERGENCY CANCEL-ALL</button>
    </div>
  </header>

  <!-- HERO KPI STRIP -->
  <section class="kpi-grid">
    <div class="card">
      <div class="card-title"><span>Aggregate Live Equity</span><span id="kpi-mult" class="pill blue">1.000×</span></div>
      <div id="kpi-equity" class="kpi-val">$--.--</div>
      <div class="kpi-sub">
        <span id="kpi-pnl">+$0.00 (+0.00%)</span>
        <span id="kpi-base" class="muted">Base $--</span>
      </div>
    </div>
    <div class="card">
      <div class="card-title"><span>10× Moonshot Target</span><span id="kpi-10x-pct" class="muted">0.0%</span></div>
      <div id="kpi-10x-val" class="kpi-val">$--.--</div>
      <div class="bar-track"><div id="bar-10x" class="bar-fill" style="width:0%;background:linear-gradient(90deg,#38bdf8,#a855f7)"></div></div>
      <div class="kpi-sub"><span class="muted">8h Compounding Goal</span><span id="kpi-rem">$-- to go</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>Hard 25% Reserve Floor</span><span id="kpi-ks" class="badge b-ok">ARMED</span></div>
      <div id="kpi-floor" class="kpi-val">$--.--</div>
      <div class="bar-track"><div id="bar-floor" class="bar-fill" style="width:100%;background:linear-gradient(90deg,#10b981,#34d399)"></div></div>
      <div class="kpi-sub"><span id="kpi-headroom" class="pos">+$-- headroom</span><span class="muted">Auto-halt guard</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>Mission Clock &amp; Scanner</span><span id="kpi-cycle" class="muted">Cycle #0</span></div>
      <div id="kpi-clock" class="kpi-val">0.00h <span style="font-size:15px;color:var(--text-2)">/ 8.0h</span></div>
      <div class="bar-track"><div id="bar-time" class="bar-fill" style="width:0%;background:linear-gradient(90deg,#38bdf8,#10b981)"></div></div>
      <div class="kpi-sub"><span id="kpi-cands">0 opportunities</span><span id="kpi-updated" class="muted">--:--:--Z</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>Execution Telemetry</span><span id="kpi-acc-rate" class="muted">--%</span></div>
      <div id="kpi-orders" class="kpi-val">0 <span style="font-size:15px;color:var(--text-2)">fills/ok</span></div>
      <div class="kpi-sub">
        <span id="kpi-sent-rej" class="muted">Sent 0 · Rej 0</span>
        <span id="kpi-open-cnt" class="pos">0 pos · 0 rest</span>
      </div>
    </div>
  </section>

  <!-- MAIN CHART + VENUES -->
  <section class="main-grid">
    <div class="card">
      <div class="chart-header">
        <div>
          <div class="card-title" style="margin-bottom:2px">Live Equity Curve</div>
          <div id="chart-meta" style="font-family:var(--mono);font-size:11px;color:var(--text-2)">Waiting for time-series history...</div>
        </div>
        <div class="tab-group">
          <button class="tab-btn active" onclick="setSeries('total_usd', this)">TOTAL</button>
          <button class="tab-btn" onclick="setSeries('pmus_usd', this)">PMUS</button>
          <button class="tab-btn" onclick="setSeries('kalshi_usd', this)">KALSHI</button>
        </div>
      </div>
      <div class="chart-wrap" id="chart-wrap">
        <svg id="equity-svg" viewBox="0 0 860 280" preserveAspectRatio="none"></svg>
        <div id="chart-tooltip" class="tooltip"></div>
      </div>
    </div>

    <div class="card">
      <div class="card-title"><span>Multi-Venue Capital &amp; Shards</span><span class="muted">LIVE SYNC</span></div>
      <div class="venue-stack">
        <div class="venue-row">
          <div class="venue-top">
            <div class="venue-name"><span class="badge b-pmus">PMUS</span> Polymarket US</div>
            <div id="v-pmus-bal" class="venue-bal">$--.--</div>
          </div>
          <div class="venue-meta">
            <span>Ed25519 Live · 5m/15m/1h Crypto</span>
            <span id="v-pmus-ord">0 resting</span>
          </div>
        </div>
        <div class="venue-row">
          <div class="venue-top">
            <div class="venue-name"><span class="badge b-kalshi">KALSHI</span> Kalshi V2</div>
            <div id="v-kalshi-bal" class="venue-bal">$--.--</div>
          </div>
          <div class="venue-meta">
            <span id="v-kalshi-shards">S0: $-- · S2 Crypto: $--</span>
            <span id="v-kalshi-ord">0 resting</span>
          </div>
        </div>
        <div class="venue-row">
          <div class="venue-top">
            <div class="venue-name"><span class="badge b-perp">COINBASE</span> Coinbase CDP</div>
            <div id="v-cb-bal" class="venue-bal">$--.--</div>
          </div>
          <div class="venue-meta">
            <span>Hard Reserve Floor Anchor</span>
            <span class="pos">INTACT · 0 CHURN</span>
          </div>
        </div>
        <div class="venue-row">
          <div class="venue-top">
            <div class="venue-name"><span class="badge b-warn">PM_INTL</span> Signal Oracle</div>
            <span class="badge b-err">executable=False</span>
          </div>
          <div class="venue-meta">
            <span id="v-intl-meta">Read-Only Lead-Lag + Governance Watch</span>
            <span id="v-intl-clar">0 alerts</span>
          </div>
        </div>
      </div>
    </div>
  </section>

  <!-- LIVE CF BENCHMARKS 5HZ + WAVE 3B OPRA TAIL RISK -->
  <section class="market-grid">
    <div class="card">
      <div class="card-title"><span>BTC · CFB BRTI 5Hz</span><span id="vol-btc-badge" class="vol-badge b-pillar">vol --</span></div>
      <div id="spot-btc" class="spot-price">$--,---.--</div>
      <div class="bar-track"><div id="bar-vol-btc" class="bar-fill" style="width:0%;background:linear-gradient(90deg,#38bdf8,#a855f7)"></div></div>
      <div class="kpi-sub"><span class="muted">15m/60m Realized Vol</span><span id="vol-btc-regime">--</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>ETH · CFB ETHUSD_RTI</span><span id="vol-eth-badge" class="vol-badge b-pillar">vol --</span></div>
      <div id="spot-eth" class="spot-price">$-,---.--</div>
      <div class="bar-track"><div id="bar-vol-eth" class="bar-fill" style="width:0%;background:linear-gradient(90deg,#10b981,#38bdf8)"></div></div>
      <div class="kpi-sub"><span class="muted">15m/60m Realized Vol</span><span id="vol-eth-regime">--</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>SOL · CFB SOLUSD_RTI</span><span id="vol-sol-badge" class="vol-badge b-pillar">vol --</span></div>
      <div id="spot-sol" class="spot-price">$--.--</div>
      <div class="bar-track"><div id="bar-vol-sol" class="bar-fill" style="width:0%;background:linear-gradient(90deg,#f59e0b,#a855f7)"></div></div>
      <div class="kpi-sub"><span class="muted">15m/60m Realized Vol</span><span id="vol-sol-regime">--</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>Wave 3B OPRA 95% ES</span><span id="opra-stress" class="vol-badge b-ok">1.00×</span></div>
      <div id="opra-ibit" class="spot-price" style="font-size:18px">IBIT ES: --% · SPY: --%</div>
      <div class="kpi-sub" style="margin-top:12px">
        <span id="opra-rf" class="muted">FRED DGS3MO: --%</span>
        <span id="opra-puts" class="muted">-- puts</span>
      </div>
    </div>
  </section>

  <!-- SCANNER RADAR + POSITIONS/ORDERS -->
  <section class="lower-grid">
    <div class="card">
      <div class="card-title"><span>Live Scanner Radar (Top Velocity-Ranked Opportunities)</span><span id="radar-count" class="muted">0 active</span></div>
      <div class="scroll-box">
        <table>
          <thead><tr><th>Venue</th><th>Pillar</th><th>Market</th><th>Exp</th><th>Cap</th><th>Vel</th><th>Signal</th></tr></thead>
          <tbody id="tbl-radar"><tr><td colspan="7" class="empty-note">Loading scanner telemetry...</td></tr></tbody>
        </table>
      </div>
    </div>
    <div class="card">
      <div class="card-title"><span>Open Positions &amp; Resting Quotes</span><span id="pos-summary" class="muted">Live Sync</span></div>
      <div class="scroll-box">
        <table>
          <thead><tr><th>Type</th><th>Venue</th><th>Instrument</th><th>Side / Qty</th><th>Price</th></tr></thead>
          <tbody id="tbl-pos"><tr><td colspan="5" class="empty-note">No open positions or resting quotes.</td></tr></tbody>
        </table>
      </div>
    </div>
  </section>

  <!-- 10-MIN ISOLATED MICRO-REGIME JOURNAL & META-SYNTHESIS -->
  <section class="card" style="margin-bottom:16px">
    <div class="card-title">
      <span>10-Minute Isolated Micro-Regime Journal &amp; Cross-Window Synthesis</span>
      <span id="synth-meta" class="muted">0 windows archived</span>
    </div>
    <div class="scroll-box" style="max-height:240px">
      <table>
        <thead><tr><th>Win#</th><th>Span (UTC)</th><th>Δ Equity</th><th>BTC Ret / Eff</th><th>Regime / Slot</th><th>Acc/Sent</th><th>Isolated Pattern &amp; Action</th></tr></thead>
        <tbody id="tbl-windows"><tr><td colspan="7" class="empty-note">First 10-minute isolated window will populate at the next wakeup.</td></tr></tbody>
      </table>
    </div>
  </section>

  <!-- STAGE 3 UNIVERSAL EXECUTOR & CASH-RECONCILED SCOREBOARD -->
  <section class="card" style="margin-bottom:16px">
    <div class="card-title">
      <span>Stage 3 Universal Executor · Rule 5.3(n) Guard &amp; Cash-Reconciled Scoreboard</span>
      <span id="uex-mode" class="badge b-pmus">PAPER_ONLY</span>
    </div>
    <div id="uex-summary" style="display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:10px;margin-bottom:12px;font-family:var(--mono);font-size:12px">
      <div class="venue-row"><div class="muted">Realized Net P&amp;L</div><div id="uex-realized" class="venue-bal">$0.00</div></div>
      <div class="venue-row"><div class="muted">Open Locked Floor / BP</div><div id="uex-locked" class="venue-bal">$0.00 / $0.00</div></div>
      <div class="venue-row"><div class="muted">Rebates · Cash Drift</div><div id="uex-recon" class="venue-bal">$0.00 · $0.00</div></div>
      <div class="venue-row"><div class="muted">Rule 5.3(n) Active / Blocked</div><div id="uex-53n" class="venue-bal">0 / 0</div></div>
    </div>
    <div class="scroll-box" style="max-height:220px">
      <table>
        <thead><tr><th>Policy</th><th>Family</th><th>Status</th><th>Floor ($)</th><th>Fees ($)</th><th>BP ($)</th><th>Note</th></tr></thead>
        <tbody id="tbl-uex"><tr><td colspan="7" class="empty-note">Waiting for data/universal_executor_state.json...</td></tr></tbody>
      </table>
    </div>
  </section>

  <!-- EXECUTION AUDIT TAPE -->
  <section class="card">
    <div class="chart-header">
      <div class="card-title" style="margin-bottom:0">Live Execution &amp; Risk Audit Tape</div>
      <div class="tab-group">
        <button class="tab-btn active" onclick="setLogFilter('all', this)">ALL</button>
        <button class="tab-btn" onclick="setLogFilter('accepted', this)">ACCEPTED</button>
        <button class="tab-btn" onclick="setLogFilter('pmus', this)">PMUS</button>
        <button class="tab-btn" onclick="setLogFilter('kalshi', this)">KALSHI</button>
      </div>
    </div>
    <div class="scroll-box" style="max-height:360px">
      <table>
        <thead><tr><th>UTC</th><th>Venue</th><th>Pillar</th><th>Instrument</th><th>Status</th><th>Details / Error</th></tr></thead>
        <tbody id="tbl-log"><tr><td colspan="6" class="empty-note">Waiting for order events...</td></tr></tbody>
      </table>
    </div>
  </section>
</div>

<div id="toast" class="toast"></div>

<script>
let CURRENT_SERIES = 'total_usd';
let LOG_FILTER = 'all';
let LAST_PAYLOAD = null;

const $ = (id) => document.getElementById(id);
const fmtUsd = (v) => (v == null || isNaN(v)) ? '$--.--' : '$' + Number(v).toLocaleString('en-US', {minimumFractionDigits: 2, maximumFractionDigits: 2});
const esc = (s) => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));

function showToast(msg) {
  const t = $('toast');
  t.textContent = msg;
  t.style.display = 'block';
  setTimeout(() => { t.style.display = 'none'; }, 4200);
}

function setSeries(key, btn) {
  CURRENT_SERIES = key;
  btn.parentElement.querySelectorAll('.tab-btn').forEach(b => b.classList.remove('active'));
  btn.classList.add('active');
  if (LAST_PAYLOAD) renderChart(LAST_PAYLOAD);
}

function setLogFilter(mode, btn) {
  LOG_FILTER = mode;
  btn.parentElement.querySelectorAll('.tab-btn').forEach(b => b.classList.remove('active'));
  btn.classList.add('active');
  if (LAST_PAYLOAD) renderLog(LAST_PAYLOAD.live_state || {});
}

function venueBadge(v) {
  const lv = String(v || '').toLowerCase();
  if (lv === 'pmus') return '<span class="badge b-pmus">PMUS</span>';
  if (lv === 'kalshi') return '<span class="badge b-kalshi">KALSHI</span>';
  return '<span class="badge b-perp">' + esc(lv.toUpperCase()) + '</span>';
}

function statusBadge(st) {
  const s = String(st || '');
  if (s === 'live_submitted' || s === 'dry_run_validated') return '<span class="badge b-ok">' + esc(s) + '</span>';
  if (s.startsWith('rejected_risk')) return '<span class="badge b-warn">' + esc(s.replace('rejected_risk:', 'risk:')) + '</span>';
  return '<span class="badge b-err">' + esc(s) + '</span>';
}

function volRegime(v) {
  if (v >= 2.0) return ['STORM VOL', 'b-err'];
  if (v >= 1.1) return ['ELEVATED', 'b-warn'];
  return ['NORMAL', 'b-ok'];
}

function renderChart(payload) {
  const svg = $('equity-svg');
  const hist = payload.equity_history || [];
  const st = payload.live_state || {};
  const W = 860, H = 280, padL = 62, padR = 18, padT = 18, padB = 30;
  if (!hist.length) {
    svg.innerHTML = `<text x="430" y="140" text-anchor="middle" fill="#64748b" font-family="monospace" font-size="13">Collecting live equity history...</text>`;
    return;
  }
  const vals = hist.map(p => Number(p[CURRENT_SERIES] ?? p.total_usd ?? 0));
  const baseVal = CURRENT_SERIES === 'total_usd' ? Number(st.session_baseline_usd || vals[0]) : vals[0];
  let yMin = Math.min(...vals, baseVal);
  let yMax = Math.max(...vals, baseVal);
  const span = Math.max(0.5, yMax - yMin);
  yMin -= span * 0.16;
  yMax += span * 0.18;

  const plotW = W - padL - padR;
  const plotH = H - padT - padB;
  const xAt = (i) => padL + (hist.length === 1 ? plotW * 0.5 : (i / (hist.length - 1)) * plotW);
  const yAt = (v) => padT + (1 - (v - yMin) / (yMax - yMin)) * plotH;

  const isUp = vals[vals.length - 1] >= baseVal;
  const strokeColor = CURRENT_SERIES === 'pmus_usd' ? '#38bdf8' : CURRENT_SERIES === 'kalshi_usd' ? '#a855f7' : (isUp ? '#10b981' : '#f43f5e');

  const pts = hist.map((p, i) => [xAt(i), yAt(vals[i])]);
  const linePath = pts.map((pt, i) => (i === 0 ? 'M' : 'L') + pt[0].toFixed(1) + ',' + pt[1].toFixed(1)).join(' ');
  const areaPath = linePath + ` L${pts[pts.length - 1][0].toFixed(1)},${(padT + plotH).toFixed(1)} L${pts[0][0].toFixed(1)},${(padT + plotH).toFixed(1)} Z`;

  let gridHtml = '';
  for (let g = 0; g <= 4; g++) {
    const gv = yMin + (g / 4) * (yMax - yMin);
    const gy = yAt(gv);
    gridHtml += `<line x1="${padL}" y1="${gy.toFixed(1)}" x2="${W - padR}" y2="${gy.toFixed(1)}" stroke="rgba(148,163,184,0.10)" stroke-dasharray="3,4"/>`;
    gridHtml += `<text x="${padL - 8}" y="${(gy + 4).toFixed(1)}" text-anchor="end" fill="#64748b" font-family="monospace" font-size="10.5">$${gv.toFixed(2)}</text>`;
  }

  const baseY = yAt(baseVal);
  const firstTs = (hist[0].ts_utc || '').slice(11, 19);
  const midTs = (hist[Math.floor(hist.length / 2)].ts_utc || '').slice(11, 19);
  const lastTs = (hist[hist.length - 1].ts_utc || '').slice(11, 19);
  const lastPt = pts[pts.length - 1];

  svg.innerHTML = `
    <defs>
      <linearGradient id="eqGrad" x1="0" y1="0" x2="0" y2="1">
        <stop offset="0%" stop-color="${strokeColor}" stop-opacity="0.34"/>
        <stop offset="100%" stop-color="${strokeColor}" stop-opacity="0.0"/>
      </linearGradient>
    </defs>
    ${gridHtml}
    <line x1="${padL}" y1="${baseY.toFixed(1)}" x2="${W - padR}" y2="${baseY.toFixed(1)}" stroke="rgba(245,158,11,0.55)" stroke-dasharray="5,5" stroke-width="1.2"/>
    <text x="${W - padR - 4}" y="${(baseY - 5).toFixed(1)}" text-anchor="end" fill="#fbbf24" font-family="monospace" font-size="10">BASE $${baseVal.toFixed(2)}</text>
    <path d="${areaPath}" fill="url(#eqGrad)"/>
    <path d="${linePath}" fill="none" stroke="${strokeColor}" stroke-width="2.4" stroke-linejoin="round" stroke-linecap="round"/>
    <circle cx="${lastPt[0].toFixed(1)}" cy="${lastPt[1].toFixed(1)}" r="4.5" fill="${strokeColor}" stroke="#070a10" stroke-width="2"/>
    <text x="${padL}" y="${H - 8}" fill="#64748b" font-family="monospace" font-size="10">${esc(firstTs)}Z</text>
    <text x="${(padL + plotW / 2).toFixed(1)}" y="${H - 8}" text-anchor="middle" fill="#64748b" font-family="monospace" font-size="10">${esc(midTs)}Z</text>
    <text x="${W - padR}" y="${H - 8}" text-anchor="end" fill="#64748b" font-family="monospace" font-size="10">${esc(lastTs)}Z</text>
    <line id="hover-line" x1="0" y1="${padT}" x2="0" y2="${padT + plotH}" stroke="rgba(248,250,252,0.28)" stroke-dasharray="2,3" visibility="hidden"/>
  `;

  const delta = vals[vals.length - 1] - baseVal;
  const pct = baseVal > 0 ? (delta / baseVal * 100) : 0;
  $('chart-meta').textContent = `${hist.length} live samples · Min ${fmtUsd(Math.min(...vals))} · Max ${fmtUsd(Math.max(...vals))} · Δ ${delta >= 0 ? '+' : ''}${fmtUsd(delta)} (${pct >= 0 ? '+' : ''}${pct.toFixed(2)}%)`;

  svg.onmousemove = (ev) => {
    const rect = svg.getBoundingClientRect();
    const rx = ((ev.clientX - rect.left) / rect.width) * W;
    const idx = Math.max(0, Math.min(hist.length - 1, Math.round(((rx - padL) / plotW) * Math.max(1, hist.length - 1))));
    const pt = hist[idx];
    const hl = $('hover-line');
    if (hl) {
      hl.setAttribute('x1', xAt(idx).toFixed(1));
      hl.setAttribute('x2', xAt(idx).toFixed(1));
      hl.setAttribute('visibility', 'visible');
    }
    const tip = $('chart-tooltip');
    tip.innerHTML = `
      <div style="color:#94a3b8;margin-bottom:3px">${esc(pt.ts_utc)} (C#${esc(pt.cycle)})</div>
      <div>Total: <b>${fmtUsd(pt.total_usd)}</b></div>
      <div>PMUS: ${fmtUsd(pt.pmus_usd)} · Kalshi: ${fmtUsd(pt.kalshi_usd)}</div>
      <div style="color:#7dd3fc">BTC $${Number(pt.btc||0).toLocaleString()} · Vol ${(Number(pt.vol_btc||0)*100).toFixed(0)}%</div>
    `;
    tip.style.display = 'block';
    const leftPx = Math.min(rect.width - 220, Math.max(10, ev.clientX - rect.left + 14));
    tip.style.left = leftPx + 'px';
    tip.style.top = '12px';
  };
  svg.onmouseleave = () => {
    const hl = $('hover-line');
    if (hl) hl.setAttribute('visibility', 'hidden');
    $('chart-tooltip').style.display = 'none';
  };
}

function renderLog(st) {
  const rows = (st.order_log || []).slice().reverse().filter(r => {
    if (LOG_FILTER === 'accepted') return r.status === 'live_submitted' || r.status === 'dry_run_validated';
    if (LOG_FILTER === 'pmus') return r.venue === 'pmus';
    if (LOG_FILTER === 'kalshi') return r.venue === 'kalshi';
    return true;
  });
  if (!rows.length) {
    $('tbl-log').innerHTML = '<tr><td colspan="6" class="empty-note">No matching order events yet.</td></tr>';
    return;
  }
  $('tbl-log').innerHTML = rows.slice(0, 60).map(r => `
    <tr>
      <td>${esc(r.ts)}</td>
      <td>${venueBadge(r.venue)}</td>
      <td><span class="badge b-pillar">${esc(r.pillar)}</span></td>
      <td>${esc(r.instrument_id)}</td>
      <td>${statusBadge(r.status)}</td>
      <td>${esc(r.description)}${r.error ? `<div style="color:#fda4af;font-size:10.5px;margin-top:2px">${esc(r.error)}</div>` : ''}</td>
    </tr>
  `).join('');
}

function renderState(payload) {
  LAST_PAYLOAD = payload;
  const st = payload.live_state || {};
  const bals = st.live_balances_usd || {};
  const shards = st.kalshi_shard_balances || {};
  const spots = st.live_spots || {};
  const vols = st.live_vols || {};
  const opra = st.opra_metrics || {};
  const intl = st.pm_intl_signal || {};

  // Topbar
  const armed = Boolean(st.live_armed);
  const pillMode = $('pill-mode');
  pillMode.className = 'pill ' + (st.kill_switch_tripped ? 'danger' : (armed ? 'live' : 'paper'));
  $('txt-mode').textContent = st.kill_switch_tripped ? 'KILL SWITCH TRIPPED' : (armed ? 'LIVE CAPITAL ARMED' : 'PAPER ONLY');
  const dot = $('dot-health');
  dot.className = 'dot' + (payload.daemon_healthy ? '' : (payload.age_seconds != null && payload.age_seconds < 300 ? ' stale' : ' dead'));
  $('pill-profile').textContent = 'PROFILE: ' + String(st.profile || '--').toUpperCase();
  $('pill-sync').textContent = payload.age_seconds != null ? `AGE: ${payload.age_seconds.toFixed(0)}s` : 'WAITING';

  // KPIs
  const base = Number(st.session_baseline_usd || st.starting_total_usd || 0);
  const cur = Number(st.current_total_usd || 0);
  const pnl = cur - base;
  const roi = base > 0 ? (pnl / base * 100) : 0;
  const mult = base > 0 ? (cur / base) : 1;
  const target10 = Number(st.target_10x_usd || base * 10);
  const prog10 = Math.max(0, Math.min(100, Number(st.target_10x_progress_pct || 0)));
  const floor = Number(st.hard_reserve_floor_usd || base * 0.25);
  const headroom = cur - floor;
  const floorPct = cur > 0 ? Math.max(0, Math.min(100, (headroom / Math.max(1, cur)) * 100)) : 0;

  $('kpi-equity').textContent = fmtUsd(cur);
  $('kpi-mult').textContent = mult.toFixed(3) + '×';
  $('kpi-pnl').className = pnl >= 0 ? 'pos' : 'neg';
  $('kpi-pnl').textContent = `${pnl >= 0 ? '+' : ''}${fmtUsd(pnl)} (${roi >= 0 ? '+' : ''}${roi.toFixed(2)}%)`;
  $('kpi-base').textContent = 'Base ' + fmtUsd(base);

  $('kpi-10x-val').textContent = fmtUsd(target10);
  $('kpi-10x-pct').textContent = prog10.toFixed(2) + '%';
  $('bar-10x').style.width = Math.max(prog10, cur > base ? 2 : 0) + '%';
  $('kpi-rem').textContent = fmtUsd(Math.max(0, target10 - cur)) + ' left';

  $('kpi-floor').textContent = fmtUsd(floor);
  $('kpi-headroom').textContent = `${headroom >= 0 ? '+' : ''}${fmtUsd(headroom)} headroom`;
  $('kpi-headroom').className = headroom > 40 ? 'pos' : 'neg';
  $('bar-floor').style.width = floorPct.toFixed(1) + '%';
  $('kpi-ks').className = 'badge ' + (st.kill_switch_tripped ? 'b-err' : 'b-ok');
  $('kpi-ks').textContent = st.kill_switch_tripped ? 'TRIPPED' : 'SAFE';

  const elap = Number(st.elapsed_hours || 0);
  const tgtH = Number(st.target_hours || 8);
  $('kpi-clock').innerHTML = `${elap.toFixed(2)}h <span style="font-size:15px;color:var(--text-2)">/ ${tgtH.toFixed(1)}h</span>`;
  $('bar-time').style.width = Math.min(100, (elap / Math.max(0.1, tgtH)) * 100).toFixed(1) + '%';
  $('kpi-cycle').textContent = 'Cycle #' + (st.cycle ?? 0);
  const wsTel = st.ws_telemetry || null;
  $('kpi-cands').textContent = wsTel
    ? `${wsTel.tracked_contracts ?? 0} live · ${wsTel.cfb_5hz_ticks ?? 0} 5Hz · ${wsTel.last_eval_ms ?? 0}ms`
    : `${st.candidates_evaluated_last_cycle ?? 0} candidates`;
  $('kpi-updated').textContent = (st.updated_at_utc || '--').slice(11);

  const sent = Number(st.orders_sent || 0);
  const acc = Number(st.orders_accepted || 0);
  const rej = Number(st.orders_rejected || 0);
  const posCnt = Object.keys(st.open_positions || {}).length;
  const restCnt = Number((st.open_orders_count || {}).pmus || 0) + Number((st.open_orders_count || {}).kalshi || 0);
  $('kpi-orders').innerHTML = `${acc} <span style="font-size:15px;color:var(--text-2)">accepted</span>`;
  $('kpi-acc-rate').textContent = sent > 0 ? `${(acc / sent * 100).toFixed(0)}% ok` : '--%';
  $('kpi-sent-rej').textContent = `Sent ${sent} · Rej ${rej}`;
  $('kpi-open-cnt').textContent = `${posCnt} pos · ${restCnt} rest`;

  // Venues + Wave 28 Item-1 Two-Venue Rebalance Status
  const reb = st.venue_rebalance || {};
  $('v-pmus-bal').textContent = fmtUsd(bals.pmus);
  $('v-pmus-ord').textContent = `${(st.open_orders_count || {}).pmus || 0} resting` + (reb.pmus_share_pct != null ? ` · ${reb.pmus_share_pct}% share` : '');
  $('v-kalshi-bal').textContent = fmtUsd(bals.kalshi);
  const rebNote = reb.recommended_transfer_to_kalshi_usd > 5
    ? ` · Rebal +${fmtUsd(reb.recommended_transfer_to_kalshi_usd)} (${reb.kalshi_range_mm_unlocked ? 'Range ON' : 'Range<$18'})`
    : (reb.kalshi_share_pct != null ? ` · ${reb.kalshi_share_pct}% share` : '');
  $('v-kalshi-shards').textContent = `S0 Def: ${fmtUsd(shards['0'] ?? 0)} · S2 Crypto: ${fmtUsd(shards['2'] ?? 0)}${rebNote}`;
  $('v-kalshi-ord').textContent = `${(st.open_orders_count || {}).kalshi || 0} resting` + (reb.rebalance_arbs_sent ? ` · ${reb.rebalance_arbs_sent} rebal-arbs` : '');
  $('v-cb-bal').textContent = fmtUsd(bals.perp);
  $('v-intl-meta').textContent = `Watching ${intl.active_markets_watched ?? 0} active Intl books`;
  $('v-intl-clar').textContent = `${intl.clarifications_seen ?? 0} clarif. alerts`;

  // Spots & Realized Vols
  for (const [sym, elSpot, elBadge, elBar, elReg] of [
    ['BTC', 'spot-btc', 'vol-btc-badge', 'bar-vol-btc', 'vol-btc-regime'],
    ['ETH', 'spot-eth', 'vol-eth-badge', 'bar-vol-eth', 'vol-eth-regime'],
    ['SOL', 'spot-sol', 'vol-sol-badge', 'bar-vol-sol', 'vol-sol-regime'],
  ]) {
    const px = Number(spots[sym] || 0);
    const vv = Number(vols[sym] || 0);
    $(elSpot).textContent = px > 0 ? '$' + px.toLocaleString('en-US', {minimumFractionDigits: 2, maximumFractionDigits: 2}) : '$--.--';
    const [regTxt, regCls] = volRegime(vv);
    $(elBadge).className = 'vol-badge ' + regCls;
    $(elBadge).textContent = `σ ${(vv * 100).toFixed(0)}%`;
    $(elBar).style.width = Math.min(100, (vv / 3.5) * 100).toFixed(1) + '%';
    $(elReg).textContent = regTxt;
  }

  // OPRA
  const ibEs = opra.ibit_es95_pct != null ? opra.ibit_es95_pct.toFixed(2) + '%' : '--%';
  const spEs = opra.spy_es95_pct != null ? opra.spy_es95_pct.toFixed(2) + '%' : '--%';
  $('opra-ibit').textContent = `IBIT ${ibEs} · SPY ${spEs}`;
  $('opra-stress').textContent = `${Number(st.opra_tail_stress_mult || 1).toFixed(2)}× stress`;
  $('opra-rf').textContent = `FRED DGS3MO: ${opra.rf_apy_pct ?? '--'}%`;
  $('opra-puts').textContent = `${(opra.ibit_n_puts || 0) + (opra.spy_n_puts || 0)} OPRA puts`;

  // Scanner Radar
  const cands = st.top_candidates || [];
  $('radar-count').textContent = `${st.candidates_evaluated_last_cycle ?? cands.length} scanned`;
  if (!cands.length) {
    $('tbl-radar').innerHTML = '<tr><td colspan="7" class="empty-note">No active candidates this cycle.</td></tr>';
  } else {
    $('tbl-radar').innerHTML = cands.map(c => `
      <tr>
        <td>${venueBadge(c.venue)}</td>
        <td><span class="badge b-pillar">${esc(c.pillar)}</span></td>
        <td>${esc(c.instrument_id)}</td>
        <td>${Number(c.hours_to_expiry).toFixed(2)}h</td>
        <td>${fmtUsd(c.capital_usd)}</td>
        <td class="pos">${Number(c.velocity_score).toFixed(2)}</td>
        <td>${esc(c.description)}</td>
      </tr>
    `).join('');
  }

  // Positions + Resting Orders
  const posItems = Object.entries(st.open_positions || {}).map(([k, q]) => {
    const [v, m] = k.includes(':') ? k.split(/:(.*)/s) : ['--', k];
    return `<tr><td><span class="badge b-ok">POS</span></td><td>${venueBadge(v)}</td><td>${esc(m)}</td><td class="${Number(q)>=0?'pos':'neg'}">${Number(q)}</td><td>M2M</td></tr>`;
  });
  const ordItems = (st.open_orders_preview || []).map(o => `
    <tr><td><span class="badge b-warn">REST</span></td><td>${venueBadge(o.venue)}</td><td>${esc(o.instrument_id)}</td><td>${esc(o.side)} × ${esc(o.qty)}</td><td>${esc(o.price)}</td></tr>
  `);
  const combined = posItems.concat(ordItems);
  $('tbl-pos').innerHTML = combined.length ? combined.join('') : '<tr><td colspan="5" class="empty-note">All flat · 0 open positions · 0 resting quotes.</td></tr>';

  renderChart(payload);
  renderWindows(payload);
  renderLog(st);
}

function renderWindows(payload) {
  const wins = (payload.window_analyses || []).slice().reverse();
  const syn = payload.window_synthesis || {};
  $('synth-meta').textContent = `${syn.n_windows || 0} windows · Σ Δ ${fmtUsd(syn.cumulative_window_delta_usd || 0)}`;
  if (!wins.length) {
    $('tbl-windows').innerHTML = '<tr><td colspan="7" class="empty-note">First isolated 10-minute micro-regime window will log at the next 10m wakeup.</td></tr>';
    return;
  }
  $('tbl-windows').innerHTML = wins.slice(0, 24).map(w => {
    const d = Number(w.equity_delta_usd || 0);
    const span = `${(w.window_start_utc||'').slice(11,16)}–${(w.window_end_utc||'').slice(11,16)}`;
    return `
      <tr>
        <td>#${esc(w.window_index)}</td>
        <td>${esc(span)}</td>
        <td class="${d>=0?'pos':'neg'}">${d>=0?'+':''}${fmtUsd(d)}</td>
        <td>${Number(w.btc_ret_bps||0).toFixed(0)}bp · eff ${Number(w.btc_path_efficiency||0).toFixed(2)}</td>
        <td><span class="badge b-pillar">${esc(w.price_regime)}</span> <span class="badge b-pmus">${esc(w.clock_slot)}</span></td>
        <td>${esc(w.orders_accepted||0)}/${esc(w.orders_sent||0)}</td>
        <td>${esc(w.pattern_note || '—')}${w.action_taken ? `<div style="color:#7dd3fc;font-size:10.5px;margin-top:2px">→ ${esc(w.action_taken)}</div>` : ''}</td>
      </tr>
    `;
  }).join('');
  renderUniversalExecutor(data.universal_executor_state || {});
}

function renderUniversalExecutor(u) {
  if (!u || !u.scoreboard) return;
  const sb = u.scoreboard || {};
  const rec = u.reconciliation || {};
  $('uex-mode').textContent = (u.is_live_armed ? 'LIVE_ARMED' : String(u.execution_mode || 'paper_only').toUpperCase());
  $('uex-realized').textContent = fmtUsd(Number(sb.net_strategy_pnl_usd || 0)) + ` (${sb.completed_trades_count || 0} ok / ${sb.incomplete_trades_count || 0} inc)`;
  $('uex-locked').textContent = `${fmtUsd(Number(sb.open_locked_floor_pnl_usd || 0))} / ${fmtUsd(Number(sb.open_locked_bp_usd || 0))}`;
  $('uex-recon').textContent = `${fmtUsd(Number(sb.rebates_credited_usd || 0))} · drift ${fmtUsd(Number(rec.unattributed_cash_drift_usd || 0))}`;
  $('uex-53n').textContent = `${u.active_rfq_quotes_count || 0} active / ${u.rule_5_3_n_blocked_violations || 0} blocked`;
  const recs = (u.recent_receipts || []).slice().reverse();
  if (!recs.length) {
    $('tbl-uex').innerHTML = '<tr><td colspan="7" class="empty-note">No Stage 3 receipts yet (run python -m semarb.live.universal_executor --mode paper).</td></tr>';
    return;
  }
  $('tbl-uex').innerHTML = recs.slice(0, 20).map(r => `
    <tr>
      <td>${esc(r.policy_id)}</td>
      <td><span class="badge b-pillar">${esc(r.strategy_family)}</span></td>
      <td>${esc(r.status)}</td>
      <td>${fmtUsd(Number(r.expected_settlement_floor_usd || 0))}</td>
      <td>${fmtUsd(Number(r.upfront_fees_usd || 0))}</td>
      <td>${fmtUsd(Number(r.buying_power_used_usd || 0))}</td>
      <td>${esc(r.block_reason || (r.dry_run ? 'paper_only' : 'live'))}</td>
    </tr>
  `).join('');
}

async function poll() {
  try {
    const r = await fetch('/api/state', {cache: 'no-store'});
    if (!r.ok) throw new Error('HTTP ' + r.status);
    const data = await r.json();
    renderState(data);
  } catch (e) {
    $('dot-health').className = 'dot dead';
    $('pill-sync').textContent = 'RECONNECTING...';
  }
}

async function emergencyCancelAll() {
  if (!confirm('EMERGENCY CANCEL-ALL: Cancel every open resting order across Polymarket US, Kalshi, and Coinbase?')) return;
  try {
    const r = await fetch('/api/cancel-all', {
      method: 'POST',
      headers: {'Content-Type': 'application/json'},
      body: JSON.stringify({confirm: 'CANCEL_ALL'}),
    });
    const d = await r.json();
    showToast('Cancel-All result: ' + JSON.stringify(d.cancelled || d));
    poll();
  } catch (e) {
    showToast('Cancel-All failed: ' + e.message);
  }
}

poll();
setInterval(poll, 2000);
</script>
</body>
</html>
"""


def make_handler_class(*, reports_dir: Path, data_dir: Path) -> type[BaseHTTPRequestHandler]:
    """Create a request handler bound to specific `reports_dir` and `data_dir` paths."""

    class SemArbDashboardHandler(BaseHTTPRequestHandler):
        def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
            return  # Quiet daemon logs

        def _send_bytes(self, body: bytes, content_type: str, status: int = HTTPStatus.OK) -> None:
            self.send_response(status)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def do_GET(self) -> None:  # noqa: N802
            path = urlparse(self.path).path
            if path in ("/", "/index.html"):
                self._send_bytes(DASHBOARD_HTML.encode("utf-8"), "text/html; charset=utf-8")
            elif path == "/api/state":
                payload = build_dashboard_payload(reports_dir=reports_dir, data_dir=data_dir)
                self._send_bytes(json.dumps(payload).encode("utf-8"), "application/json; charset=utf-8")
            elif path == "/api/health":
                self._send_bytes(
                    json.dumps({"ok": True, "ts_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}).encode("utf-8"),
                    "application/json; charset=utf-8",
                )
            else:
                self._send_bytes(json.dumps({"error": "not_found"}).encode("utf-8"), "application/json", status=HTTPStatus.NOT_FOUND)

        def do_POST(self) -> None:  # noqa: N802
            path = urlparse(self.path).path
            if path != "/api/cancel-all":
                self._send_bytes(json.dumps({"error": "not_found"}).encode("utf-8"), "application/json", status=HTTPStatus.NOT_FOUND)
                return
            length = int(self.headers.get("Content-Length", "0") or 0)
            raw = self.rfile.read(min(length, 4096)) if length > 0 else b"{}"
            try:
                body = json.loads(raw.decode("utf-8"))
            except Exception:
                body = {}
            if body.get("confirm") != "CANCEL_ALL":
                self._send_bytes(
                    json.dumps({"ok": False, "error": "confirmation_required"}).encode("utf-8"),
                    "application/json",
                    status=HTTPStatus.BAD_REQUEST,
                )
                return
            try:
                res = execute_emergency_cancel_all()
                self._send_bytes(json.dumps({"ok": True, **res}).encode("utf-8"), "application/json")
            except Exception as exc:
                self._send_bytes(
                    json.dumps({"ok": False, "error": str(exc)}).encode("utf-8"),
                    "application/json",
                    status=HTTPStatus.INTERNAL_SERVER_ERROR,
                )

    return SemArbDashboardHandler


def serve_dashboard(
    *,
    host: str = "127.0.0.1",
    port: int = 8765,
    reports_dir: Path | None = None,
    data_dir: Path | None = None,
) -> None:
    root = Path(__file__).resolve().parents[2]
    r_dir = reports_dir or (root / "reports")
    d_dir = data_dir or (root / "data")
    server = ThreadingHTTPServer((host, port), make_handler_class(reports_dir=r_dir, data_dir=d_dir))
    print(f"SemArb Live Dashboard serving on http://{host}:{port} (reports={r_dir})", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


def main() -> None:
    parser = argparse.ArgumentParser(description="SemArb live real-time web app dashboard.")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()
    serve_dashboard(host=args.host, port=args.port)


if __name__ == "__main__":
    main()
