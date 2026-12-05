"""SemArb Stage 3 Live Institutional Web App Dashboard (Pure Stdlib, Zero External Dependencies).

Serves a real-time dark-mode trading console on `http://127.0.0.1:8765` reading STRICTLY from
canonical Stage 3 & Stage 1 artifacts (zero legacy files):
  - `data/universal_executor_state.json`    — Stage 3 `UniversalExecutionEngine` state, Rule 5.3(n) guard & scoreboard
  - `data/universal_equity_history.jsonl`   — Stage 3 timestamped equity, BP & cash-drift history
  - `data/universal_shadow_24h_report.json` — Stage 1 universal category-wide shadow coverage report

Endpoints:
  - `GET /`                — Live auto-refreshing institutional dashboard UI
  - `GET /api/state`       — Merged canonical JSON telemetry
  - `GET /api/health`      — Lightweight liveness probe
  - `POST /api/cancel-all` — Confirmed emergency cancel-all across PMUS & Kalshi (NEVER creates orders!)
"""

from __future__ import annotations

import argparse
from datetime import datetime, timezone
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
            obj = json.loads(path.read_text(encoding="utf-8"))
            return obj if isinstance(obj, dict) else {}
    except Exception:
        pass
    return {}


def _read_jsonl_tail(path: Path, limit: int = 500) -> list[dict[str, Any]]:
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
    """Assemble live Stage 3 + Stage 1 dashboard JSON payload strictly from canonical artifacts."""
    del reports_dir  # Retained in signature for caller compatibility; canonical state lives in `data_dir`.
    now_dt = datetime.now(timezone.utc)
    universal_executor_state = _read_json_safe(data_dir / "universal_executor_state.json")
    equity_history = _read_jsonl_tail(data_dir / "universal_equity_history.jsonl", limit=500)
    shadow_report = _read_json_safe(data_dir / "universal_shadow_24h_report.json")

    age_seconds: float | None = None
    upd = universal_executor_state.get("updated_at_utc")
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
        "universal_executor_state": universal_executor_state,
        "equity_history": equity_history,
        "shadow_report": shadow_report,
    }


def execute_emergency_cancel_all(authorization_id: str, data_dir: Path) -> dict[str, Any]:
    """Cancel all open resting orders across PMUS and Kalshi via UniversalExecutionEngine."""
    creds = load_credentials(execution_mode=ExecutionMode.LIVE_ARMED)
    engine = UniversalExecutionEngine(
        creds=creds,
        execution_mode=ExecutionMode.LIVE_ARMED,
        arm_token=LIVE_ARM_TOKEN,
        ledger_path=data_dir / "execution_ledger.sqlite",
    )
    try:
        return engine.cancel_all_open_orders(dry_run=False, authorization_id=authorization_id)
    finally:
        engine.close()


DASHBOARD_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>SEMARB // Stage 3 Universal Quant Terminal</title>
<style>
  :root {
    --bg-0: #070a10;
    --bg-1: #0d121c;
    --bg-2: #121926;
    --bg-3: #182234;
    --border: rgba(148, 163, 184, 0.14);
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
  .shell { max-width: 1520px; margin: 0 auto; padding: 18px 22px 42px; }
  .topbar {
    display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: 12px;
    padding: 14px 18px; background: rgba(13, 18, 28, 0.88); backdrop-filter: blur(12px);
    border: 1px solid var(--border); border-radius: 14px; margin-bottom: 18px;
  }
  .brand { display: flex; align-items: center; gap: 12px; }
  .logo-mark {
    width: 34px; height: 34px; border-radius: 9px;
    background: linear-gradient(135deg, #10b981 0%, #38bdf8 52%, #a855f7 100%);
    display: grid; place-items: center; font-weight: 800; font-family: var(--mono); font-size: 14px; color: #04070d;
  }
  .brand h1 { font-size: 16px; font-weight: 700; letter-spacing: 0.04em; }
  .brand small { display: block; font-size: 11px; color: var(--text-2); }
  .topbar-right { display: flex; flex-wrap: wrap; align-items: center; gap: 10px; }
  .pill {
    display: inline-flex; align-items: center; gap: 7px; padding: 5px 11px; border-radius: 999px;
    font-size: 11px; font-weight: 600; font-family: var(--mono); letter-spacing: 0.04em;
    border: 1px solid var(--border); background: var(--bg-2); color: var(--text-1);
  }
  .pill.live { background: var(--green-soft); border-color: rgba(16, 185, 129, 0.45); color: #34d399; }
  .pill.paper { background: var(--amber-soft); border-color: rgba(245, 158, 11, 0.45); color: #fbbf24; }
  .pill.danger { background: var(--red-soft); border-color: rgba(244, 63, 94, 0.5); color: #fb7185; }
  .pill.blue { background: var(--blue-soft); border-color: rgba(56, 189, 248, 0.4); color: #7dd3fc; }
  .dot { width: 8px; height: 8px; border-radius: 50%; background: var(--green); box-shadow: 0 0 10px var(--green); }
  .dot.stale { background: var(--amber); box-shadow: 0 0 8px var(--amber); }
  .dot.dead { background: var(--red); box-shadow: 0 0 8px var(--red); }
  .btn-kill {
    background: rgba(244, 63, 94, 0.12); color: #fda4af; border: 1px solid rgba(244, 63, 94, 0.45);
    padding: 6px 12px; border-radius: 9px; font-size: 11px; font-weight: 700; font-family: var(--mono); cursor: pointer;
  }
  .btn-kill:hover { background: rgba(244, 63, 94, 0.25); color: #fff; border-color: var(--red); }
  .kpi-grid { display: grid; grid-template-columns: repeat(5, minmax(0, 1fr)); gap: 14px; margin-bottom: 18px; }
  @media (max-width: 1180px) { .kpi-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
  @media (max-width: 640px)  { .kpi-grid { grid-template-columns: 1fr; } }
  .card {
    background: linear-gradient(180deg, rgba(18, 25, 38, 0.92), rgba(11, 16, 26, 0.94));
    border: 1px solid var(--border); border-radius: 14px; padding: 16px 18px; margin-bottom: 16px;
  }
  .kpi-grid .card { margin-bottom: 0; }
  .card-title {
    font-size: 11px; text-transform: uppercase; letter-spacing: 0.09em; color: var(--text-2); font-weight: 600;
    display: flex; align-items: center; justify-content: space-between; margin-bottom: 8px;
  }
  .kpi-val { font-family: var(--mono); font-size: 26px; font-weight: 800; letter-spacing: -0.02em; font-variant-numeric: tabular-nums; }
  .kpi-sub { margin-top: 6px; font-size: 11.5px; color: var(--text-1); font-family: var(--mono); display: flex; justify-content: space-between; gap: 8px; }
  .pos { color: #34d399; }
  .neg { color: #fb7185; }
  .muted { color: var(--text-2); }
  .bar-track { width: 100%; height: 6px; border-radius: 999px; background: rgba(148, 163, 184, 0.14); margin-top: 10px; overflow: hidden; }
  .bar-fill { height: 100%; border-radius: 999px; transition: width 0.35s ease; }
  .two-col { display: grid; grid-template-columns: minmax(0, 1.55fr) minmax(0, 1fr); gap: 16px; margin-bottom: 16px; }
  @media (max-width: 1060px) { .two-col { grid-template-columns: 1fr; } }
  .four-col { display: grid; grid-template-columns: repeat(4, minmax(0, 1fr)); gap: 12px; margin-bottom: 14px; }
  @media (max-width: 960px) { .four-col { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
  .metric-box { background: rgba(15, 22, 35, 0.72); border: 1px solid var(--border); border-radius: 10px; padding: 11px 13px; }
  .metric-box small { display: block; font-size: 10.5px; color: var(--text-2); text-transform: uppercase; letter-spacing: 0.06em; margin-bottom: 4px; }
  .metric-box strong { font-family: var(--mono); font-size: 15px; font-weight: 700; }
  .chart-wrap { width: 100%; height: 220px; }
  .chart-wrap svg { width: 100%; height: 100%; display: block; }
  table { width: 100%; border-collapse: collapse; font-family: var(--mono); font-size: 12px; }
  th { text-align: left; font-size: 10.5px; text-transform: uppercase; letter-spacing: 0.07em; color: var(--text-2); padding: 8px 10px; border-bottom: 1px solid var(--border); }
  td { padding: 8px 10px; border-bottom: 1px solid rgba(148, 163, 184, 0.08); color: var(--text-1); vertical-align: top; }
  .empty-note { text-align: center; color: var(--text-2); padding: 18px 10px; }
  .badge { display: inline-block; padding: 2px 7px; border-radius: 6px; font-size: 10.5px; font-weight: 700; font-family: var(--mono); }
  .b-ok { background: var(--green-soft); color: #34d399; }
  .b-warn { background: var(--amber-soft); color: #fbbf24; }
  .b-err { background: var(--red-soft); color: #fda4af; }
  .b-pillar { background: var(--violet-soft); color: #d8b4fe; }
  .b-venue { background: var(--blue-soft); color: #7dd3fc; }
  #toast {
    position: fixed; right: 20px; bottom: 20px; background: var(--bg-2); border: 1px solid var(--blue);
    color: var(--text-0); padding: 10px 14px; border-radius: 10px; font-family: var(--mono); font-size: 12px;
    display: none; z-index: 50; max-width: 520px;
  }
</style>
</head>
<body>
<div class="shell">
  <div class="topbar">
    <div class="brand">
      <div class="logo-mark">SA</div>
      <div>
        <h1>SEMARB // STAGE 3 UNIVERSAL TERMINAL</h1>
        <small>Pillar 7 Single-Policy Reconstruction · CFTC Rule 5.3(n) Guard · Cash-Reconciled Scoreboard</small>
      </div>
    </div>
    <div class="topbar-right">
      <span id="pill-mode" class="pill paper"><span id="dot-health" class="dot stale"></span><span id="txt-mode">PAPER ONLY</span></span>
      <span id="pill-cycle" class="pill blue">CYCLE #0</span>
      <span id="pill-sync" class="pill">WAITING</span>
      <button hidden id="resume-cancel" onclick="emergencyCancelAll(true)">Resume last cancellation</button>
      <button class="btn-kill" onclick="emergencyCancelAll(false)">EMERGENCY CANCEL-ALL</button>
    </div>
  </div>

  <div class="kpi-grid">
    <div class="card">
      <div class="card-title"><span>Total Equity</span><span id="kpi-mult" class="badge b-ok">1.000×</span></div>
      <div id="kpi-equity" class="kpi-val">$0.00</div>
      <div class="kpi-sub"><span id="kpi-pnl" class="pos">+$0.00</span><span id="kpi-base" class="muted">Base $0.00</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>100× Target</span><span id="kpi-100x-pct" class="badge b-pillar">0.00%</span></div>
      <div id="kpi-100x-val" class="kpi-val">$0.00</div>
      <div class="bar-track"><div id="bar-100x" class="bar-fill" style="width:0%;background:linear-gradient(90deg,#10b981,#38bdf8,#a855f7)"></div></div>
      <div class="kpi-sub"><span id="kpi-rem" class="muted">$0.00 left</span><span id="kpi-drift" class="muted">Drift unresolved</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>Reserve Floor (25%)</span><span id="kpi-ks" class="badge b-ok">SAFE</span></div>
      <div id="kpi-floor" class="kpi-val">$0.00</div>
      <div class="bar-track"><div id="bar-floor" class="bar-fill" style="width:75%;background:#10b981"></div></div>
      <div class="kpi-sub"><span id="kpi-headroom" class="pos">+$0.00 headroom</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>Net Realized Strategy P&amp;L</span><span id="kpi-fills" class="badge b-venue">0 ok / 0 inc</span></div>
      <div id="kpi-realized" class="kpi-val">$0.00</div>
      <div class="kpi-sub"><span id="kpi-locked" class="muted">Locked $0.00 / $0.00 BP</span></div>
    </div>
    <div class="card">
      <div class="card-title"><span>Rule 5.3(n) Guard</span><span id="kpi-53n-viol" class="badge b-ok">0 blocked</span></div>
      <div id="kpi-53n-active" class="kpi-val">0 active</div>
      <div class="kpi-sub"><span id="kpi-rebates" class="muted">Rebates unresolved</span></div>
    </div>
  </div>

  <div class="two-col">
    <div class="card" style="margin-bottom:0">
      <div class="card-title"><span>Cash-Reconciled Equity Curve (`universal_equity_history.jsonl`)</span><span id="chart-meta" class="muted">0 points</span></div>
      <div class="chart-wrap"><svg id="equity-svg" viewBox="0 0 720 220" preserveAspectRatio="none"></svg></div>
    </div>
    <div class="card" style="margin-bottom:0">
      <div class="card-title"><span>Venue Buying Power &amp; Stage 1 Shadow Coverage</span><span id="shadow-meta" class="muted">--</span></div>
      <div class="four-col" style="grid-template-columns:repeat(2,minmax(0,1fr));margin-bottom:10px">
        <div class="metric-box"><small>Polymarket US Free BP</small><strong id="v-pmus-bp">$0.00</strong></div>
        <div class="metric-box"><small>Kalshi Free BP</small><strong id="v-kalshi-bp">$0.00</strong></div>
        <div class="metric-box"><small>Distinct Executable Capacity</small><strong id="sb-distinct">$0.00</strong></div>
        <div class="metric-box"><small>Upfront Fees / Halted Strats</small><strong id="sb-fees">$0.00 · 0 halted</strong></div>
      </div>
      <div class="metric-box">
        <small>Stage 1 Universal Tape Snapshot (All Categories)</small>
        <div id="shadow-line" style="font-family:var(--mono);font-size:11.5px;color:var(--text-1);margin-top:4px">Waiting for shadow report...</div>
      </div>
    </div>
  </div>

  <div class="two-col">
    <div class="card" style="margin-bottom:0">
      <div class="card-title"><span>Carried Inventory Lots</span><span id="inv-count" class="muted">0 lots</span></div>
      <table>
        <thead><tr><th>Venue</th><th>Instrument</th><th>Net Qty</th><th>Avg Entry</th><th>Type</th></tr></thead>
        <tbody id="tbl-inv"><tr><td colspan="5" class="empty-note">All flat · 0 carried inventory lots.</td></tr></tbody>
      </table>
    </div>
    <div class="card" style="margin-bottom:0">
      <div class="card-title"><span>Active Rule 5.3(n) RFQ Quotes</span><span id="rfq-count" class="muted">0 active</span></div>
      <table>
        <thead><tr><th>Combo</th><th>State</th><th>Maker Bid / Ask</th><th>Qty</th><th>Locked Legs</th></tr></thead>
        <tbody id="tbl-rfq"><tr><td colspan="5" class="empty-note">No active RFQ information barriers.</td></tr></tbody>
      </table>
    </div>
  </div>

  <div class="card">
    <div class="card-title"><span>Stage 3 Single-Policy Execution Receipts</span><span id="rec-count" class="muted">0 receipts</span></div>
    <table>
      <thead><tr><th>Policy ID</th><th>Strategy</th><th>Status</th><th>Est Floor</th><th>Realized</th><th>Fees</th><th>BP Used</th><th>Note / Mode</th></tr></thead>
      <tbody id="tbl-receipts"><tr><td colspan="8" class="empty-note">No Stage 3 receipts yet (run python -m semarb.live.universal_executor --mode paper).</td></tr></tbody>
    </table>
  </div>
</div>
<div id="toast"></div>
<script>
const $ = id => document.getElementById(id);
const esc = s => String(s ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
const fmtUsd = n => '$' + Number(n || 0).toLocaleString('en-US', {minimumFractionDigits: 2, maximumFractionDigits: 4});
const fmtCashSupport = (value, ranges) => value != null ? fmtUsd(value)
  : ranges?.length ? ranges.map(([low, high]) => low === high ? fmtUsd(low) : `${fmtUsd(low)} to ${fmtUsd(high)}`).join(' or ')
  : 'unresolved';

function showToast(msg) {
  const t = $('toast');
  t.textContent = msg;
  t.style.display = 'block';
  setTimeout(() => { t.style.display = 'none'; }, 5500);
}

function renderEquityChart(history) {
  const svg = $('equity-svg');
  const pts = Array.isArray(history) ? history : [];
  $('chart-meta').textContent = `${pts.length} snapshots`;
  if (pts.length < 2) {
    svg.innerHTML = `<text x="360" y="112" text-anchor="middle" fill="#64748b" font-family="monospace" font-size="12">Waiting for >=2 Stage 3 equity checkpoints...</text>`;
    return;
  }
  const vals = pts.map(p => Number(p.total_usd || 0));
  const lo = Math.min(...vals) * 0.995;
  const hi = Math.max(...vals) * 1.005 + 0.01;
  const W = 720, H = 220, pad = 18;
  const coords = vals.map((v, i) => {
    const x = pad + (i / Math.max(1, vals.length - 1)) * (W - 2 * pad);
    const y = H - pad - ((v - lo) / Math.max(1e-6, hi - lo)) * (H - 2 * pad);
    return `${x.toFixed(1)},${y.toFixed(1)}`;
  });
  const area = `${pad},${H - pad} ${coords.join(' ')} ${W - pad},${H - pad}`;
  svg.innerHTML = `
    <defs><linearGradient id="eqGrad" x1="0" y1="0" x2="0" y2="1">
      <stop offset="0%" stop-color="#10b981" stop-opacity="0.35"/>
      <stop offset="100%" stop-color="#10b981" stop-opacity="0.02"/>
    </linearGradient></defs>
    <polygon points="${area}" fill="url(#eqGrad)"/>
    <polyline points="${coords.join(' ')}" fill="none" stroke="#10b981" stroke-width="2.4"/>
    <text x="${pad}" y="14" fill="#94a3b8" font-family="monospace" font-size="11">High ${fmtUsd(Math.max(...vals))}</text>
    <text x="${W - pad}" y="14" text-anchor="end" fill="#94a3b8" font-family="monospace" font-size="11">Low ${fmtUsd(Math.min(...vals))}</text>
  `;
}

function renderDashboard(payload) {
  const u = payload.universal_executor_state || {};
  const sb = u.scoreboard || {};
  const rec = u.reconciliation || {};
  const freeBp = u.free_bp_by_venue || {};
  const sr = payload.shadow_report || {};
  const tel = u.last_cycle_telemetry || {};

  // Topbar
  const armed = Boolean(u.is_live_armed);
  const ks = Boolean(u.kill_switch_tripped);
  $('pill-mode').className = 'pill ' + (ks ? 'danger' : (armed ? 'live' : 'paper'));
  $('txt-mode').textContent = ks ? 'KILL SWITCH TRIPPED' : (armed ? 'LIVE CAPITAL ARMED' : 'PAPER ONLY');
  $('dot-health').className = 'dot' + (payload.daemon_healthy ? '' : (payload.age_seconds != null && payload.age_seconds < 600 ? ' stale' : ' dead'));
  $('pill-cycle').textContent = `CYCLE #${u.cycle_index || 0}`;
  $('pill-sync').textContent = payload.age_seconds != null ? `AGE ${payload.age_seconds.toFixed(0)}s` : 'NO STATE YET';

  // KPIs
  const base = Number(u.starting_total_usd || rec.starting_cash_usd || 0);
  const cur = Number(u.current_total_usd || ((Number(freeBp.pmus || 0) + Number(freeBp.kalshi || 0) + Number(rec.locked_open_buying_power_usd || 0))));
  const pnl = cur - base;
  const mult = base > 0 ? cur / base : 1;
  const target100 = base * 100;
  const prog100 = target100 > 0 ? Math.max(0, Math.min(100, (cur / target100) * 100)) : 0;
  const floor = Number(u.hard_reserve_floor_usd || base * 0.25);
  const headroom = cur - floor;
  const drift = rec.unattributed_cash_drift_usd;

  $('kpi-equity').textContent = fmtUsd(cur);
  $('kpi-mult').textContent = `${mult.toFixed(3)}×`;
  $('kpi-pnl').className = pnl >= 0 ? 'pos' : 'neg';
  $('kpi-pnl').textContent = `${pnl >= 0 ? '+' : ''}${fmtUsd(pnl)}`;
  $('kpi-base').textContent = `Base ${fmtUsd(base)}`;

  $('kpi-100x-val').textContent = fmtUsd(target100);
  $('kpi-100x-pct').textContent = `${prog100.toFixed(2)}%`;
  $('bar-100x').style.width = `${Math.max(prog100, cur > 0 ? 1 : 0).toFixed(2)}%`;
  $('kpi-rem').textContent = `${fmtUsd(Math.max(0, target100 - cur))} left`;
  $('kpi-drift').className = drift == null ? 'muted' : Math.abs(drift) < 0.01 ? 'pos' : 'neg';
  $('kpi-drift').textContent = `Drift ${fmtCashSupport(drift, rec.unattributed_cash_drift_ranges_usd)}`;

  $('kpi-floor').textContent = fmtUsd(floor);
  $('kpi-headroom').className = headroom > 20 ? 'pos' : 'neg';
  $('kpi-headroom').textContent = `${headroom >= 0 ? '+' : ''}${fmtUsd(headroom)} headroom`;
  $('bar-floor').style.width = `${cur > 0 ? Math.max(0, Math.min(100, (headroom / cur) * 100)).toFixed(1) : 0}%`;
  $('kpi-ks').className = 'badge ' + (ks ? 'b-err' : 'b-ok');
  $('kpi-ks').textContent = ks ? 'TRIPPED' : 'SAFE';

  const netRealized = Number(sb.net_strategy_pnl_usd || 0);
  $('kpi-realized').className = 'kpi-val ' + (netRealized >= 0 ? 'pos' : 'neg');
  $('kpi-realized').textContent = `${netRealized >= 0 ? '+' : ''}${fmtUsd(netRealized)}`;
  $('kpi-fills').textContent = `${sb.completed_trades_count || 0} ok / ${sb.incomplete_trades_count || 0} inc`;
  $('kpi-locked').textContent = `Locked ${fmtUsd(sb.open_locked_floor_pnl_usd || 0)} floor / ${fmtUsd(sb.open_locked_bp_usd || 0)} BP`;

  const blocked = Number(u.rule_5_3_n_blocked_violations || 0);
  $('kpi-53n-active').textContent = `${u.active_rfq_quotes_count || 0} active`;
  $('kpi-53n-viol').className = 'badge ' + (blocked > 0 ? 'b-warn' : 'b-ok');
  $('kpi-53n-viol').textContent = `${blocked} blocked`;
  const rebate = fmtCashSupport(sb.rebates_credited_usd, sb.rebate_credit_ranges_usd);
  const historical = sb.historical_baseline_rebates_usd == null ? 'unresolved' : fmtUsd(sb.historical_baseline_rebates_usd);
  $('kpi-rebates').textContent = `Rebates ${rebate} (opening ${historical})`;

  // Venues + Scoreboard + Shadow Report
  $('v-pmus-bp').textContent = fmtUsd(freeBp.pmus || 0);
  $('v-kalshi-bp').textContent = fmtUsd(freeBp.kalshi || 0);
  $('sb-distinct').textContent = fmtUsd(sb.distinct_executable_dollars_total || 0);
  const haltedCnt = Object.keys(sb.halted_strategies || {}).length;
  $('sb-fees').textContent = `${fmtUsd(sb.upfront_fees_paid_usd || 0)} · ${haltedCnt} halted`;

  if (sr.total_events || tel.events_captured) {
    $('shadow-meta').textContent = `spurious_ev=${sr.spurious_ev_violations_count ?? 0}`;
    $('shadow-line').textContent =
      `Events ${sr.total_events ?? tel.events_captured ?? 0} · Markets ${sr.total_markets ?? tel.markets_captured ?? 0} · ` +
      `PDFs ${sr.pmus_pdf_docs_count ?? '--'} · RFQs ${sr.total_rfqs_observed ?? tel.rfqs_observed ?? 0} · ` +
      `Public RFQ Trades ${sr.public_rfq_trades_observed ?? tel.rfq_trades_observed ?? 0} · ` +
      `Dinkelbach ${Number(sr.dinkelbach_breadth_multiplier || 1).toFixed(2)}×`;
  }

  // Carried Inventory Lots
  const inv = u.owned_inventory || [];
  $('inv-count').textContent = `${inv.length} lots`;
  $('tbl-inv').innerHTML = inv.length
    ? inv.map(l => `<tr>
        <td><span class="badge b-venue">${esc(String(l.venue || '').toUpperCase())}</span></td>
        <td>${esc(l.instrument_id)}</td>
        <td class="${Number(l.net_qty) >= 0 ? 'pos' : 'neg'}">${Number(l.net_qty).toFixed(2)}</td>
        <td>${fmtUsd(l.avg_entry_price)}</td>
        <td>${l.is_combo ? 'COMBO' : 'STRAIGHT'}</td>
      </tr>`).join('')
    : '<tr><td colspan="5" class="empty-note">All flat · 0 carried inventory lots.</td></tr>';

  // Active Rule 5.3(n) Quotes
  const rfqs = u.active_rfq_quotes || [];
  $('rfq-count').textContent = `${rfqs.length} active`;
  $('tbl-rfq').innerHTML = rfqs.length
    ? rfqs.map(q => `<tr>
        <td>${esc(q.combo_symbol)}</td>
        <td><span class="badge b-warn">${esc(q.state)}</span></td>
        <td>${Number(q.maker_bid_price || 0).toFixed(4)} / ${Number(q.maker_ask_price || 0).toFixed(4)}</td>
        <td>${Number(q.quantity_contracts || 0).toFixed(2)}</td>
        <td>${esc(q.constituent_legs_count || 0)} legs</td>
      </tr>`).join('')
    : '<tr><td colspan="5" class="empty-note">No active RFQ information barriers.</td></tr>';

  // Recent Receipts
  const recs = (u.recent_receipts || []).slice().reverse();
  $('rec-count').textContent = `${recs.length} receipts`;
  $('tbl-receipts').innerHTML = recs.length
    ? recs.slice(0, 25).map(r => `<tr>
        <td>${esc(r.policy_id)}</td>
        <td><span class="badge b-pillar">${esc(r.strategy_family)}</span></td>
        <td><span class="badge ${r.accepted ? 'b-ok' : 'b-err'}">${esc(r.status)}</span></td>
        <td>${fmtUsd(r.expected_settlement_floor_usd || 0)}</td>
        <td>${fmtUsd(r.realized_or_simulated_pnl_usd || 0)}</td>
        <td>${fmtUsd(r.upfront_fees_usd || 0)}</td>
        <td>${fmtUsd(r.buying_power_used_usd || 0)}</td>
        <td>${esc(r.block_reason || (r.dry_run ? 'paper_only' : 'live'))}</td>
      </tr>`).join('')
    : '<tr><td colspan="8" class="empty-note">No Stage 3 receipts yet (run python -m semarb.live.universal_executor --mode paper).</td></tr>';

  renderEquityChart(payload.equity_history || []);
}

async function poll() {
  try {
    const r = await fetch('/api/state', {cache: 'no-store'});
    if (!r.ok) throw new Error('HTTP ' + r.status);
    const payload = await r.json();
    renderDashboard(payload);
  } catch (e) {
    $('dot-health').className = 'dot dead';
    $('pill-sync').textContent = 'RECONNECTING...';
  }
}

async function emergencyCancelAll(resume) {
  const prompt = resume ? 'Resume the previously authorized cancellation?' :
    'Authorize a new cancellation of the open orders found on Polymarket US and Kalshi?';
  if (!confirm(prompt)) return;
  const key = resume ? sessionStorage.getItem('cancel-decision') : crypto.randomUUID();
  if (!key) return;
  sessionStorage.setItem('cancel-decision', key);
  $('resume-cancel').hidden = false;
  try {
    const r = await fetch('/api/cancel-all', {
      method: 'POST',
      headers: {'Content-Type': 'application/json'},
      body: JSON.stringify({confirm: 'CANCEL_ALL', authorization_id: key}),
    });
    const d = await r.json();
    if (!r.ok) throw new Error(d.error || 'HTTP ' + r.status);
    const venues = [d.pmus, d.kalshi].filter(v => v && v !== 'skipped');
    const orders = venues.flatMap(v => v.orders || []);
    const errors = venues.filter(v => v.selection_error).map(v => v.selection_error);
    const open = orders.filter(o => !o.order_reconciled).length;
    if (!open && sessionStorage.getItem('cancel-decision') === key) {
      sessionStorage.removeItem('cancel-decision');
      $('resume-cancel').hidden = true;
    }
    showToast(orders.length + ' orders selected, ' + open + ' awaiting reconciliation.' +
      (errors.length ? ' Selection incomplete. A new cancellation can select additional orders. ' + errors.join(' ') : ''));
    poll();
  } catch (e) {
    showToast('Cancel-All failed: ' + e.message);
  }
}

$('resume-cancel').hidden = !sessionStorage.getItem('cancel-decision');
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
            return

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
            if not isinstance(body, dict) or body.get("confirm") != "CANCEL_ALL":
                self._send_bytes(
                    json.dumps({"ok": False, "error": "confirmation_required"}).encode("utf-8"),
                    "application/json",
                    status=HTTPStatus.BAD_REQUEST,
                )
                return
            key = body.get("authorization_id")
            if not isinstance(key, str) or not key.strip():
                self._send_bytes(b'{"error":"authorization_id_required"}', "application/json", status=HTTPStatus.BAD_REQUEST)
                return
            try:
                res = execute_emergency_cancel_all(key, data_dir)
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
    print(f"SemArb Stage 3 Dashboard serving on http://{host}:{port} (data={d_dir})", flush=True)
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        pass
    finally:
        server.server_close()


def main() -> None:
    parser = argparse.ArgumentParser(description="SemArb Stage 3 live real-time web app dashboard.")
    parser.add_argument("--host", default="127.0.0.1")
    parser.add_argument("--port", type=int, default=8765)
    args = parser.parse_args()
    serve_dashboard(host=args.host, port=args.port)


if __name__ == "__main__":
    main()
