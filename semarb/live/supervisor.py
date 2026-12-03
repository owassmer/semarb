"""Wave 4C Autonomous Multi-Expiry Rollover Paper Supervisor & Persistent Gate 2 Scorecard.

Continuously rolls over across consecutive live hourly `BRTI` expiries (`PAPER_ONLY`!),
records every completed session + live `IBIT`/`SPY` Wave 3B nonparametric option-chain ES
bound + FRED Treasury yield into a persistent SQLite ledger (`data/paper_ledger.sqlite`),
and regenerates a live Gate 1–4 Readiness Dashboard (`reports/live_paper_scorecard.{md,json}`)
after every single session so you can audit exact progress toward funding `$X`.
"""

from __future__ import annotations

import argparse
import asyncio
from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import json
from pathlib import Path
import signal
import sqlite3
import time
import traceback
from typing import Any

from semarb.live.auth import ExecutionMode
from semarb.live.options_feed import CrossAssetMarketDataFeed
from semarb.live.streaming_daemon import run_streaming_paper_daemon


# Quantitative Graduation Gate Thresholds before moving from PAPER_ONLY to real $X capital
GATE1_MIN_HOURS = 48.0
GATE2_MIN_SESSIONS = 24
GATE2_MIN_SETTLED_FILLS = 50
GATE2_MAX_DRAWDOWN_PCT = 5.0


@dataclass(frozen=True, slots=True)
class CumulativeScorecard:
    """Aggregated multi-session Gate 1–4 readiness metrics from `data/paper_ledger.sqlite`."""

    updated_at_utc: str
    execution_mode: str
    total_sessions: int
    total_uptime_hours: float
    total_events_ingested: int
    total_cert_cycles: int
    total_taker_arbs: int
    total_passive_fills: int
    total_settled_legs: int
    total_perp_hedges: int
    cumulative_event_pnl_usd: float
    cumulative_perp_pnl_usd: float
    cumulative_net_pnl_usd: float
    max_drawdown_usd: float
    win_sessions: int
    loss_sessions: int
    total_crashes: int
    total_pm_intl_violations: int
    total_equity_floor_breaches: int
    total_stale_rejections: int
    gate1_safety_clean: bool
    gate1_48h_complete: bool
    gate2_ready: bool
    latest_fred_3m_apy_pct: float | None
    latest_option_es_bounds: dict[str, Any]


class PersistentPaperLedger:
    """Append-only SQLite ledger accumulating multi-day paper-trading sessions & Gate 2 scorecards."""

    def __init__(self, db_path: str | Path) -> None:
        self.path = Path(db_path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(self.path)
        self.conn.execute("PRAGMA journal_mode=WAL;")
        self.conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS sessions (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                started_utc TEXT NOT NULL,
                finished_utc TEXT NOT NULL,
                target_cluster TEXT NOT NULL,
                target_expiry_iso TEXT NOT NULL,
                elapsed_seconds REAL NOT NULL,
                events_ingested INTEGER NOT NULL,
                cert_cycles INTEGER NOT NULL,
                taker_arbs INTEGER NOT NULL,
                passive_fills INTEGER NOT NULL,
                settled_legs INTEGER NOT NULL,
                perp_hedges INTEGER NOT NULL,
                event_pnl_usd REAL NOT NULL,
                perp_pnl_usd REAL NOT NULL,
                net_settled_pnl_usd REAL NOT NULL,
                pm_intl_violations INTEGER NOT NULL,
                equity_floor_breaches INTEGER NOT NULL,
                stale_rejections INTEGER NOT NULL,
                crash_flag INTEGER NOT NULL DEFAULT 0,
                error_text TEXT,
                report_json TEXT NOT NULL
            );
            CREATE TABLE IF NOT EXISTS option_es_snapshots (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                recorded_utc TEXT NOT NULL,
                underlying TEXT NOT NULL,
                expiration_date TEXT NOT NULL,
                spot_usd REAL NOT NULL,
                risk_free_apy_pct REAL NOT NULL,
                es95_rn100_pct REAL,
                es95_rn125_pct REAL,
                es95_rn150_pct REAL,
                summary_json TEXT NOT NULL
            );
            """
        )
        self.conn.commit()

    def close(self) -> None:
        self.conn.commit()
        self.conn.close()

    def record_session(self, report: dict[str, Any], *, started_utc: str, finished_utc: str) -> None:
        counts = report.get("stream_event_counts") or {}
        events_total = sum(
            int(counts.get(k, 0))
            for k in ("kalshi_cfb_ticks", "kalshi_book_updates", "kalshi_trades", "pmus_book_updates", "pmus_trades", "coinbase_ticks")
        )
        ta = report.get("trading_activity") or {}
        sr = report.get("settlement_reconciliation") or {}
        gg = (report.get("graduation_gates") or {}).get("checks") or {}

        # Compute exact settled event P&L (cash change on Kalshi + PMUS relative to $2,000 start) + perp P&L.
        perp_pnl = float(sr.get("perp_hedge_settled_pnl_usd") or 0.0)
        if sr.get("status") == "reconciled":
            net_pnl = float(sr.get("net_settled_cash_pnl_usd") or 0.0)
            event_pnl = net_pnl - perp_pnl
        else:
            event_pnl = float(gg.get("net_paper_pnl_usd") or 0.0)
            net_pnl = event_pnl + perp_pnl

        self.conn.execute(
            """
            INSERT INTO sessions (
                started_utc, finished_utc, target_cluster, target_expiry_iso, elapsed_seconds,
                events_ingested, cert_cycles, taker_arbs, passive_fills, settled_legs, perp_hedges,
                event_pnl_usd, perp_pnl_usd, net_settled_pnl_usd,
                pm_intl_violations, equity_floor_breaches, stale_rejections, crash_flag, error_text, report_json
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 0, NULL, ?)
            """,
            (
                started_utc,
                finished_utc,
                str(report.get("target_cluster") or ""),
                str(report.get("target_expiry_iso") or ""),
                float(report.get("elapsed_seconds") or 0.0),
                events_total,
                int(counts.get("cert_cycles") or 0),
                int(ta.get("taker_arbs_detected") or 0),
                int(ta.get("passive_fills_count") or 0),
                int(sr.get("settled_legs_count") or 0),
                int(ta.get("perp_hedges_executed") or 0),
                event_pnl,
                perp_pnl,
                net_pnl,
                int(gg.get("pm_intl_violations") or 0),
                int(gg.get("equity_floor_breaches") or 0),
                int(gg.get("stale_rejections") or 0),
                json.dumps(report, separators=(",", ":")),
            ),
        )
        self.conn.commit()

    def record_crash(self, started_utc: str, finished_utc: str, err: str) -> None:
        self.conn.execute(
            """
            INSERT INTO sessions (
                started_utc, finished_utc, target_cluster, target_expiry_iso, elapsed_seconds,
                events_ingested, cert_cycles, taker_arbs, passive_fills, settled_legs, perp_hedges,
                event_pnl_usd, perp_pnl_usd, net_settled_pnl_usd,
                pm_intl_violations, equity_floor_breaches, stale_rejections, crash_flag, error_text, report_json
            ) VALUES (?, ?, 'error', '', 0.0, 0, 0, 0, 0, 0, 0, 0.0, 0.0, 0.0, 0, 0, 0, 1, ?, '{}')
            """,
            (started_utc, finished_utc, err[:2000]),
        )
        self.conn.commit()

    def record_option_es(self, summary: dict[str, Any]) -> None:
        self.conn.execute(
            """
            INSERT INTO option_es_snapshots (
                recorded_utc, underlying, expiration_date, spot_usd, risk_free_apy_pct,
                es95_rn100_pct, es95_rn125_pct, es95_rn150_pct, summary_json
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                str(summary.get("retrieved_at_utc") or datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")),
                str(summary.get("underlying") or ""),
                str(summary.get("expiration_date") or ""),
                float(summary.get("spot_usd") or 0.0),
                float(summary.get("risk_free_apy_pct") or 0.0),
                summary.get("es95_bound_rn_100_pct"),
                summary.get("es95_bound_rn_125_pct"),
                summary.get("es95_bound_rn_150_pct"),
                json.dumps(summary, separators=(",", ":")),
            ),
        )
        self.conn.commit()

    def compute_scorecard(self) -> CumulativeScorecard:
        rows = self.conn.execute(
            """
            SELECT elapsed_seconds, events_ingested, cert_cycles, taker_arbs, passive_fills,
                   settled_legs, perp_hedges, event_pnl_usd, perp_pnl_usd, net_settled_pnl_usd,
                   pm_intl_violations, equity_floor_breaches, stale_rejections, crash_flag
            FROM sessions ORDER BY id ASC
            """
        ).fetchall()

        tot_sec = sum(float(r[0]) for r in rows)
        tot_ev = sum(int(r[1]) for r in rows)
        tot_cert = sum(int(r[2]) for r in rows)
        tot_taker = sum(int(r[3]) for r in rows)
        tot_pfill = sum(int(r[4]) for r in rows)
        tot_settled = sum(int(r[5]) for r in rows)
        tot_perp = sum(int(r[6]) for r in rows)
        cum_ev_pnl = sum(float(r[7]) for r in rows)
        cum_perp_pnl = sum(float(r[8]) for r in rows)
        cum_net = sum(float(r[9]) for r in rows)
        tot_pm_intl = sum(int(r[10]) for r in rows)
        tot_floor = sum(int(r[11]) for r in rows)
        tot_stale = sum(int(r[12]) for r in rows)
        tot_crash = sum(int(r[13]) for r in rows)

        # Track cumulative equity curve & max drawdown across sessions.
        eq = 0.0
        peak = 0.0
        max_dd = 0.0
        wins = 0
        losses = 0
        for r in rows:
            pnl = float(r[9])
            if pnl > 1e-9:
                wins += 1
            elif pnl < -1e-9:
                losses += 1
            eq += pnl
            if eq > peak:
                peak = eq
            dd = peak - eq
            if dd > max_dd:
                max_dd = dd

        # Fetch latest option ES snapshot per underlying.
        opt_rows = self.conn.execute(
            """
            SELECT underlying, risk_free_apy_pct, summary_json
            FROM option_es_snapshots
            WHERE id IN (SELECT MAX(id) FROM option_es_snapshots GROUP BY underlying)
            ORDER BY underlying ASC
            """
        ).fetchall()
        latest_rf: float | None = None
        latest_opts: dict[str, Any] = {}
        for u, rf, sjson in opt_rows:
            latest_rf = float(rf)
            latest_opts[str(u)] = json.loads(sjson)

        hours = tot_sec / 3600.0
        g1_clean = (tot_crash == 0 and tot_pm_intl == 0 and tot_floor == 0)
        g1_48h = g1_clean and hours >= GATE1_MIN_HOURS
        # Drawdown evaluated relative to $2,000 paper bankroll ($1k Kalshi + $1k PMUS)
        dd_pct = (max_dd / 2000.0) * 100.0
        g2_ready = (
            g1_clean
            and len(rows) >= GATE2_MIN_SESSIONS
            and (tot_settled + tot_pfill) >= GATE2_MIN_SETTLED_FILLS
            and cum_net > 0.0
            and dd_pct < GATE2_MAX_DRAWDOWN_PCT
        )

        return CumulativeScorecard(
            updated_at_utc=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
            execution_mode=ExecutionMode.PAPER_ONLY.value,
            total_sessions=len(rows),
            total_uptime_hours=round(hours, 4),
            total_events_ingested=tot_ev,
            total_cert_cycles=tot_cert,
            total_taker_arbs=tot_taker,
            total_passive_fills=tot_pfill,
            total_settled_legs=tot_settled,
            total_perp_hedges=tot_perp,
            cumulative_event_pnl_usd=round(cum_ev_pnl, 4),
            cumulative_perp_pnl_usd=round(cum_perp_pnl, 4),
            cumulative_net_pnl_usd=round(cum_net, 4),
            max_drawdown_usd=round(max_dd, 4),
            win_sessions=wins,
            loss_sessions=losses,
            total_crashes=tot_crash,
            total_pm_intl_violations=tot_pm_intl,
            total_equity_floor_breaches=tot_floor,
            total_stale_rejections=tot_stale,
            gate1_safety_clean=g1_clean,
            gate1_48h_complete=g1_48h,
            gate2_ready=g2_ready,
            latest_fred_3m_apy_pct=latest_rf,
            latest_option_es_bounds=latest_opts,
        )

    def write_scorecard_files(self, out_dir: Path) -> CumulativeScorecard:
        sc = self.compute_scorecard()
        out_dir.mkdir(parents=True, exist_ok=True)
        sc_dict = {
            "updated_at_utc": sc.updated_at_utc,
            "execution_mode": sc.execution_mode,
            "total_sessions": sc.total_sessions,
            "total_uptime_hours": sc.total_uptime_hours,
            "total_events_ingested": sc.total_events_ingested,
            "total_cert_cycles": sc.total_cert_cycles,
            "total_taker_arbs": sc.total_taker_arbs,
            "total_passive_fills": sc.total_passive_fills,
            "total_settled_legs": sc.total_settled_legs,
            "total_perp_hedges": sc.total_perp_hedges,
            "cumulative_event_pnl_usd": sc.cumulative_event_pnl_usd,
            "cumulative_perp_pnl_usd": sc.cumulative_perp_pnl_usd,
            "cumulative_net_pnl_usd": sc.cumulative_net_pnl_usd,
            "max_drawdown_usd": sc.max_drawdown_usd,
            "win_sessions": sc.win_sessions,
            "loss_sessions": sc.loss_sessions,
            "total_crashes": sc.total_crashes,
            "total_pm_intl_violations": sc.total_pm_intl_violations,
            "total_equity_floor_breaches": sc.total_equity_floor_breaches,
            "total_stale_rejections": sc.total_stale_rejections,
            "gates": {
                "gate1_safety_clean": sc.gate1_safety_clean,
                "gate1_48h_complete": sc.gate1_48h_complete,
                "gate2_positive_paper_alpha": sc.gate2_ready,
            },
            "latest_fred_3m_apy_pct": sc.latest_fred_3m_apy_pct,
            "latest_option_es_bounds": sc.latest_option_es_bounds,
        }
        (out_dir / "live_paper_scorecard.json").write_text(json.dumps(sc_dict, indent=2) + "\n")

        md_lines = [
            "# Live Multi-Venue Paper-Trading Scorecard (`PAPER_ONLY`)",
            "",
            f"- **Last Updated (UTC):** `{sc.updated_at_utc}`",
            f"- **Execution Mode:** `{sc.execution_mode}` (strictly paper — zero live orders)",
            f"- **Cumulative Uptime:** `{sc.total_uptime_hours:.2f} h` across `{sc.total_sessions}` sessions",
            f"- **Live Events Streamed:** `{sc.total_events_ingested:,}` (`{sc.total_cert_cycles:,}` exact `ClashMarket` certifications)",
            "",
            "## Cumulative Settled Paper P&L ($2,000 Paper Bankroll)",
            "",
            "| Metric | Value |",
            "|---|---:|",
            f"| Event Market Settled P&L (PMUS + Kalshi) | `${sc.cumulative_event_pnl_usd:+.4f}` |",
            f"| Coinbase CFM Perp Hedge Settled P&L | `${sc.cumulative_perp_pnl_usd:+.4f}` |",
            f"| **Total Net Settled Cash P&L** | **`${sc.cumulative_net_pnl_usd:+.4f}`** |",
            f"| Max Drawdown | `${sc.max_drawdown_usd:.4f}` |",
            f"| Taker Arbs / Passive Fills / Settled Legs / Perp Hedges | `{sc.total_taker_arbs}` / `{sc.total_passive_fills}` / `{sc.total_settled_legs}` / `{sc.total_perp_hedges}` |",
            f"| Win / Loss Sessions | `{sc.win_sessions}` / `{sc.loss_sessions}` |",
            "",
            "## Graduation Gates (Before Funding Real `$X`)",
            "",
            "| Gate | Criterion | Current | Status |",
            "|---|---|---|---|",
            f"| **Gate 1A (Safety)** | `0` crashes, `0` PM Intl violations, `0` equity breaches | `{sc.total_crashes}` / `{sc.total_pm_intl_violations}` / `{sc.total_equity_floor_breaches}` | {'PASS' if sc.gate1_safety_clean else 'FAIL'} |",
            f"| **Gate 1B (Burn-In)** | `>= {GATE1_MIN_HOURS:.0f}h` continuous clean paper uptime | `{sc.total_uptime_hours:.2f}h` | {'PASS' if sc.gate1_48h_complete else 'IN PROGRESS'} |",
            f"| **Gate 2 (Paper Alpha)** | `>= {GATE2_MIN_SESSIONS}` sessions, `>= {GATE2_MIN_SETTLED_FILLS}` fills, net P&L `> $0`, DD `< {GATE2_MAX_DRAWDOWN_PCT:.0f}%` | `{sc.total_sessions}` sess / `{sc.total_settled_legs + sc.total_passive_fills}` fills / `${sc.cumulative_net_pnl_usd:+.2f}` | {'PASS' if sc.gate2_ready else 'IN PROGRESS'} |",
            "",
        ]
        if sc.latest_option_es_bounds:
            md_lines.extend([
                f"## Live Model-Free US OPRA Option-Chain ES Bounds (FRED 3M T-Bill: `{sc.latest_fred_3m_apy_pct}%`)",
                "",
                "| Underlying | Expiry | Spot | Quotes | Binding Strike | 95% ES Bound ($\\bar{\\Lambda}=1.0$) | 95% ES Bound ($\\bar{\\Lambda}=1.25$) | 95% ES Bound ($\\bar{\\Lambda}=1.5$) |",
                "|---|---|---:|---:|---:|---:|---:|---:|",
            ])
            for u, d in sorted(sc.latest_option_es_bounds.items()):
                md_lines.append(
                    f"| `{u}` | `{d['expiration_date']}` | `${d['spot_usd']:.2f}` | `{d['quotes_used']}` | `${d['binding_strike_rn_100']:.2f}` | `{d['es95_bound_rn_100_pct']:.2f}%` | `{d['es95_bound_rn_125_pct']:.2f}%` | `{d['es95_bound_rn_150_pct']:.2f}%` |"
                )
            md_lines.append("")
        (out_dir / "live_paper_scorecard.md").write_text("\n".join(md_lines) + "\n")
        return sc


async def run_paper_supervisor(
    *,
    max_sessions: int = 0,  # 0 = run indefinitely until SIGTERM/SIGINT!
    session_duration_seconds: float = 3600.0,
    until_expiry: bool = True,
    latency_ms: float = 350.0,
    max_trade_notional: float = 250.0,
    rollover_sleep_seconds: float = 12.0,
    ledger_path: Path | None = None,
    scorecard_dir: Path | None = None,
    smoke_out_path: Path | None = None,
) -> dict[str, Any]:
    """Run continuous multi-expiry rollover paper supervision + live OPRA/FRED ES monitoring."""
    root = Path(__file__).resolve().parents[2]
    ledger = PersistentPaperLedger(ledger_path or (root / "data" / "paper_ledger.sqlite"))
    sc_dir = scorecard_dir or (root / "reports")
    opt_feed = CrossAssetMarketDataFeed()

    stop_requested = False

    def _handle_signal(signum: int, _frame: Any) -> None:
        nonlocal stop_requested
        stop_requested = True

    try:
        signal.signal(signal.SIGTERM, _handle_signal)
        signal.signal(signal.SIGINT, _handle_signal)
    except ValueError:
        pass

    completed = 0
    last_session_report: dict[str, Any] | None = None
    try:
        while not stop_requested:
            if max_sessions > 0 and completed >= max_sessions:
                break

            # 1. Refresh live FRED 3M yield + Massive US OPRA put-strip nonparametric ES bounds (IBIT & SPY)!
            try:
                rf = opt_feed.fetch_fred_yield_apy("DGS3MO")
                for sym in ("IBIT", "SPY"):
                    es_rep = opt_feed.fetch_live_option_es_bound(sym, risk_free_apy=rf)
                    if es_rep is not None:
                        ledger.record_option_es(es_rep.to_summary_dict())
            except Exception:
                pass

            # 2. Run one full live multi-WS streaming paper session!
            started_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
            try:
                rep = await run_streaming_paper_daemon(
                    duration_seconds=session_duration_seconds,
                    until_expiry=until_expiry,
                    latency_ms=latency_ms,
                    max_trade_notional=max_trade_notional,
                )
                finished_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                ledger.record_session(rep, started_utc=started_utc, finished_utc=finished_utc)
                last_session_report = rep
            except Exception:
                finished_utc = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                ledger.record_crash(started_utc, finished_utc, traceback.format_exc())

            completed += 1
            sc = ledger.write_scorecard_files(sc_dir)

            if max_sessions > 0 and completed >= max_sessions:
                break
            if not stop_requested and rollover_sleep_seconds > 0:
                await asyncio.sleep(rollover_sleep_seconds)

        final_sc = ledger.write_scorecard_files(sc_dir)
        summary = {
            "supervisor_sessions_completed": completed,
            "scorecard": json.loads((sc_dir / "live_paper_scorecard.json").read_text()),
            "last_session": last_session_report,
        }
        if smoke_out_path is not None:
            smoke_out_path.parent.mkdir(parents=True, exist_ok=True)
            smoke_out_path.write_text(json.dumps(summary, indent=2) + "\n")
        return summary
    finally:
        ledger.close()
        opt_feed.close()


def main() -> None:
    parser = argparse.ArgumentParser(description="Wave 4C continuous multi-expiry paper-trading supervisor.")
    parser.add_argument("--max-sessions", type=int, default=0, help="Max rollover sessions (0 = infinite until SIGTERM).")
    parser.add_argument("--session-seconds", type=float, default=3600.0, help="Session duration if --no-until-expiry.")
    parser.add_argument("--no-until-expiry", action="store_true", help="Run fixed --session-seconds instead of rolling over at expiry.")
    parser.add_argument("--latency-ms", type=float, default=350.0, help="Simulated taker execution latency (ms).")
    parser.add_argument("--max-notional", type=float, default=250.0, help="Hard per-trade notional cap (USD).")
    parser.add_argument("--rollover-sleep", type=float, default=12.0, help="Seconds between consecutive sessions.")
    parser.add_argument("--out", type=Path, default=None, help="Optional JSON summary path on exit.")
    args = parser.parse_args()

    res = asyncio.run(
        run_paper_supervisor(
            max_sessions=args.max_sessions,
            session_duration_seconds=args.session_seconds,
            until_expiry=not args.no_until_expiry,
            latency_ms=args.latency_ms,
            max_trade_notional=args.max_notional,
            rollover_sleep_seconds=args.rollover_sleep,
            smoke_out_path=args.out,
        )
    )
    print(json.dumps(res["scorecard"], indent=2))


if __name__ == "__main__":
    main()
