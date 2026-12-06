#!/usr/bin/env python3
"""Measure both sides of the SemArb ledger: attained (executor scoreboard) and available (recorded tape).

    .venv/bin/python .agents/skills/ledger/scripts/measure_ledger.py [--tape PATH] [--snapshot ID] [--state PATH]

Every source is opened read-only.
"""
import argparse
import json
import sqlite3
from datetime import datetime, timezone
from pathlib import Path

REPO = Path(__file__).resolve().parents[4]


def utc(ms):
    return datetime.fromtimestamp(ms / 1000, tz=timezone.utc).strftime("%m-%d %H:%M UTC")


def attained(state_path):
    state = json.loads(state_path.read_text())
    board = state.get("scoreboard", {})
    rows = [
        ("Exchange fills by the current executor", board.get("real_exchange_fills_count")),
        ("Completed trades", board.get("completed_trades_count")),
    ]
    for key in ("realized_strategy_cash_usd", "realized_pnl_usd", "median_capital_recovery_hours"):
        if key in board:
            rows.append((key, board[key]))
    return rows


def available(tape_path, snapshot_id):
    con = sqlite3.connect(f"file:{tape_path}?mode=ro", uri=True, timeout=60)
    if snapshot_id is None:
        snapshot_id, captured = con.execute(
            "select snapshot_id, captured_at_ms from snapshots order by captured_at_ms desc limit 1").fetchone()
    else:
        (captured,) = con.execute("select captured_at_ms from snapshots where snapshot_id=?", (snapshot_id,)).fetchone()
    rows = []

    n, contracts, premium, t0, t1, combos = con.execute(
        "select count(*), sum(qty_decimal), sum(price*qty_decimal), min(executed_at_ms), max(executed_at_ms),"
        " count(distinct combo_symbol) from rfq_trades").fetchone()
    hours = (t1 - t0) / 3_600_000
    sides = con.execute(
        "select aggressor_side, count(*), sum(price*qty_decimal) from rfq_trades group by 1 order by 2 desc").fetchall()
    side_text = "; ".join(f"{side}: {count:,} prints, ${usd:,.0f}" for side, count, usd in sides)
    rows.append(("Customer combo flow on PMUS",
                 f"${premium:,.0f} of premium on {contracts / 1e6:,.2f}M contracts across {n:,} prints and "
                 f"{combos:,} distinct combos in {hours:.1f} hours ({utc(t0)} to {utc(t1)}). {side_text}"))

    open_n, cash, qty, legs = con.execute(
        "select count(*), sum(cash_order_qty), sum(order_qty_contracts), avg(leg_count) from rfqs where snapshot_id=?",
        (snapshot_id,)).fetchone()
    rows.append(("Open customer requests on PMUS",
                 f"{open_n:,} open RFQs requesting ${cash or 0:,.0f} and {qty or 0:,.0f} contracts, "
                 f"{legs or 0:.1f} legs on average"))

    for venue, total, two_sided, bid_usd, ask_usd in con.execute(
            "select venue, count(*), sum(bid is not null and ask is not null), sum(coalesce(bid,0)*bid_qty),"
            " sum(coalesce(ask,0)*ask_qty) from markets where snapshot_id=? group by venue order by venue",
            (snapshot_id,)):
        rows.append((f"Resting size at the touch, {venue}",
                     f"${(bid_usd + ask_usd) / 1e6:,.2f}M (bid side ${bid_usd / 1e6:,.2f}M, ask side "
                     f"${ask_usd / 1e6:,.2f}M) across {two_sided:,} two-sided markets of {total:,} quoted"))
    con.close()
    return snapshot_id, captured, rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tape", type=Path, default=REPO / "data/tapes/universal_shadow_24h.sqlite")
    parser.add_argument("--state", type=Path, default=REPO / "data/universal_executor_state.json")
    parser.add_argument("--snapshot", help="capture id; defaults to the latest in the tape")
    args = parser.parse_args()

    print(f"**Attained.** Source: {args.state.relative_to(REPO)}\n")
    print("| Measure | Value |\n|---|---|")
    for name, value in attained(args.state):
        print(f"| {name} | {value} |")

    snapshot_id, captured, rows = available(args.tape, args.snapshot)
    print(f"\n**Available.** Source: {args.tape.relative_to(REPO)}, capture `{snapshot_id}` ({utc(captured)})\n")
    print("| Measure | Value |\n|---|---|")
    for name, value in rows:
        print(f"| {name} | {value} |")


if __name__ == "__main__":
    main()
