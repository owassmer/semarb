"""Read-only cursor backfill of public transactions and RFQ terms for the tape's time span."""

import argparse
import json
from datetime import datetime
from pathlib import Path
import sqlite3
import time

from semarb.live.auth import ExecutionMode, load_credentials
from semarb.universe.ingestor import UniversalMarketIngestor


def millis(stamp):
    return int(datetime.fromisoformat(stamp.replace("Z", "+00:00")).timestamp() * 1000)


def amount(value):
    if isinstance(value, dict):
        value = value.get("value")
    return float(value) if value is not None else None


def collect(kind, out, earliest, status=None):
    conn = sqlite3.connect(out / "public.sqlite", timeout=60)
    conn.execute("pragma journal_mode=wal")
    conn.executescript("""
        create table if not exists trades(id text primary key, symbol text, ts integer, price real, qty real, side text);
        create table if not exists inquiries(id text primary key, symbol text, ts integer, legs text, qty real, cash real);
    """)
    client = UniversalMarketIngestor(creds=load_credentials(execution_mode=ExecutionMode.PAPER_ONLY))
    cursor = None
    seen = set()
    pages = 0
    count = 0
    path = "/v1/rfqs/trades" if kind == "trades" else "/v1/rfqs"
    low = None
    while True:
        args = {"limit": 100}
        if status:
            args["status"] = status
        if cursor:
            args["cursor"] = cursor
        for retry in range(7):
            code, payload = client._pmus_api_get(path, args)
            if code == 200:
                break
            time.sleep(min(30, 2**retry))
        if code != 200:
            reason = f"HTTP {code}"
            break
        rows = payload.get(kind) or []
        times = []
        for row in rows:
            if kind == "trades":
                stamp = millis(row["executedTime"])
                conn.execute(
                    "insert or ignore into trades values (?,?,?,?,?,?)",
                    (
                        row["tradeId"],
                        row["symbol"],
                        stamp,
                        amount(row["price"]),
                        amount(row.get("qtyDecimal") or row.get("qty")),
                        row.get("aggressorSide"),
                    ),
                )
            else:
                stamp = millis(row["createdTime"])
                legs = [[leg.get("symbol"), leg.get("side")] for leg in row.get("comboLegs", [])]
                conn.execute(
                    "insert or ignore into inquiries values (?,?,?,?,?,?)",
                    (
                        row["id"],
                        row["symbol"],
                        stamp,
                        json.dumps(legs),
                        amount(row.get("orderQty")),
                        amount(row.get("cashOrderQty")),
                    ),
                )
            times.append(stamp)
        conn.commit()
        count += len(rows)
        pages += 1
        low = min(times) if times else low
        cursor = payload.get("cursor")
        if pages % 25 == 0:
            print(kind, pages, low, flush=True)
        if not cursor or not rows:
            reason = "venue cursor exhausted"
            break
        if cursor in seen:
            reason = "venue cursor repeated"
            break
        if times and max(times) < earliest:
            reason = "entire page predates requested period"
            break
        seen.add(cursor)
        time.sleep(0.16)
    result = dict(
        pages=pages, rows=count, oldest_last_page=low, stop=reason, retrieved_ms=int(time.time() * 1000)
    )
    print(result, flush=True)
    (out / (kind + (status or "") + ".json")).write_text(json.dumps(result, indent=2))
    conn.close()


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("kind", choices=["trades", "rfqs"])
    parser.add_argument("directory", type=Path)
    parser.add_argument("earliest", type=int)
    parser.add_argument("--status")
    args = parser.parse_args()
    collect(args.kind, args.directory, args.earliest, args.status)
