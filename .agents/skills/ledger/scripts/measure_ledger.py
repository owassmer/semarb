#!/usr/bin/env python3
"""Measure both sides of the SemArb ledger: attained (executor scoreboard) and available (recorded tape).

    .venv/bin/python .agents/skills/ledger/scripts/measure_ledger.py [--tape PATH] [--snapshot ID] [--state PATH]

Every source is opened read-only. A tape stored compressed as FILE.sqlite.zst is read from
FILE.sqlite, which `.agents/tools/zstd_pack.py unpack` restores beside it.
"""
import argparse
import bisect
import collections
import io
import json
import sqlite3
import urllib.request
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path

try:
    import zstandard
except ImportError:  # pragma: no cover
    zstandard = None

REPO = Path(__file__).resolve().parents[4]

# Pinned closed segment windows in data/records/ for reproducible ledger runs.
# PID 32558 (3 closed segments, 2026-12-06 23:55:00Z .. 2026-12-07 01:02:53Z, 1.131 hr):
# continuous Kalshi ws/v2:trade + market_lifecycle_v2, PMUS ws/markets:trades + ws/private:rfq (1-in-20 keeps/counts) + leg-books.
PINNED_PID_32558 = (
    "records-1796601300048574000.jsonl.zst",
    "records-1796602601983480000.jsonl.zst",
    "records-1796603957592204000.jsonl.zst",
)
# Full closed Era A + PID 32558 continuous tape (35 closed segments; excludes separate PID 41059 pmus-books recorder).
PINNED_ALL_CLOSED_FIRST = "records-1796545630513333000.jsonl.zst"
PINNED_ALL_CLOSED_LAST = "records-1796603957592204000.jsonl.zst"
PINNED_PMUS_BOOKS_CLOSED = ("records-1796602592005972000.jsonl.zst",)
# PID 67618 (5 closed segments, 2026-12-07 01:02:53Z .. 03:39:22Z, 2.608 hr):
# continuous Kalshi ws/v2:cfbenchmarks_value (23 indices) + ws/v2:trade + market_lifecycle_v2 + milestone_updated + cover_market_lifecycle + PMUS trades/rfq.
PINNED_PID_67618 = (
    "records-1796605373832132000.jsonl.zst",
    "records-1796606874247601000.jsonl.zst",
    "records-1796608720219717000.jsonl.zst",
    "records-1796610550734682000.jsonl.zst",
    "records-1796612481242488000.jsonl.zst",
)


def utc(ms):
    return datetime.fromtimestamp(ms / 1000, tz=timezone.utc).strftime("%m-%d %H:%M UTC")


def attained(state_path):
    state = json.loads(state_path.read_text())
    board = state.get("scoreboard", {})
    rows = [
        ("Realized strategy cash", board.get("live_net_strategy_pnl_usd")),
        ("Exchange fills by the current executor", board.get("real_exchange_fills_count")),
        ("Completed trades", board.get("completed_trades_count")),
        ("Mean capital recovery hours", board.get("mean_hours_to_cash_recovery")),
    ]
    return rows


def sqlite_file(tape):
    """The SQLite file of a tape: itself, or for FILE.sqlite.zst the restored FILE.sqlite."""
    if tape.suffix != ".zst":
        return tape
    restored = tape.with_suffix("")
    if not restored.exists():
        raise SystemExit(f"{tape} is stored compressed; restore it first with\n"
                         f"  .venv/bin/python .agents/tools/zstd_pack.py unpack {tape}")
    return restored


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
    if n:
        hours = (t1 - t0) / 3_600_000
        window = f"{hours:.1f} hours" if hours >= 1 else f"{(t1 - t0) / 1000:.1f} seconds"
        sides = con.execute(
            "select aggressor_side, count(*), sum(price*qty_decimal) from rfq_trades group by 1 order by 2 desc").fetchall()
        side_text = ". ".join(f"{side} had {count:,} prints and ${usd:,.0f}" for side, count, usd in sides)
        rows.append(("Customer combo flow on PMUS",
                     f"${premium:,.0f} of premium on {contracts / 1e6:,.2f}M contracts across {n:,} prints and "
                     f"{combos:,} distinct combos in {window} ({utc(t0)} to {utc(t1)}). {side_text}."))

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

    book_columns = {row[1] for row in con.execute("pragma table_info(markets)")}
    snapshot_columns = {row[1] for row in con.execute("pragma table_info(snapshots)")}
    if {"book_json", "has_l2"} <= book_columns and "available_at_ms" in snapshot_columns:
        for venue, books, levels, deeper, publication in con.execute(
            """with depth as (
                select m.venue, s.available_at_ms,
                       json_array_length(m.book_json,'$.bids') as bids,
                       json_array_length(m.book_json,'$.asks') as asks
                from markets m join snapshots s using (snapshot_id)
                where m.snapshot_id=? and m.has_l2=1
                  and json_extract(m.book_json,'$.received_at_ms')<=s.available_at_ms
            )
            select venue, count(*), sum(bids+asks), sum(max(0,bids-1)+max(0,asks-1)), available_at_ms
            from depth group by venue, available_at_ms order by venue""", (snapshot_id,)):
            rows.append((f"Receipt-stamped native depth, {venue}",
                         f"{books:,} books with {levels:,} levels, including {deeper:,} behind the touch "
                         f"({utc(publication)})"))
    con.close()
    return snapshot_id, captured, rows


def _iso_to_ns(ts: str) -> int | None:
    if not ts:
        return None
    try:
        s = ts.rstrip("Z")
        if "." in s:
            head, frac = s.split(".", 1)
            frac = (frac + "000000")[:6]
            s = f"{head}.{frac}"
        dt = datetime.fromisoformat(s + "+00:00")
        return int(dt.timestamp() * 1_000_000_000)
    except Exception:
        return None


def _utc_ns(ns: int) -> str:
    return datetime.fromtimestamp(ns / 1_000_000_000, tz=timezone.utc).strftime("%m-%d %H:%M:%S UTC")


def _select_segments(
    records_dir: Path, window: str, allow_partial: bool = False
) -> tuple[list[Path], list[str]]:
    """Select segments for a pinned window and check manifest completeness.

    Refuses missing pinned segments by default (`allow_partial=False`) so a partial directory
    cannot masquerade as a complete pinned window. When `allow_partial=True`, returns the missing
    filenames explicitly so coverage stays positively open.
    """
    all_segs = sorted(records_dir.glob("records-*.jsonl.zst"))
    pinned: tuple[str, ...] | None = None
    if window == "pid32558":
        pinned = PINNED_PID_32558
    elif window == "pmus_books":
        pinned = PINNED_PMUS_BOOKS_CLOSED
    elif window == "pid67618":
        pinned = PINNED_PID_67618
    elif window == "all35":
        excluded = set(PINNED_PMUS_BOOKS_CLOSED)
        selected = [
            p for p in all_segs
            if PINNED_ALL_CLOSED_FIRST <= p.name <= PINNED_ALL_CLOSED_LAST and p.name not in excluded
        ]
        missing: list[str] = []
        for req in (PINNED_ALL_CLOSED_FIRST, PINNED_ALL_CLOSED_LAST):
            if not (records_dir / req).exists():
                missing.append(req)
        if (missing or len(selected) != 35) and not allow_partial:
            raise SystemExit(
                f"incomplete pinned window 'all35' in {records_dir}: "
                f"found {len(selected)}/35 segments (missing boundary files: {missing}); "
                "pass --allow-partial-window to measure the open subset explicitly"
            )
        return selected, missing
    else:
        raise SystemExit(f"unknown --records-window {window!r}")

    present: list[Path] = []
    missing_names: list[str] = []
    for name in pinned:
        p = records_dir / name
        if p.exists():
            present.append(p)
        else:
            missing_names.append(name)
    if missing_names and not allow_partial:
        raise SystemExit(
            f"incomplete pinned window {window!r} in {records_dir}: "
            f"missing {len(missing_names)}/{len(pinned)} pinned segments: {missing_names}; "
            "pass --allow-partial-window to measure the open subset explicitly"
        )
    return present, missing_names


def _iter_record_tape(segments: list[Path]):
    """Stream parsed JSON records from .jsonl.zst segments without decompressing to disk.

    Uses read_across_frames=True so multi-frame segments (e.g. records-1796545630513333000.jsonl.zst)
    are read in full and open segments stop cleanly at their last flushed zstd block.
    Every line is parsed as JSON; no raw-string substring matching is used.
    """
    if zstandard is None:
        raise SystemExit("zstandard is required to stream data/records/*.jsonl.zst")
    for seg in segments:
        with open(seg, "rb") as fh:
            reader = io.TextIOWrapper(
                zstandard.ZstdDecompressor().stream_reader(fh, read_across_frames=True),
                encoding="utf-8",
            )
            for line in reader:
                try:
                    rec = json.loads(line)
                except (json.JSONDecodeError, zstandard.ZstdError):
                    break
                yield seg.name, rec


class _KalshiTradeFlow:
    def __init__(self) -> None:
        self.t0: int | None = None
        self.t1: int | None = None
        self.seg_spans: dict[str, list[int]] = {}
        self.n = 0
        self.contracts = Decimal(0)
        self.taker_usd = Decimal(0)
        self.yes_usd = Decimal(0)
        self.markets: set[str] = set()

    def feed(self, seg_name: str, rec) -> None:
        if not isinstance(rec, list) or len(rec) < 5:
            return
        wall, _, origin, chan, text = rec
        if origin != "kalshi" or chan != "ws/v2:trade":
            return
        obj = json.loads(text)
        if obj.get("type") != "trade":
            return
        self.t0 = wall if self.t0 is None or wall < self.t0 else self.t0
        self.t1 = wall if self.t1 is None or wall > self.t1 else self.t1
        sp = self.seg_spans.get(seg_name)
        if sp is None:
            self.seg_spans[seg_name] = [wall, wall]
        else:
            if wall < sp[0]:
                sp[0] = wall
            if wall > sp[1]:
                sp[1] = wall
        msg = obj["msg"]
        cnt = Decimal(msg["count_fp"])
        yp = Decimal(msg["yes_price_dollars"])
        np = Decimal(msg["no_price_dollars"])
        self.n += 1
        self.contracts += cnt
        self.taker_usd += (yp if msg["taker_side"] == "yes" else np) * cnt
        self.yes_usd += yp * cnt
        self.markets.add(msg["market_ticker"])

    def result(self) -> dict:
        hours = sum(max(0, b - a) for a, b in self.seg_spans.values()) / 3.6e12
        wall_hours = ((self.t1 - self.t0) / 3.6e12) if (self.t0 is not None and self.t1 is not None and self.t1 > self.t0) else 0.0
        return {
            "t0_ns": self.t0,
            "t1_ns": self.t1,
            "hours": hours,
            "wall_hours": wall_hours,
            "active_segments": len(self.seg_spans),
            "prints": self.n,
            "markets": len(self.markets),
            "contracts": float(self.contracts),
            "taker_cash_usd": float(self.taker_usd),
            "yes_notional_usd": float(self.yes_usd),
            "taker_usd_per_hr": float(self.taker_usd) / hours if hours else 0.0,
            "contracts_per_hr": float(self.contracts) / hours if hours else 0.0,
            "prints_per_hr": self.n / hours if hours else 0.0,
        }


def measure_kalshi_trade_flow(segments: list[Path]) -> dict:
    """Kalshi ws/v2:trade flow (taker cash outlay, par notional, contracts, prints per active capture hour).

    Native record confirming units (docs/local/audits/code-review/2026-12-07-field-readings.md §3.1):
      [1796601300484547000,1156655120147375,"kalshi","ws/v2:trade",
       "{\"type\":\"trade\",\"sid\":1,\"seq\":1,\"msg\":{\"trade_id\":\"072b7ae6-feb1-ae6e-fc75-423f4f91e633\",
        \"market_ticker\":\"KXNFLTD-26DEC06BUFNE-BUFJALLEN17-1\",\"yes_price_dollars\":\"0.4600\",
        \"no_price_dollars\":\"0.5400\",\"count_fp\":\"52.36\",\"taker_side\":\"yes\",
        \"taker_outcome_side\":\"yes\",\"taker_book_side\":\"bid\",\"is_block_trade\":false,
        \"ts\":1796601300,\"ts_ms\":1796601300473},\"sending_ts_ms\":1796601300474}\\n"]
    Units: yes_price_dollars + no_price_dollars == $1.0000/contract (1,664,784/1,664,784 verified);
    count_fp is contracts (2 dec). Taker cash outlay = yes_price*count_fp if taker_side=='yes' else
    no_price*count_fp; par notional = $1.00 * count_fp. Reports whole ws/v2:trade channel without
    relying on ticker-prefix string matching.
    """
    acc = _KalshiTradeFlow()
    for seg_name, rec in _iter_record_tape(segments):
        acc.feed(seg_name, rec)
    return acc.result()


class _PmusTradeFlow:
    def __init__(self) -> None:
        self.one = Decimal("1")
        self.public_all = {
            "t0": None, "t1": None, "seg_spans": {},
            "n": 0, "contracts": Decimal(0), "yes_usd": Decimal(0), "taker_usd": Decimal(0), "mkts": set(),
            "by_id": {}, "unkeyed": 0, "duplicate_ids": 0,
        }
        self.rfq_trade = {
            "t0": None, "t1": None, "seg_spans": {},
            "n": 0, "contracts": Decimal(0), "yes_usd": Decimal(0), "taker_usd": Decimal(0), "mkts": set(),
            "by_id": {}, "unkeyed": 0, "duplicate_ids": 0,
        }

    @staticmethod
    def _touch(b: dict, seg_name: str, wall: int) -> None:
        b["t0"] = wall if b["t0"] is None or wall < b["t0"] else b["t0"]
        b["t1"] = wall if b["t1"] is None or wall > b["t1"] else b["t1"]
        sp = b["seg_spans"].get(seg_name)
        if sp is None:
            b["seg_spans"][seg_name] = [wall, wall]
        else:
            if wall < sp[0]:
                sp[0] = wall
            if wall > sp[1]:
                sp[1] = wall

    def feed(self, seg_name: str, rec) -> None:
        if not isinstance(rec, list) or len(rec) < 5:
            return
        wall, _, origin, chan, text = rec
        if origin != "polymarket-us":
            return
        if chan == "ws/markets:trades":
            obj = json.loads(text)
            tr = obj.get("trade")
            if not tr:
                return
            b = self.public_all
            self._touch(b, seg_name, wall)
            px = Decimal(tr["price"]["value"])
            qty = Decimal(tr["quantity"]["value"])
            tside = tr["taker"]["side"]
            yes_v = px * qty
            taker_v = (px if tside == "ORDER_SIDE_BUY" else (self.one - px)) * qty
            b["n"] += 1
            b["contracts"] += qty
            b["yes_usd"] += yes_v
            b["taker_usd"] += taker_v
            b["mkts"].add(tr["marketSlug"])
            tid = tr.get("id")
            if isinstance(tid, str) and tid:
                if tid in b["by_id"]:
                    b["duplicate_ids"] += 1
                else:
                    b["by_id"][tid] = (qty, yes_v, taker_v)
            else:
                b["unkeyed"] += 1
        elif chan == "ws/private:rfq":
            obj = json.loads(text)
            ev = obj.get("rfqEvent")
            if not isinstance(ev, dict) or "rfqTrade" not in ev:
                return
            rt = ev["rfqTrade"].get("trade")
            if not rt:
                return
            b = self.rfq_trade
            self._touch(b, seg_name, wall)
            px = Decimal(rt["price"])
            qty = Decimal(rt["qtyDecimal"])
            agg = rt.get("aggressorSide")
            yes_v = px * qty
            taker_v = (px if agg == "SIDE_BUY" else (self.one - px)) * qty
            b["n"] += 1
            b["contracts"] += qty
            b["yes_usd"] += yes_v
            b["taker_usd"] += taker_v
            b["mkts"].add(rt["symbol"])
            tid = rt.get("tradeId")
            if isinstance(tid, str) and tid:
                if tid in b["by_id"]:
                    b["duplicate_ids"] += 1
                else:
                    b["by_id"][tid] = (qty, yes_v, taker_v)
            else:
                b["unkeyed"] += 1

    @staticmethod
    def _sum_partition(
        entries: list[tuple[Decimal, Decimal, Decimal]], hours: float
    ) -> dict:
        c = sum((x[0] for x in entries), Decimal(0))
        y = sum((x[1] for x in entries), Decimal(0))
        t = sum((x[2] for x in entries), Decimal(0))
        return {
            "hours": hours,
            "prints": len(entries),
            "contracts": float(c),
            "yes_notional_usd": float(y),
            "taker_cash_usd": float(t),
            "yes_usd_per_hr": float(y) / hours if hours else 0.0,
            "taker_usd_per_hr": float(t) / hours if hours else 0.0,
        }

    def result(self) -> dict:
        out: dict = {}
        for k, s in (("public_all", self.public_all), ("rfq_trade", self.rfq_trade)):
            hours = sum(max(0, b - a) for a, b in s["seg_spans"].values()) / 3.6e12
            out[k] = {
                "t0_ns": s["t0"],
                "t1_ns": s["t1"],
                "hours": hours,
                "active_segments": len(s["seg_spans"]),
                "prints": s["n"],
                "unique_ids": len(s["by_id"]),
                "duplicate_ids": s["duplicate_ids"],
                "unkeyed": s["unkeyed"],
                "markets": len(s["mkts"]),
                "contracts": float(s["contracts"]),
                "yes_notional_usd": float(s["yes_usd"]),
                "taker_cash_usd": float(s["taker_usd"]),
                "yes_usd_per_hr": float(s["yes_usd"]) / hours if hours else 0.0,
                "taker_usd_per_hr": float(s["taker_usd"]) / hours if hours else 0.0,
                "contracts_per_hr": float(s["contracts"]) / hours if hours else 0.0,
                "prints_per_hr": s["n"] / hours if hours else 0.0,
            }
        # Exact trade-identity join across ws/markets:trades and ws/private:rfq (retaining single-channel
        # observations honestly rather than subtracting channel totals).
        pub_ids = self.public_all["by_id"]
        rfq_ids = self.rfq_trade["by_id"]
        pa_hours = out["public_all"]["hours"]
        rt_hours = out["rfq_trade"]["hours"]
        union_hours = max(pa_hours, rt_hours)
        both_entries = [pub_ids[tid] for tid in pub_ids if tid in rfq_ids]
        pub_only_entries = [pub_ids[tid] for tid in pub_ids if tid not in rfq_ids]
        rfq_only_entries = [rfq_ids[tid] for tid in rfq_ids if tid not in pub_ids]
        union_entries = both_entries + pub_only_entries + rfq_only_entries
        out["id_join"] = {
            "both_channels": self._sum_partition(both_entries, union_hours),
            "public_only": self._sum_partition(pub_only_entries, pa_hours),
            "rfq_only": self._sum_partition(rfq_only_entries, rt_hours),
            "union_total": self._sum_partition(union_entries, union_hours),
        }
        return out


def measure_pmus_trade_flow(segments: list[Path]) -> dict:
    """Polymarket US trade flow by native channel: ws/markets:trades (all public) and ws/private:rfq rfqTrade.

    Native record confirming units (docs/local/audits/code-review/2026-12-07-field-readings.md §3.4 & §3.6):
      ws/markets:trades:
        [1796601300281691000,1156654917293000,"polymarket-us","ws/markets:trades",
         "{\"requestId\":\"trades-1796601300241\",\"subscriptionType\":\"SUBSCRIPTION_TYPE_TRADE\",
          \"trade\":{\"marketSlug\":\"asc-nfl-car-min-2026-12-06-4q-pos-3pt5\",
           \"price\":{\"value\":\"0.9400\",\"currency\":\"USD\"},
           \"quantity\":{\"value\":\"0.1000\",\"currency\":\"USD\"},
           \"tradeTime\":\"2026-12-06T23:55:00.162200805Z\",
           \"maker\":{\"side\":\"ORDER_SIDE_BUY\",...},\"taker\":{\"side\":\"ORDER_SIDE_SELL\",...},
           \"id\":\"E5TFCHGGB68A\",\"state\":\"TRADE_STATE_NEW\"}}"]
      ws/private:rfq rfqTrade:
        [1796545631713303000,1112858230199708,"polymarket-us","ws/private:rfq",
         "{\"rfqEvent\":{\"rfqTrade\":{\"trade\":{\"tradeId\":\"E5D6NKC05688\",
           \"symbol\":\"crossd-b7803967a73cb3b5\",\"price\":\"0.0342\",\"qtyDecimal\":\"378.65\",
           \"aggressorSide\":\"SIDE_BUY\",\"executedTime\":\"2026-12-06T08:27:11.664775321Z\"}}}}"]
    Units: price.value is USD/LONG-YES contract (4 dec); quantity.value is CONTRACTS (4 dec, even though
    quantity.currency carries wire tag 'USD' — verified 458,083/458,083 == rfqTrade.qtyDecimal).
    Separates RFQ execution flow from whole public trade flow via the venue's own channels rather than
    slug-prefix string matching.
    """
    acc = _PmusTradeFlow()
    for seg_name, rec in _iter_record_tape(segments):
        acc.feed(seg_name, rec)
    return acc.result()


class _KalshiDeterminations:
    def __init__(self) -> None:
        self.t0: int | None = None
        self.t1: int | None = None
        self.seg_spans: dict[str, list[int]] = {}
        self.by_result = {"yes": 0, "no": 0, "scalar": 0, "other": 0}
        self.settled_n = 0

    def feed(self, seg_name: str, rec) -> None:
        if not isinstance(rec, list) or len(rec) < 5:
            return
        wall, _, origin, chan, text = rec
        if origin != "kalshi" or chan != "ws/v2:market_lifecycle_v2":
            return
        self.t0 = wall if self.t0 is None or wall < self.t0 else self.t0
        self.t1 = wall if self.t1 is None or wall > self.t1 else self.t1
        sp = self.seg_spans.get(seg_name)
        if sp is None:
            self.seg_spans[seg_name] = [wall, wall]
        else:
            if wall < sp[0]:
                sp[0] = wall
            if wall > sp[1]:
                sp[1] = wall
        obj = json.loads(text)
        if obj.get("type") != "market_lifecycle_v2":
            return
        msg = obj["msg"]
        ev = msg.get("event_type")
        if ev == "determined":
            res = msg.get("result")
            self.by_result[res if res in self.by_result else "other"] += 1
        elif ev == "settled":
            self.settled_n += 1

    def result(self) -> dict:
        hours = sum(max(0, b - a) for a, b in self.seg_spans.values()) / 3.6e12
        total_det = sum(self.by_result.values())
        return {
            "t0_ns": self.t0,
            "t1_ns": self.t1,
            "hours": hours,
            "determined_total": total_det,
            "determined_per_hr": total_det / hours if hours else 0.0,
            "by_result": dict(self.by_result),
            "by_result_per_hr": {k: (v / hours if hours else 0.0) for k, v in self.by_result.items()},
            "settled_total": self.settled_n,
            "settled_per_hr": self.settled_n / hours if hours else 0.0,
        }


def measure_kalshi_determinations(segments: list[Path]) -> dict:
    """Kalshi ws/v2:market_lifecycle_v2 determinations per active capture hour by kind (yes / no / scalar) + settled.

    Native record confirming units (docs/local/audits/code-review/2026-12-07-field-readings.md §3.3):
      [1796601328912113000,1156683547552250,"kalshi","ws/v2:market_lifecycle_v2",
       "{\"type\":\"market_lifecycle_v2\",\"sid\":1,\"seq\":151,\"msg\":{\"market_ticker\":
        \"KXNBAREBPROT-26DEC06MILUTA-UTAJNURKIC30-4\",\"determination_ts\":1796601328,
        \"result\":\"yes\",\"settlement_value\":\"1.0000\",\"event_type\":\"determined\"},
        \"sending_ts_ms\":1796601328901}\\n"]
    Units: result in {'yes', 'no', 'scalar'}; settlement_value is USD per 1 YES contract (4 dec).
    Per Kalshi docs, market_lifecycle_v2 excludes multivariate (multivariate_market_lifecycle) and cover
    (cover_market_lifecycle) markets.
    """
    acc = _KalshiDeterminations()
    for seg_name, rec in _iter_record_tape(segments):
        acc.feed(seg_name, rec)
    return acc.result()


class _PmusDeterminations:
    def __init__(self, channel: str = "ws/markets:leg-books") -> None:
        self.channel = channel
        self.t0: int | None = None
        self.t1: int | None = None
        self.seg_spans: dict[str, list[int]] = {}
        self.settled: dict[str, tuple[int, str]] = {}

    def feed(self, seg_name: str, rec) -> None:
        if not isinstance(rec, list) or len(rec) < 5:
            return
        wall, _, origin, chan, text = rec
        if origin != "polymarket-us" or chan != self.channel:
            return
        self.t0 = wall if self.t0 is None or wall < self.t0 else self.t0
        self.t1 = wall if self.t1 is None or wall > self.t1 else self.t1
        sp = self.seg_spans.get(seg_name)
        if sp is None:
            self.seg_spans[seg_name] = [wall, wall]
        else:
            if wall < sp[0]:
                sp[0] = wall
            if wall > sp[1]:
                sp[1] = wall
        obj = json.loads(text)
        md = obj.get("marketData")
        if not md or md.get("state") not in ("MARKET_STATE_CLOSED", "MARKET_STATE_EXPIRED", "MARKET_STATE_TERMINATED"):
            return
        st = md.get("stats") or {}
        if st.get("settlementPriceCalculationMethod") != "SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1":
            return
        spx = (st.get("settlementPx") or {}).get("value")
        sst_ns = _iso_to_ns(st.get("settlementSetTime", ""))
        if spx is None or sst_ns is None:
            return
        slug = md["marketSlug"]
        if slug not in self.settled:
            self.settled[slug] = (sst_ns, spx)

    def result(self) -> dict:
        by_kind = {"zero": 0, "one": 0, "fractional": 0}
        if self.t0 is not None and self.t1 is not None:
            for sst_ns, spx in self.settled.values():
                if self.t0 <= sst_ns <= self.t1:
                    val = Decimal(spx)
                    if val == 0:
                        by_kind["zero"] += 1
                    elif val == 1:
                        by_kind["one"] += 1
                    else:
                        by_kind["fractional"] += 1
        hours = (self.t1 - self.t0) / 3.6e12 if (self.t0 is not None and self.t1 is not None) else 0.0
        total = sum(by_kind.values())
        return {
            "channel": self.channel,
            "t0_ns": self.t0,
            "t1_ns": self.t1,
            "hours": hours,
            "active_segments": len(self.seg_spans),
            "total_in_window": total,
            "per_hr": total / hours if hours else 0.0,
            "by_kind": by_kind,
            "by_kind_per_hr": {k: (v / hours if hours else 0.0) for k, v in by_kind.items()},
        }


def measure_pmus_determinations(segments: list[Path], channel: str = "ws/markets:leg-books") -> dict:
    """Polymarket US in-window EVENT_TIER_1 settlement candidates per hour by payout kind ($0 / $1 / fractional).

    Native record confirming units (docs/local/audits/code-review/2026-12-07-field-readings.md §3.5):
      [1796545778402219000,1113004918480375,"polymarket-us","ws/markets:books",
       "{\"subscriptionType\":\"SUBSCRIPTION_TYPE_MARKET_DATA\",\"marketData\":{
         \"marketSlug\":\"tsc-nfl-ari-sf-2026-09-27-total-41pt5\",\"state\":\"MARKET_STATE_EXPIRED\",
         \"stats\":{\"settlementPx\":{\"value\":\"1.0000\",\"currency\":\"USD\"},
          \"settlementSetTime\":\"2026-09-27T23:18:23.877800507Z\",
          \"settlementPriceCalculationMethod\":\"SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1\"}}}"]
    Units: settlementPx.value is USD per 1 LONG-YES contract (4 dec). Reads strictly what retail WS frames
    assert: decoded settlementPriceCalculationMethod == SETTLEMENT_PRICE_CALCULATION_METHOD_EVENT_TIER_1,
    state in {MARKET_STATE_CLOSED, MARKET_STATE_EXPIRED, MARKET_STATE_TERMINATED}, and settlementSetTime
    inside [t0_ns, t1_ns]. Retail WS omits settlementPreliminaryFlag (0/5,419 frames), so these frames do
    not assert finality; finality is established by retail GET /v1/market/slug/{slug} (MARKET_STATUS_RESOLVED)
    and GET /v1/markets/{slug}/settlement (not on tape).
    """
    acc = _PmusDeterminations(channel=channel)
    for seg_name, rec in _iter_record_tape(segments):
        acc.feed(seg_name, rec)
    return acc.result()


class _PmusRfqRequestRates:
    def __init__(self) -> None:
        self.t0: int | None = None
        self.t1: int | None = None
        self.seg_spans: dict[str, list[int]] = {}
        self.keeps_rule: str | None = None
        self.counts_by_pid: dict[int, dict] = {}
        self.cur_pid: int = 0
        self.created_written = 0
        self.closed_written = 0
        self.trade_written = 0

    def feed(self, seg_name: str, rec) -> None:
        if isinstance(rec, dict):
            if "host_pid" in rec:
                self.cur_pid = int(rec["host_pid"])
            kmap = rec.get("keeps") or {}
            if "polymarket-us/ws/private:rfq" in kmap and self.keeps_rule is None:
                self.keeps_rule = kmap["polymarket-us/ws/private:rfq"]
            return
        if not isinstance(rec, list) or len(rec) < 5:
            return
        wall, _, origin, chan, text = rec
        if origin == "desk" and chan == "ws/private:rfq:keeps":
            self.keeps_rule = text
        elif origin == "desk" and chan == "ws/private:rfq:counts":
            cand = json.loads(text)
            prev = self.counts_by_pid.get(self.cur_pid)
            cand_tot = cand.get("written", 0) + cand.get("passed_over", 0)
            prev_tot = (prev.get("written", 0) + prev.get("passed_over", 0)) if prev else -1
            if cand_tot >= prev_tot:
                self.counts_by_pid[self.cur_pid] = cand
        elif origin == "polymarket-us" and chan == "ws/private:rfq":
            self.t0 = wall if self.t0 is None or wall < self.t0 else self.t0
            self.t1 = wall if self.t1 is None or wall > self.t1 else self.t1
            sp = self.seg_spans.get(seg_name)
            if sp is None:
                self.seg_spans[seg_name] = [wall, wall]
            else:
                if wall < sp[0]:
                    sp[0] = wall
                if wall > sp[1]:
                    sp[1] = wall
            ev = json.loads(text).get("rfqEvent") or {}
            if "rfqCreated" in ev:
                self.created_written += 1
            elif "rfqClosed" in ev:
                self.closed_written += 1
            elif "rfqTrade" in ev:
                self.trade_written += 1

    def result(self) -> dict:
        hours = sum(max(0, b - a) for a, b in self.seg_spans.values()) / 3.6e12
        secs = hours * 3600.0
        written_total = self.created_written + self.closed_written + self.trade_written
        passed_over = sum(c.get("passed_over", 0) for c in self.counts_by_pid.values())
        passed_over_bytes = sum(c.get("passed_over_bytes", 0) for c in self.counts_by_pid.values())
        counts_written = sum(c.get("written", 0) for c in self.counts_by_pid.values()) if self.counts_by_pid else None
        total_created_wire = self.created_written + passed_over
        return {
            "t0_ns": self.t0,
            "t1_ns": self.t1,
            "hours": hours,
            "active_segments": len(self.seg_spans),
            "keeps_rule": self.keeps_rule,
            "counts_written_field": counts_written,
            "counted_written_frames": written_total,
            "rfq_created_written": self.created_written,
            "rfq_created_passed_over": passed_over,
            "passed_over_bytes": passed_over_bytes,
            "rfq_created_total_wire": total_created_wire,
            "kept_share": (self.created_written / total_created_wire) if total_created_wire else 0.0,
            "rfq_created_per_sec": total_created_wire / secs if secs else 0.0,
            "rfq_created_per_hr": total_created_wire / hours if hours else 0.0,
            "rfq_closed_written": self.closed_written,
            "rfq_closed_per_sec": self.closed_written / secs if secs else 0.0,
            "rfq_closed_per_hr": self.closed_written / hours if hours else 0.0,
            "rfq_trade_written": self.trade_written,
            "rfq_trade_per_hr": self.trade_written / hours if hours else 0.0,
        }


def measure_request_stream_rates(segments: list[Path]) -> dict:
    """Polymarket US ws/private:rfq request-stream rates read directly from parsed keeps and counts records.

    Native desk records confirming sampling rule and exact wire counts (PID 32558):
      keeps:
        [1796601300049000000,...,"desk","ws/private:rfq:keeps",
         "{\"writes\": \"every frame except rfqEvent.rfqCreated\",
           \"writes_rfqCreated_when\": \"int(SHA-256(rfq.id as UTF-8)[first 8 bytes], big-endian) mod one_in == 0, or rfq.id cannot be read\",
           \"one_in\": 20}"]
      counts (cumulative per writer PID, emitted on flush):
        [...,"desk","ws/private:rfq:counts",
         "{\"written\": 317115, \"passed_over\": 1717593, \"passed_over_bytes\": 1553449680}"]
    Exact total wire rfqCreated = written_rfqCreated + passed_over (since only rfqCreated is passed over).
    """
    acc = _PmusRfqRequestRates()
    for seg_name, rec in _iter_record_tape(segments):
        acc.feed(seg_name, rec)
    return acc.result()


def measure_kalshi_incentive_pools() -> dict:
    """Kalshi active Liquidity Incentive Programs paginated to next_cursor=None (read-only live REST).

    Native record confirming units (https://docs.kalshi.com/api-reference/incentive-programs/get-incentives.md):
      {"id": "7dda8517-5b99-4952-af50-e004a6d28821", "market_ticker": "KXMNTACONITE-27MAR31-T28.525",
       "incentive_description": "series_lip", "incentive_type": "liquidity",
       "start_date": "2026-12-07T01:11:51Z", "end_date": "2026-12-13T05:00:00Z",
       "period_reward": 900000, "target_size_fp": "1000.00", "discount_factor_bps": 5000, "paid_out": false}
    Units: period_reward is integer centi-cents ($0.0001 = 1e-4 USD per Kalshi OpenAPI spec: 900000 == $90.00).
    """
    seen: dict[str, dict] = {}
    cursor = None
    pages = 0
    while True:
        url = "https://api.elections.kalshi.com/trade-api/v2/incentive_programs?status=active&limit=1000"
        if cursor:
            url += f"&cursor={cursor}"
        req = urllib.request.Request(url, headers={"User-Agent": "semarb-ledger"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode())
        pages += 1
        for prog in data.get("incentive_programs") or []:
            seen[prog["id"]] = prog
        cursor = data.get("next_cursor")
        if not cursor:
            break
    total_usd = Decimal(0)
    daily_usd = Decimal(0)
    by_desc: dict[str, int] = {}
    for p in seen.values():
        desc = p.get("incentive_description") or p.get("incentive_type") or "unknown"
        by_desc[desc] = by_desc.get(desc, 0) + 1
        rew = Decimal(p.get("period_reward") or 0) / Decimal(10_000)
        total_usd += rew
        s_ns = _iso_to_ns(p.get("start_date") or "")
        e_ns = _iso_to_ns(p.get("end_date") or "")
        if s_ns is not None and e_ns is not None and e_ns > s_ns:
            days = Decimal(e_ns - s_ns) / Decimal(86_400_000_000_000)
            if days > 0:
                daily_usd += rew / days
    return {
        "captured_utc": datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC"),
        "pages": pages,
        "unique_programs": len(seen),
        "by_description": by_desc,
        "total_period_reward_usd": float(total_usd),
        "implied_daily_run_rate_usd": float(daily_usd),
    }


def measure_pmus_incentive_pools() -> dict:
    """Polymarket US active open-market Liquidity Incentive Programs paginated to nextPageToken='' (read-only REST).

    Native record confirming units (https://docs.polymarket.us/api-reference/incentives/get-incentive-programs.md):
      {"marketSlug": "aec-wcbb-airf-csufl-2026-12-20", "instrumentState": "INSTRUMENT_STATE_OPEN",
       "eventStartTime": "2026-12-20 19:00:00+00",
       "timePeriods": [
         {"programId": "wcbb_moneyline_day_of_20261206", "programType": "liquidityProgram",
          "start": "2026-12-06T12:00:00Z", "rewardPool": 3, "status": "active",
          "discountFactor": 0.3, "targetSize": 1000, "period": "day_of", "maxSpread": 0.03}]}
    Units: rewardPool is USD (double per v1TimePeriod OpenAPI spec). Note: raw sum across market entries is NOT
    a daily run-rate because 'daily_event' pools repeat one shared event pool across child markets and future
    'day_of'/'live' entries carry status='active' days before eventStartTime.
    """
    now = datetime.now(timezone.utc)
    today_utc = now.date()
    token = None
    pages = 0
    markets = 0
    entries = 0
    raw_usd = Decimal(0)
    by_period: dict[str, dict] = {}
    today_day_of_live_usd = Decimal(0)
    today_day_of_live_entries = 0
    while True:
        url = (
            "https://gateway.polymarket.us/v1/incentives"
            "?page_size=100&statuses=active&instrument_states=INSTRUMENT_STATE_OPEN"
        )
        if token:
            url += f"&page_token={token}"
        req = urllib.request.Request(url, headers={"User-Agent": "semarb-ledger"})
        with urllib.request.urlopen(req, timeout=20) as resp:
            data = json.loads(resp.read().decode())
        pages += 1
        for prog in data.get("programs") or []:
            markets += 1
            ev_start_raw = prog.get("eventStartTime") or ""
            ev_start_date = None
            if ev_start_raw:
                try:
                    ev_start_date = datetime.fromisoformat(ev_start_raw.replace("Z", "+00:00")).astimezone(timezone.utc).date()
                except ValueError:
                    ev_start_date = None
            for tp in prog.get("timePeriods") or []:
                if tp.get("status") != "active":
                    continue
                entries += 1
                pool = Decimal(str(tp.get("rewardPool") or 0))
                raw_usd += pool
                per = tp.get("period") or "unknown"
                bp = by_period.setdefault(per, {"entries": 0, "raw_usd": Decimal(0)})
                bp["entries"] += 1
                bp["raw_usd"] += pool
                if per in ("day_of", "live") and ev_start_date == today_utc:
                    today_day_of_live_entries += 1
                    today_day_of_live_usd += pool
        token = data.get("nextPageToken") or ""
        if not token:
            break
    return {
        "captured_utc": now.strftime("%Y-%m-%d %H:%M UTC"),
        "pages": pages,
        "open_markets": markets,
        "active_period_entries": entries,
        "raw_un_deduplicated_usd": float(raw_usd),
        "by_period": {k: {"entries": v["entries"], "raw_usd": float(v["raw_usd"])} for k, v in sorted(by_period.items())},
        "today_utc_day_of_and_live_entries": today_day_of_live_entries,
        "today_utc_day_of_and_live_usd": float(today_day_of_live_usd),
    }


class _ExternalSourceRepricing:
    """Measure external-source arrivals (`cfbenchmarks_value` & `milestone_updated`) and causal
    signed repricing of coupled Kalshi markets linked strictly via decoded governing terms.

    Native records confirming units:
      cfbenchmarks_value (PID 67618, 2026-12-07 01:02:55Z):
        [1796605375050000000,...,"kalshi","ws/v2:cfbenchmarks_value",
         "{\"type\":\"cfbenchmarks_value\",\"sid\":4,\"seq\":1,\"msg\":{\"index_id\":\"BRTI\",
           \"received_at\":1796605375050,\"data\":\"{\\\"type\\\":\\\"value\\\",\\\"time\\\":1796605375000,
           \\\"id\\\":\\\"BRTI\\\",\\\"value\\\":\\\"45971.27\\\"}\",
           \"avg_60s_data\":{\"value\":\"45971.27000000\",\"window_size\":0,...}}}"]
      milestone_updated (PID 67618, ws/v2:market_lifecycle_v2):
        {\"type\":\"milestone_updated\",\"msg\":{\"milestone_id\":\"...\",\"milestone\":{
          \"related_event_tickers\":[\"...\"],\"details\":{\"status\":...,\"home_score\":...}}}}
    Units: CF Benchmarks `value` is USD per 1 unit of underlying index; Kalshi `yes_price_dollars` is
    USD per 1 YES contract ($0..$1). Contract direction (+1 for greater/greater_or_equal, -1 for
    less/less_or_equal) and index linkage are read strictly from Kalshi REST `/markets` decoded
    `rules_primary` and `strike_type` (zero ticker-prefix matching).
    """

    def __init__(self) -> None:
        self.t0: int | None = None
        self.t1: int | None = None
        self.seg_spans: dict[str, list[int]] = {}
        self.cfb_ticks = 0
        self.cfb_series: dict[str, list[tuple[float, float]]] = collections.defaultdict(list)
        self.k_trades: dict[str, list[tuple[float, float]]] = collections.defaultdict(list)
        self.k_meta_strike_tks: set[str] = set()
        self.milestone_raw = 0
        self.milestone_state_changes = 0
        self._last_ms_sig: dict[str, str] = {}

    def _touch(self, seg_name: str, wall: int) -> None:
        self.t0 = wall if self.t0 is None or wall < self.t0 else self.t0
        self.t1 = wall if self.t1 is None or wall > self.t1 else self.t1
        sp = self.seg_spans.get(seg_name)
        if sp is None:
            self.seg_spans[seg_name] = [wall, wall]
        else:
            if wall < sp[0]:
                sp[0] = wall
            if wall > sp[1]:
                sp[1] = wall

    def feed(self, seg_name: str, rec) -> None:
        if not isinstance(rec, list) or len(rec) < 5:
            return
        wall, _, origin, chan, text = rec
        if origin != "kalshi" or not isinstance(text, str) or not text.startswith("{"):
            return
        if chan == "ws/v2:cfbenchmarks_value":
            obj = json.loads(text)
            if obj.get("type") != "cfbenchmarks_value":
                return
            msg = obj.get("msg") or {}
            idx_id = msg.get("index_id")
            inner_s = msg.get("data")
            if idx_id and inner_s:
                inner = json.loads(inner_s)
                val = inner.get("value")
                if val is not None:
                    self._touch(seg_name, wall)
                    self.cfb_ticks += 1
                    self.cfb_series[idx_id].append((wall / 1e9, float(val)))
        elif chan == "ws/v2:trade":
            obj = json.loads(text)
            if obj.get("type") != "trade":
                return
            msg = obj.get("msg") or {}
            tk = msg.get("market_ticker")
            yp = msg.get("yes_price_dollars")
            if tk and yp is not None:
                self.k_trades[tk].append((wall / 1e9, float(yp)))
        elif chan == "ws/v2:market_lifecycle_v2":
            obj = json.loads(text)
            tp = obj.get("type")
            msg = obj.get("msg") or {}
            if tp == "market_lifecycle_v2" and msg.get("event_type") == "metadata_updated":
                if msg.get("floor_strike") is not None and msg.get("market_ticker"):
                    self.k_meta_strike_tks.add(msg["market_ticker"])
            elif tp == "milestone_updated":
                self.milestone_raw += 1
                ms = msg.get("milestone") or {}
                mid = msg.get("milestone_id") or ms.get("id") or ""
                details = ms.get("details") or {}
                if mid:
                    sig = json.dumps(
                        {k: details.get(k) for k in ("status", "home_score", "away_score", "period", "clock", "score", "innings")},
                        sort_keys=True,
                        default=str,
                    )
                    if mid in self._last_ms_sig and self._last_ms_sig[mid] != sig:
                        self.milestone_state_changes += 1
                    self._last_ms_sig[mid] = sig

    def result(self, resolve_governing_terms: bool = False) -> dict:
        hours = sum(max(0, b - a) for a, b in self.seg_spans.values()) / 3.6e12
        live_ids = set(self.cfb_series.keys())
        # Detect >=15 bps 5-second shocks (non-overlapping 15s cooldown per index)
        shocks: dict[str, list[tuple[float, float]]] = collections.defaultdict(list)
        cfb_times = {k: [x[0] for x in v] for k, v in self.cfb_series.items()}
        for idx_id, arr in self.cfb_series.items():
            ts = cfb_times[idx_id]
            last_t = -1e9
            for t_now, v_now in arr:
                if t_now - last_t < 15.0 or v_now <= 0:
                    continue
                i_pre = bisect.bisect_right(ts, t_now - 5.0) - 1
                if i_pre >= 0 and arr[i_pre][1] > 0:
                    ret_bps = (v_now / arr[i_pre][1] - 1.0) * 10_000.0
                    if abs(ret_bps) >= 15.0:
                        shocks[idx_id].append((t_now, ret_bps))
                        last_t = t_now
        total_shocks = sum(len(v) for v in shocks.values())

        linked_mkts = 0
        coupled_obs = 0
        lags, signed_30s, post1_follow_30s, abs_30s = [], [], [], []
        if resolve_governing_terms and live_ids and self.k_trades:
            top_tks = [tk for tk, trs in sorted(self.k_trades.items(), key=lambda kv: len(kv[1]), reverse=True)[:400]]
            fetch_tks = sorted(set(list(self.k_meta_strike_tks) + top_tks))
            meta: dict[str, dict] = {}
            for i in range(0, len(fetch_tks), 100):
                url = "https://api.elections.kalshi.com/trade-api/v2/markets?limit=100&tickers=" + ",".join(fetch_tks[i : i + 100])
                req = urllib.request.Request(url, headers={"User-Agent": "semarb-ledger"})
                with urllib.request.urlopen(req, timeout=15) as resp:
                    for m in json.loads(resp.read().decode()).get("markets") or []:
                        if m.get("ticker"):
                            meta[m["ticker"]] = m
            for tk, m in meta.items():
                rules = (m.get("rules_primary") or "") + " " + (m.get("rules_secondary") or "")
                if "CF Benchmarks" not in rules and "cfbenchmarks" not in rules.lower():
                    continue
                idx_id = None
                for cid in sorted(live_ids, key=len, reverse=True):
                    if cid in rules or cid.replace("_", "") in rules:
                        idx_id = cid
                        break
                st = (m.get("strike_type") or "").lower()
                csgn = 1.0 if st in ("greater", "greater_or_equal") else (-1.0 if st in ("less", "less_or_equal") else None)
                if not idx_id or csgn is None or tk not in self.k_trades:
                    continue
                linked_mkts += 1
                trs = self.k_trades[tk]
                tr_ts = [x[0] for x in trs]
                for t_sh, ret_bps in shocks.get(idx_id, []):
                    i_pre = bisect.bisect_right(tr_ts, t_sh) - 1
                    if i_pre < 0 or (t_sh - tr_ts[i_pre]) > 30.0:
                        continue
                    i_post = i_pre + 1
                    if i_post >= len(trs) or (trs[i_post][0] - t_sh) > 30.0:
                        continue
                    p_pre, p_post1 = trs[i_pre][1], trs[i_post][1]
                    i_30 = bisect.bisect_right(tr_ts, t_sh + 30.0) - 1
                    p_30 = trs[i_30][1] if i_30 > i_pre else p_post1
                    sgn = (1.0 if ret_bps > 0 else -1.0) * csgn
                    coupled_obs += 1
                    lags.append(trs[i_post][0] - t_sh)
                    signed_30s.append(sgn * (p_30 - p_pre))
                    post1_follow_30s.append(sgn * (p_30 - p_post1))
                    abs_30s.append(abs(p_30 - p_pre))
        lags.sort()
        return {
            "t0_ns": self.t0,
            "t1_ns": self.t1,
            "hours": hours,
            "cfb_indices": len(live_ids),
            "cfb_ticks": self.cfb_ticks,
            "cfb_shocks_15bps_5s": total_shocks,
            "milestone_raw": self.milestone_raw,
            "milestone_state_changes": self.milestone_state_changes,
            "linked_markets": linked_mkts,
            "coupled_obs": coupled_obs,
            "first_trade_lag_p50_s": lags[len(lags) // 2] if lags else None,
            "mean_signed_move_30s_usd": (sum(signed_30s) / len(signed_30s)) if signed_30s else None,
            "mean_post1_follow_30s_usd": (sum(post1_follow_30s) / len(post1_follow_30s)) if post1_follow_30s else None,
            "mean_abs_reprice_30s_usd": (sum(abs_30s) / len(abs_30s)) if abs_30s else None,
        }


def measure_external_source_repricing(segments: list[Path], resolve_governing_terms: bool = True) -> dict:
    """Measure CF Benchmarks & milestone external-source arrival vs. causal signed Kalshi repricing."""
    acc = _ExternalSourceRepricing()
    for seg_name, rec in _iter_record_tape(segments):
        acc.feed(seg_name, rec)
    return acc.result(resolve_governing_terms=resolve_governing_terms)


def available_from_records(
    records_dir: Path,
    window: str = "pid32558",
    include_live_pools: bool = False,
    include_external_repricing: bool = False,
    allow_partial: bool = False,
) -> list[tuple[str, str]]:
    """Run one parsed pass over data/records segments feeding all extent accumulators, plus optional live pools."""
    segs, missing = _select_segments(records_dir, window, allow_partial=allow_partial)
    pmus_det_chan = "ws/markets:books" if window == "pmus_books" else "ws/markets:leg-books"

    acc_kt = _KalshiTradeFlow()
    acc_pt = _PmusTradeFlow()
    acc_kd = _KalshiDeterminations()
    acc_pd = _PmusDeterminations(channel=pmus_det_chan)
    acc_rr = _PmusRfqRequestRates()
    acc_ext = _ExternalSourceRepricing()
    for seg_name, rec in _iter_record_tape(segs):
        acc_kt.feed(seg_name, rec)
        acc_pt.feed(seg_name, rec)
        acc_kd.feed(seg_name, rec)
        acc_pd.feed(seg_name, rec)
        acc_rr.feed(seg_name, rec)
        acc_ext.feed(seg_name, rec)

    rows: list[tuple[str, str]] = []
    if missing:
        rows.append((
            f"Open coverage subset (`{window}`)",
            f"Partial manifest ({len(segs)} segments read; {len(missing)} pinned segments missing: "
            f"{', '.join(missing)}). Window coverage is open.",
        ))

    kt = acc_kt.result()
    if kt["prints"]:
        w = (
            f"{kt['hours']:.3f} active hours across {kt['active_segments']} segments "
            f"({_utc_ns(kt['t0_ns'])} to {_utc_ns(kt['t1_ns'])})"
        )
        rows.append((
            "Traded cash flow on Kalshi (`ws/v2:trade`)",
            f"${kt['taker_cash_usd']:,.2f} taker cash outlay (${kt['taker_usd_per_hr'] / 1e6:,.2f}M/hr; "
            f"${kt['yes_notional_usd']:,.2f} long-YES notional) on {kt['contracts'] / 1e6:,.2f}M contracts "
            f"({kt['contracts_per_hr'] / 1e6:,.2f}M/hr) across {kt['prints']:,} prints and "
            f"{kt['markets']:,} markets in {w}.",
        ))

    pt = acc_pt.result()
    pa, cr, ij = pt["public_all"], pt["rfq_trade"], pt["id_join"]
    po, bo, ro, un = ij["public_only"], ij["both_channels"], ij["rfq_only"], ij["union_total"]
    if pa["prints"]:
        w = (
            f"{pa['hours']:.3f} active hours across {pa['active_segments']} segments "
            f"({_utc_ns(pa['t0_ns'])} to {_utc_ns(pa['t1_ns'])})"
        )
        rows.append((
            "Whole public trade flow on PMUS (`ws/markets:trades`)",
            f"${pa['yes_notional_usd']:,.2f} long-YES notional (${pa['yes_usd_per_hr'] / 1e6:,.2f}M/hr; "
            f"${pa['taker_cash_usd']:,.2f} taker cash outlay, ${pa['taker_usd_per_hr'] / 1e6:,.2f}M/hr) on "
            f"{pa['contracts'] / 1e6:,.2f}M contracts across {pa['prints']:,} prints ({pa['unique_ids']:,} unique IDs) and "
            f"{pa['markets']:,} markets in {w}. "
            f"Exact trade-ID partition vs `ws/private:rfq`: "
            f"public-only {po['prints']:,} prints (${po['yes_notional_usd']:,.2f} long-YES / ${po['taker_cash_usd']:,.2f} taker), "
            f"both channels {bo['prints']:,} prints (${bo['yes_notional_usd']:,.2f} long-YES / ${bo['taker_cash_usd']:,.2f} taker), "
            f"RFQ-only {ro['prints']:,} prints (${ro['yes_notional_usd']:,.2f} long-YES / ${ro['taker_cash_usd']:,.2f} taker), "
            f"union {un['prints']:,} prints (${un['yes_notional_usd']:,.2f} long-YES / ${un['taker_cash_usd']:,.2f} taker).",
        ))
    if cr["prints"]:
        w = (
            f"{cr['hours']:.3f} active hours across {cr['active_segments']} segments "
            f"({_utc_ns(cr['t0_ns'])} to {_utc_ns(cr['t1_ns'])})"
        )
        rows.append((
            "RFQ trade flow on PMUS (`ws/private:rfq` `rfqTrade`)",
            f"${cr['yes_notional_usd']:,.2f} long-YES notional (${cr['yes_usd_per_hr'] / 1e6:,.2f}M/hr; "
            f"${cr['taker_cash_usd']:,.2f} taker cash outlay, ${cr['taker_usd_per_hr'] / 1e6:,.2f}M/hr) on "
            f"{cr['contracts'] / 1e6:,.2f}M contracts across {cr['prints']:,} prints and "
            f"{cr['markets']:,} symbols in {w}.",
        ))

    kd = acc_kd.result()
    if kd["determined_total"]:
        w = f"{kd['hours']:.3f} active hours ({_utc_ns(kd['t0_ns'])} to {_utc_ns(kd['t1_ns'])})"
        br = kd["by_result"]
        rows.append((
            "Market determinations on Kalshi (`ws/v2:market_lifecycle_v2`, non-MVE/non-cover)",
            f"{kd['determined_total']:,} determinations ({kd['determined_per_hr']:,.1f}/hr: "
            f"no {br['no']:,}, yes {br['yes']:,}, scalar {br['scalar']:,}) and "
            f"{kd['settled_total']:,} settlements ({kd['settled_per_hr']:,.1f}/hr) in {w}.",
        ))

    pd_leg = acc_pd.result()
    if pd_leg["total_in_window"]:
        w = f"{pd_leg['hours']:.3f} active hours ({_utc_ns(pd_leg['t0_ns'])} to {_utc_ns(pd_leg['t1_ns'])})"
        bk = pd_leg["by_kind"]
        rows.append((
            f"PMUS `EVENT_TIER_1` settlement candidates (`{pmus_det_chan}`, state `CLOSED`/`EXPIRED`/`TERMINATED`; finality via REST, not on tape)",
            f"{pd_leg['total_in_window']:,} in-window slugs asserting method `EVENT_TIER_1`, price, set time, and state ({pd_leg['per_hr']:,.1f}/hr: "
            f"$0.0000 {bk['zero']:,}, $1.0000 {bk['one']:,}, fractional {bk['fractional']:,}) in {w}.",
        ))

    rr = acc_rr.result()
    if rr["rfq_created_total_wire"]:
        w = (
            f"{rr['hours']:.3f} active hours across {rr['active_segments']} segments "
            f"({_utc_ns(rr['t0_ns'])} to {_utc_ns(rr['t1_ns'])})"
        )
        rows.append((
            "Request stream rates on PMUS (`ws/private:rfq` from `keeps` and `counts`)",
            f"{rr['rfq_created_total_wire']:,} `rfqCreated` on wire ({rr['rfq_created_per_sec']:,.1f}/s, "
            f"{rr['rfq_created_per_hr']:,.0f}/hr; {rr['rfq_created_written']:,} kept = {100 * rr['kept_share']:.2f}%, "
            f"{rr['rfq_created_passed_over']:,} passed over = {rr['passed_over_bytes'] / 1e9:,.2f} GB), "
            f"{rr['rfq_closed_written']:,} `rfqClosed` ({rr['rfq_closed_per_sec']:,.1f}/s, {rr['rfq_closed_per_hr']:,.0f}/hr), "
            f"and {rr['rfq_trade_written']:,} `rfqTrade` ({rr['rfq_trade_per_hr']:,.0f}/hr) in {w}.",
        ))

    ext = acc_ext.result(resolve_governing_terms=include_external_repricing)
    if ext["cfb_ticks"] or ext["milestone_raw"]:
        w = f"{ext['hours']:.3f} active hours ({_utc_ns(ext['t0_ns'])} to {_utc_ns(ext['t1_ns'])})" if ext["t0_ns"] else "0 hours"
        base = (
            f"{ext['cfb_ticks']:,} `cfbenchmarks_value` ticks across {ext['cfb_indices']} indices "
            f"({ext['cfb_shocks_15bps_5s']:,} shocks >=15 bps/5s) and {ext['milestone_raw']:,} "
            f"`milestone_updated` frames ({ext['milestone_state_changes']:,} score/status changes) in {w}."
        )
        if include_external_repricing and ext["coupled_obs"]:
            base += (
                f" Decoded governing-rule linkage ({ext['linked_markets']} markets, {ext['coupled_obs']:,} shock-market obs): "
                f"median first-trade lag {ext['first_trade_lag_p50_s']:.2f}s, mean signed 30s move "
                f"{ext['mean_signed_move_30s_usd']:+.4f} USD, post-first-print 30s follow-through "
                f"{ext['mean_post1_follow_30s_usd']:+.4f} USD, mean |reprice| {ext['mean_abs_reprice_30s_usd']:.4f} USD."
            )
        rows.append(("External-source arrivals and causal Kalshi repricing (`cfbenchmarks_value`, `milestone_updated`)", base))

    if include_live_pools:
        kp = measure_kalshi_incentive_pools()
        rows.append((
            "Active liquidity incentive pools on Kalshi (`/trade-api/v2/incentive_programs`)",
            f"{kp['unique_programs']:,} unique active programs ({kp['pages']} pages to `next_cursor=None`, "
            f"{kp['captured_utc']}): ${kp['total_period_reward_usd']:,.2f} total period rewards, "
            f"${kp['implied_daily_run_rate_usd']:,.2f}/day implied run-rate.",
        ))
        pp = measure_pmus_incentive_pools()
        per_str = ", ".join(f"{k}: {v['entries']:,} (${v['raw_usd']:,.0f})" for k, v in pp["by_period"].items())
        rows.append((
            "Active liquidity incentive pools on PMUS (`/v1/incentives`, open markets)",
            f"{pp['open_markets']:,} open markets and {pp['active_period_entries']:,} active period entries "
            f"({pp['pages']} pages to `nextPageToken=''`, {pp['captured_utc']}); raw un-deduplicated entry sum "
            f"${pp['raw_un_deduplicated_usd']:,.0f} (not a daily run-rate: shared `daily_event` pools repeat across "
            f"child markets and future `day_of`/`live` entries stay `active`; today UTC `day_of`+`live` = "
            f"{pp['today_utc_day_of_and_live_entries']:,} entries / ${pp['today_utc_day_of_and_live_usd']:,.0f}; "
            f"by period: {per_str}).",
        ))

    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--tape", type=Path, default=REPO / "data/tapes/universal_shadow_24h.sqlite.zst")
    parser.add_argument("--state", type=Path, default=REPO / "data/universal_executor_state.json")
    parser.add_argument("--snapshot", help="capture id; defaults to the latest in the tape")
    parser.add_argument("--records-dir", type=Path, default=REPO / "data/records")
    parser.add_argument("--records-window", choices=("pid32558", "all35", "pmus_books", "pid67618"), default=None,
                        help="also measure available extents directly from data/records/ over a pinned closed window")
    parser.add_argument("--records-only", action="store_true",
                        help="skip the SQLite tape and print only attained + data/records extents")
    parser.add_argument("--live-pools", action="store_true",
                        help="also paginate live Kalshi and PMUS incentive pools (read-only REST)")
    parser.add_argument("--external-repricing", action="store_true",
                        help="resolve decoded Kalshi governing rules via read-only REST to score signed CFB shock repricing")
    parser.add_argument("--allow-partial-window", action="store_true",
                        help="allow measuring an incomplete pinned window and report missing segments explicitly as open coverage")
    args = parser.parse_args()
    args.tape, args.state, args.records_dir = args.tape.resolve(), args.state.resolve(), args.records_dir.resolve()

    print(f"**Attained.** Source: {args.state.relative_to(REPO)}\n")
    print("| Measure | Value |\n|---|---|")
    for name, value in attained(args.state):
        print(f"| {name} | {value} |")

    if not args.records_only:
        snapshot_id, captured, rows = available(sqlite_file(args.tape), args.snapshot)
        print(f"\n**Available.** Source: {args.tape.relative_to(REPO)}, capture `{snapshot_id}` ({utc(captured)})\n")
        print("| Measure | Value |\n|---|---|")
        for name, value in rows:
            print(f"| {name} | {value} |")

    if args.records_window or args.records_only or args.live_pools or args.external_repricing:
        win = args.records_window or ("pid67618" if args.external_repricing else "pid32558")
        rec_rows = available_from_records(
            args.records_dir,
            window=win,
            include_live_pools=args.live_pools,
            include_external_repricing=args.external_repricing,
            allow_partial=args.allow_partial_window,
        )
        print(f"\n**Available (record tape `{win}`).** Source: {args.records_dir.relative_to(REPO)}\n")
        print("| Measure | Value |\n|---|---|")
        for name, value in rec_rows:
            print(f"| {name} | {value} |")


if __name__ == "__main__":
    main()
