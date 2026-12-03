"""Deterministic Live Tape Recorder, Chronological Replayer & 3-Clock Staleness Guard (Wave 4A).

Every live orderbook snapshot, CF Benchmarks / Coinbase index tick, trade print,
clarification, certified signal, and paper execution is logged in exact rational
representation to an append-only SQLite WAL tape so every paper-trading session
is 100% replayable and auditable.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import json
from pathlib import Path
import sqlite3
import time
from typing import Any, Iterator, Mapping, Sequence

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.feeds import (
    AssetPriceTerms,
    LiveBookSnapshot,
    LiveClarification,
    LiveIndexTick,
    LiveTradePrint,
)


def _encode_frac(x: Fraction | None) -> str | None:
    return None if x is None else f"{x.numerator}/{x.denominator}"


def _decode_frac(s: str | None) -> Fraction | None:
    return None if s is None else Fraction(s)


def _encode_ladder(ladder: OrderBookLadder) -> dict[str, list[list[str]]]:
    return {
        "asks": [[_encode_frac(l.price) or "0/1", _encode_frac(l.quantity) or "0/1"] for l in ladder.asks],
        "bids": [[_encode_frac(l.price) or "0/1", _encode_frac(l.quantity) or "0/1"] for l in ladder.bids],
    }


def _decode_ladder(obj: Mapping[str, Any]) -> OrderBookLadder:
    asks = tuple(PriceLevel(Fraction(p), Fraction(q)) for p, q in obj.get("asks", ()))
    bids = tuple(PriceLevel(Fraction(p), Fraction(q)) for p, q in obj.get("bids", ()))
    return OrderBookLadder(asks=asks, bids=bids)


def _encode_terms(terms: AssetPriceTerms | None) -> dict[str, Any] | None:
    if terms is None:
        return None
    return {
        "kind": terms.kind,
        "lower": _encode_frac(terms.lower),
        "upper": _encode_frac(terms.upper),
        "lower_inclusive": terms.lower_inclusive,
        "upper_inclusive": terms.upper_inclusive,
        "asset": terms.asset,
        "index_symbol": terms.index_symbol,
        "price_decimals": terms.price_decimals,
        "expiry_iso": terms.expiry_iso,
    }


def _decode_terms(obj: Mapping[str, Any] | None) -> AssetPriceTerms | None:
    if not obj:
        return None
    return AssetPriceTerms(
        kind=str(obj["kind"]),
        lower=_decode_frac(obj.get("lower")),
        upper=_decode_frac(obj.get("upper")),
        lower_inclusive=bool(obj.get("lower_inclusive", True)),
        upper_inclusive=bool(obj.get("upper_inclusive", True)),
        asset=str(obj.get("asset", "")),
        index_symbol=str(obj.get("index_symbol", "")),
        price_decimals=int(obj.get("price_decimals", 2)),
        expiry_iso=str(obj.get("expiry_iso", "")),
    )


# --------------------------------------------------------------------------- #
# 3-Clock Freshness Boundary Guard (Prevents Stale-Quote Paper Delusions)
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class FreshnessCheck:
    """Result of evaluating 3-clock freshness across a multi-leg cluster."""

    fresh: bool
    max_book_age_ms: float
    max_cross_leg_skew_ms: float
    oracle_age_ms: float | None
    stale_reason: str | None = None


class ThreeClockGuard:
    """Enforces strict freshness bounds across local monotonic, receive, and oracle clocks."""

    def __init__(
        self,
        *,
        max_book_age_ms: float = 2500.0,
        max_cross_leg_skew_ms: float = 2000.0,
        max_oracle_age_ms: float = 3000.0,
    ) -> None:
        if max_book_age_ms <= 0 or max_cross_leg_skew_ms <= 0 or max_oracle_age_ms <= 0:
            raise ValueError("clock freshness thresholds must be strictly positive")
        self.max_book_age_ms = float(max_book_age_ms)
        self.max_cross_leg_skew_ms = float(max_cross_leg_skew_ms)
        self.max_oracle_age_ms = float(max_oracle_age_ms)

    def check_cluster(
        self,
        books: Sequence[LiveBookSnapshot],
        *,
        oracle_tick: LiveIndexTick | None = None,
        now_mono_ns: int | None = None,
    ) -> FreshnessCheck:
        if not books:
            return FreshnessCheck(False, float("inf"), 0.0, None, "empty_cluster")
        now_ns = time.monotonic_ns() if now_mono_ns is None else int(now_mono_ns)
        ages_ms = [max(0.0, (now_ns - b.mono_ns) / 1_000_000.0) for b in books]
        max_age = max(ages_ms)
        skew_ms = (max(b.mono_ns for b in books) - min(b.mono_ns for b in books)) / 1_000_000.0

        oracle_age: float | None = None
        if oracle_tick is not None:
            oracle_age = max(0.0, (now_ns - oracle_tick.mono_ns) / 1_000_000.0)

        if max_age > self.max_book_age_ms:
            return FreshnessCheck(False, max_age, skew_ms, oracle_age, f"stale_book:{max_age:.1f}ms")
        if skew_ms > self.max_cross_leg_skew_ms:
            return FreshnessCheck(False, max_age, skew_ms, oracle_age, f"cross_leg_skew:{skew_ms:.1f}ms")
        if oracle_age is not None and oracle_age > self.max_oracle_age_ms:
            return FreshnessCheck(False, max_age, skew_ms, oracle_age, f"stale_oracle:{oracle_age:.1f}ms")
        return FreshnessCheck(True, max_age, skew_ms, oracle_age, None)


# --------------------------------------------------------------------------- #
# Append-Only SQLite Live Tape Recorder & Exact Chronological Replayer
# --------------------------------------------------------------------------- #


class LiveTapeRecorder:
    """Append-only SQLite WAL live tape storing every market event in exact rational form."""

    def __init__(self, db_path: str | Path) -> None:
        self.path = Path(db_path)
        self.path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(self.path)
        self.conn.execute("PRAGMA journal_mode=WAL;")
        self.conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS tape_events (
                seq INTEGER PRIMARY KEY AUTOINCREMENT,
                event_kind TEXT NOT NULL,
                venue TEXT NOT NULL,
                instrument_id TEXT NOT NULL,
                recv_ts_ms INTEGER NOT NULL,
                mono_ns INTEGER NOT NULL,
                payload_json TEXT NOT NULL
            );
            CREATE INDEX IF NOT EXISTS idx_tape_mono ON tape_events(mono_ns, seq);
            CREATE INDEX IF NOT EXISTS idx_tape_kind ON tape_events(event_kind, seq);
            """
        )
        self.conn.commit()
        self._pending = 0

    def close(self) -> None:
        self.conn.commit()
        self.conn.close()

    def _append(self, kind: str, venue: str, instrument_id: str, recv_ts_ms: int, mono_ns: int, payload: dict[str, Any]) -> None:
        self.conn.execute(
            "INSERT INTO tape_events(event_kind, venue, instrument_id, recv_ts_ms, mono_ns, payload_json) "
            "VALUES (?, ?, ?, ?, ?, ?)",
            (kind, venue, instrument_id, int(recv_ts_ms), int(mono_ns), json.dumps(payload, separators=(",", ":"))),
        )
        self._pending += 1
        if self._pending >= 32:
            self.conn.commit()
            self._pending = 0

    def flush(self) -> None:
        self.conn.commit()
        self._pending = 0

    def record_book(self, snap: LiveBookSnapshot) -> None:
        self._append(
            "book",
            snap.venue.value,
            snap.market_id,
            snap.recv_ts_ms,
            snap.mono_ns,
            {
                "event_id": snap.event_id,
                "title": snap.title,
                "raw_ladder": _encode_ladder(snap.raw_ladder),
                "fee_adjusted_ladder": _encode_ladder(snap.fee_adjusted_ladder),
                "venue_ts_ms": snap.venue_ts_ms,
                "executable": snap.executable,
                "last_trade_price": _encode_frac(snap.last_trade_price),
                "carry_apy": _encode_frac(snap.carry_apy),
                "fee_coeff": _encode_frac(snap.fee_coeff),
                "price_terms": _encode_terms(snap.price_terms),
                "metadata": dict(snap.metadata),
            },
        )

    def record_index(self, tick: LiveIndexTick) -> None:
        self._append(
            "index",
            tick.source,
            tick.index_id,
            tick.recv_ts_ms,
            tick.mono_ns,
            {
                "value": _encode_frac(tick.value),
                "trailing_60s_avg": _encode_frac(tick.trailing_60s_avg),
                "venue_ts_ms": tick.venue_ts_ms,
            },
        )

    def record_trade(self, tr: LiveTradePrint) -> None:
        self._append(
            "trade",
            tr.venue.value,
            tr.market_id,
            tr.recv_ts_ms,
            tr.mono_ns,
            {
                "price": _encode_frac(tr.price),
                "size": _encode_frac(tr.size),
                "taker_side": tr.taker_side,
                "venue_ts_ms": tr.venue_ts_ms,
            },
        )

    def record_clarification(self, cl: LiveClarification) -> None:
        self._append(
            "clarification",
            cl.venue.value,
            cl.market_id,
            cl.timestamp_ms or int(time.time() * 1000),
            time.monotonic_ns(),
            {
                "event_id": cl.event_id,
                "clarification_id": cl.clarification_id,
                "content": cl.content,
                "timestamp_ms": cl.timestamp_ms,
            },
        )

    def record_audit_event(self, kind: str, venue: str, instrument_id: str, payload: Mapping[str, Any]) -> None:
        self._append(kind, venue, instrument_id, int(time.time() * 1000), time.monotonic_ns(), dict(payload))

    def event_counts(self) -> dict[str, int]:
        self.flush()
        rows = self.conn.execute("SELECT event_kind, COUNT(*) FROM tape_events GROUP BY event_kind").fetchall()
        return {str(k): int(c) for k, c in rows}


class LiveTapeReplayer:
    """Deterministic chronological replayer reconstructing exact `LiveBookSnapshot`/`LiveIndexTick`/`LiveTradePrint`."""

    def __init__(self, db_path: str | Path) -> None:
        self.path = Path(db_path)

    def iter_events(self) -> Iterator[LiveBookSnapshot | LiveIndexTick | LiveTradePrint | LiveClarification]:
        conn = sqlite3.connect(f"file:{self.path.resolve()}?mode=ro", uri=True)
        try:
            cur = conn.execute(
                "SELECT event_kind, venue, instrument_id, recv_ts_ms, mono_ns, payload_json "
                "FROM tape_events WHERE event_kind IN ('book', 'index', 'trade', 'clarification') "
                "ORDER BY mono_ns ASC, seq ASC"
            )
            for kind, venue, inst_id, recv_ms, mono_ns, pjson in cur:
                p = json.loads(pjson)
                if kind == "book":
                    yield LiveBookSnapshot(
                        venue=VenueKind(venue),
                        market_id=inst_id,
                        event_id=str(p.get("event_id", "")),
                        title=str(p.get("title", inst_id)),
                        raw_ladder=_decode_ladder(p["raw_ladder"]),
                        fee_adjusted_ladder=_decode_ladder(p["fee_adjusted_ladder"]),
                        venue_ts_ms=p.get("venue_ts_ms"),
                        recv_ts_ms=int(recv_ms),
                        mono_ns=int(mono_ns),
                        executable=bool(p.get("executable", venue != VenueKind.PM_INTL_SIGNAL.value)),
                        last_trade_price=_decode_frac(p.get("last_trade_price")),
                        carry_apy=_decode_frac(p.get("carry_apy")) or Fraction(0),
                        fee_coeff=_decode_frac(p.get("fee_coeff")) or Fraction(0),
                        price_terms=_decode_terms(p.get("price_terms")),
                        metadata=dict(p.get("metadata") or {}),
                    )
                elif kind == "index":
                    val = _decode_frac(p.get("value"))
                    if val is not None:
                        yield LiveIndexTick(
                            source=venue,
                            index_id=inst_id,
                            value=val,
                            trailing_60s_avg=_decode_frac(p.get("trailing_60s_avg")),
                            venue_ts_ms=p.get("venue_ts_ms"),
                            recv_ts_ms=int(recv_ms),
                            mono_ns=int(mono_ns),
                        )
                elif kind == "trade":
                    px = _decode_frac(p.get("price"))
                    sz = _decode_frac(p.get("size"))
                    if px is not None and sz is not None:
                        yield LiveTradePrint(
                            venue=VenueKind(venue),
                            market_id=inst_id,
                            price=px,
                            size=sz,
                            taker_side=str(p.get("taker_side", "unknown")),
                            venue_ts_ms=p.get("venue_ts_ms"),
                            recv_ts_ms=int(recv_ms),
                            mono_ns=int(mono_ns),
                        )
                elif kind == "clarification":
                    yield LiveClarification(
                        venue=VenueKind(venue),
                        market_id=inst_id,
                        event_id=str(p.get("event_id", "")),
                        clarification_id=str(p.get("clarification_id", "")),
                        content=str(p.get("content", "")),
                        timestamp_ms=p.get("timestamp_ms"),
                    )
        finally:
            conn.close()
