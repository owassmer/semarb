"""Live Read-Only 3-Venue Catalog Discovery Scanner (Wave 3B).

Connects in strict read-only SQLite URI mode (``?mode=ro``) to a ``scenario-ledger``
open-event catalog (Kalshi + Polymarket US + Polymarket International) and
automatically surfaces four high-value structural arbitrage & signal cluster classes:

1. **Range-vs-Above Structural Ladders** (e.g., ``btc-range-wk-...`` vs
   ``btc-above-wk-...`` on identical timestamps, where every band satisfies
   ``Range[K_j, K_{j+1}] = Above(K_j) & !Above(K_{j+1})`` — zero-ambiguity
   3-leg structural arbitrage & perp/option replication!).
2. **Staggered-Deadline Calendar Ladders** (same ``venue + series_id`` across
   ordered expiries ``T_1 < T_2 < ...`` feeding Wave 3A's ``DatedClashMarket``
   100%-collateral reinvestment funding engine!).
3. **Cross-Venue US-Executable Pairs (`KALSHI` x `PMUS`)** via FTS5 + token
   Jaccard + horizon alignment, ready for 7-way order-symmetric ``bison-1``
   classification + Wave 3A ``audit_seven_way_pair``.
4. **Cross-Venue Read-Only Signal Pairs (`KALSHI`/`PMUS` x `PM_INTL_SIGNAL`)**,
   strictly tagged ``executable=False`` on Polymarket International so PM Intl
   drives shadow-quote skewing & disagreement checks without ever emitting an
   illegal US fill.
"""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
import sqlite3
import time

from semarb.dynamic.dated_filtration import VenueKind


_STOPWORDS = frozenset({
    "the", "a", "an", "of", "in", "on", "at", "to", "for", "by", "or", "and",
    "is", "are", "be", "will", "that", "this", "it", "its", "as", "from", "with",
    "has", "have", "had", "not", "no", "than", "more", "less", "before", "after",
    "through", "during", "between", "any", "if", "when", "does", "do", "did",
    "who", "what", "which", "whether", "how", "many", "much", "end", "year",
})


@dataclass(frozen=True, slots=True)
class CatalogEventSummary:
    key: str
    venue: VenueKind
    event_id: str
    series_id: str
    title: str
    sub_title: str
    end_date: str
    market_count: int
    executable: bool


@dataclass(frozen=True, slots=True)
class RangeAboveCluster:
    """Same-expiry band-vs-threshold structural cluster (Range[K_j, K_{j+1}] = Above(K_j) & !Above(K_{j+1}))."""

    venue: VenueKind
    stem: str
    end_date: str
    range_event: CatalogEventSummary
    above_event: CatalogEventSummary
    total_legs: int


@dataclass(frozen=True, slots=True)
class CalendarLadderCluster:
    """Staggered-deadline same-series family (T_1 < T_2 < ...) feeding Wave 3A DatedClashMarket."""

    venue: VenueKind
    series_id: str
    title_sample: str
    expiries: tuple[str, ...]
    events: tuple[CatalogEventSummary, ...]
    total_markets: int


@dataclass(frozen=True, slots=True)
class CrossVenueCandidatePair:
    """Candidate cross-venue pair discovered by FTS5 + Jaccard + horizon alignment."""

    pair_kind: str  # "executable_cross_venue" | "signal_only_cross_venue"
    event_a: CatalogEventSummary
    event_b: CatalogEventSummary
    token_jaccard: float
    shared_tokens: tuple[str, ...]
    same_end_date: bool


@dataclass(frozen=True, slots=True)
class LiveCatalogScanReport:
    """Complete read-only structural scan summary across a multi-venue open-event catalog."""

    db_path: str
    total_events: int
    executable_events: int
    signal_only_events: int
    range_above_clusters: tuple[RangeAboveCluster, ...]
    calendar_ladders: tuple[CalendarLadderCluster, ...]
    executable_cross_venue_pairs: tuple[CrossVenueCandidatePair, ...]
    signal_cross_venue_pairs: tuple[CrossVenueCandidatePair, ...]
    scan_seconds: float


def _venue_kind(raw: str) -> VenueKind:
    if raw == "kalshi":
        return VenueKind.KALSHI
    if raw == "polymarket_us":
        return VenueKind.PMUS
    if raw == "polymarket":
        return VenueKind.PM_INTL_SIGNAL
    raise ValueError(f"unknown catalog venue {raw!r}")


def _content_tokens(text: str) -> frozenset[str]:
    buf: list[str] = []
    out: set[str] = set()
    for ch in text.lower():
        if ch.isalnum():
            buf.append(ch)
        elif buf:
            tok = "".join(buf)
            buf.clear()
            if len(tok) >= 2 and tok not in _STOPWORDS:
                out.add(tok)
    if buf:
        tok = "".join(buf)
        if len(tok) >= 2 and tok not in _STOPWORDS:
            out.add(tok)
    return frozenset(out)


def _fts_or_query(tokens: frozenset[str], max_terms: int = 12) -> str:
    ranked = sorted(tokens, key=lambda t: (-len(t), t))[:max_terms]
    return " OR ".join(f'"{t}"' for t in ranked)


def _row_to_summary(row: tuple) -> CatalogEventSummary:
    key, venue_raw, ev_id, series_id, title, sub_title, end_date, mcnt = row
    vk = _venue_kind(str(venue_raw))
    return CatalogEventSummary(
        key=str(key),
        venue=vk,
        event_id=str(ev_id),
        series_id=str(series_id or ""),
        title=str(title or ""),
        sub_title=str(sub_title or ""),
        end_date=str(end_date or ""),
        market_count=int(mcnt),
        executable=(vk is not VenueKind.PM_INTL_SIGNAL),
    )


def scan_live_catalog(
    db_path: str | Path,
    *,
    max_calendar_ladders: int = 25,
    max_cross_venue_queries: int = 120,
    max_cross_venue_pairs: int = 25,
    min_jaccard: float = 0.25,
) -> LiveCatalogScanReport:
    """Scan a ``scenario-ledger`` SQLite catalog in strict read-only mode (``?mode=ro``).

    Zero database mutations, zero network calls, zero brittle prose regexes.
    """
    t0 = time.perf_counter()
    p = Path(db_path).resolve()
    if not p.exists():
        raise FileNotFoundError(f"catalog database not found at {p}")

    conn = sqlite3.connect(f"file:{p}?mode=ro", uri=True)
    try:
        counts_rows = conn.execute("SELECT venue, COUNT(*) FROM event GROUP BY venue").fetchall()
        counts = {str(v): int(c) for v, c in counts_rows}
        total_events = sum(counts.values())
        exec_events = counts.get("kalshi", 0) + counts.get("polymarket_us", 0)
        sig_events = counts.get("polymarket", 0)

        # 1. Range-vs-Above same-expiry structural clusters (PMUS & Kalshi).
        pmus_rows = conn.execute(
            "SELECT key, venue, event_id, series_id, title, sub_title, end_date, market_count "
            "FROM event WHERE venue='polymarket_us' AND is_excluded_fts=0"
        ).fetchall()
        pmus_by_id: dict[str, CatalogEventSummary] = {}
        for row in pmus_rows:
            s = _row_to_summary(row)
            pmus_by_id[s.event_id] = s

        range_above: list[RangeAboveCluster] = []
        for eid, ev_range in pmus_by_id.items():
            if "-range-" in eid:
                partner_id = eid.replace("-range-", "-above-", 1)
                ev_above = pmus_by_id.get(partner_id)
                if ev_above is not None:
                    range_above.append(
                        RangeAboveCluster(
                            venue=VenueKind.PMUS,
                            stem=eid.replace("-range-", "-{range|above}-", 1),
                            end_date=ev_range.end_date or ev_above.end_date,
                            range_event=ev_range,
                            above_event=ev_above,
                            total_legs=ev_range.market_count + ev_above.market_count,
                        )
                    )
        range_above.sort(key=lambda c: (-c.total_legs, c.stem))

        # 2. Staggered-deadline calendar ladders (same venue + non-empty series_id with >= 2 distinct end_dates).
        cal_rows = conn.execute(
            "SELECT key, venue, event_id, series_id, title, sub_title, end_date, market_count "
            "FROM event WHERE venue IN ('kalshi', 'polymarket_us') "
            "AND is_excluded_fts=0 AND series_id != '' AND end_date != '' "
            "ORDER BY venue, series_id, end_date"
        ).fetchall()
        by_series: dict[tuple[str, str], list[CatalogEventSummary]] = {}
        for row in cal_rows:
            s = _row_to_summary(row)
            by_series.setdefault((s.venue.value, s.series_id), []).append(s)

        ladders: list[CalendarLadderCluster] = []
        for (vname, sid), evs in by_series.items():
            distinct_dates = tuple(sorted({e.end_date[:10] for e in evs if e.end_date}))
            if len(distinct_dates) >= 2:
                evs_sorted = tuple(sorted(evs, key=lambda e: (e.end_date, e.event_id)))
                ladders.append(
                    CalendarLadderCluster(
                        venue=evs_sorted[0].venue,
                        series_id=sid,
                        title_sample=evs_sorted[0].title,
                        expiries=distinct_dates,
                        events=evs_sorted,
                        total_markets=sum(e.market_count for e in evs_sorted),
                    )
                )
        ladders.sort(key=lambda c: (-len(c.expiries), -c.total_markets, c.series_id))
        ladders = ladders[:max_calendar_ladders]

        # Helper to run FTS5 cross-venue matching cleanly without mutating the DB.
        has_fts = bool(
            conn.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='event_fts'").fetchone()
        )

        def match_cross_venue(
            source_events: list[CatalogEventSummary],
            target_venue_sql: str,
            pair_kind: str,
        ) -> tuple[CrossVenueCandidatePair, ...]:
            if not has_fts:
                return ()
            pairs: list[CrossVenueCandidatePair] = []
            seen_pairs: set[tuple[str, str]] = set()
            for src in source_events[:max_cross_venue_queries]:
                toks_src = _content_tokens(f"{src.title} {src.sub_title}")
                if len(toks_src) < 2:
                    continue
                q = _fts_or_query(toks_src)
                if not q:
                    continue
                try:
                    cand_rows = conn.execute(
                        "SELECT e.key, e.venue, e.event_id, e.series_id, e.title, e.sub_title, e.end_date, e.market_count "
                        "FROM event_fts f JOIN event e ON e.rowid = f.rowid "
                        "WHERE event_fts MATCH ? AND e.venue = ? AND e.is_excluded_fts = 0 "
                        "ORDER BY bm25(event_fts) LIMIT 12",
                        (q, target_venue_sql),
                    ).fetchall()
                except sqlite3.OperationalError:
                    continue
                for crow in cand_rows:
                    tgt = _row_to_summary(crow)
                    pk = (src.key, tgt.key)
                    if pk in seen_pairs:
                        continue
                    toks_tgt = _content_tokens(f"{tgt.title} {tgt.sub_title}")
                    inter = toks_src & toks_tgt
                    union = toks_src | toks_tgt
                    jac = len(inter) / max(1, len(union))
                    if jac < min_jaccard or len(inter) < 2:
                        continue
                    seen_pairs.add(pk)
                    same_end = bool(src.end_date and tgt.end_date and src.end_date[:10] == tgt.end_date[:10])
                    pairs.append(
                        CrossVenueCandidatePair(
                            pair_kind=pair_kind,
                            event_a=src,
                            event_b=tgt,
                            token_jaccard=round(jac, 4),
                            shared_tokens=tuple(sorted(inter)),
                            same_end_date=same_end,
                        )
                    )
            pairs.sort(key=lambda x: (-int(x.same_end_date), -x.token_jaccard, -(x.event_a.market_count + x.event_b.market_count)))
            return tuple(pairs[:max_cross_venue_pairs])

        # 3. US-Executable cross-venue pairs: PMUS non-sports/non-intraday -> Kalshi!
        pmus_queries = sorted(
            [e for e in pmus_by_id.values() if "-hr-" not in e.event_id],
            key=lambda e: (-e.market_count, e.event_id),
        )
        exec_pairs = match_cross_venue(pmus_queries, "kalshi", "executable_cross_venue")

        # 4. Read-only signal pairs: top Kalshi macro/finance/world events -> Polymarket International (signal_only)!
        kalshi_signal_queries = [
            _row_to_summary(r)
            for r in conn.execute(
                "SELECT key, venue, event_id, series_id, title, sub_title, end_date, market_count "
                "FROM event WHERE venue='kalshi' AND is_excluded_fts=0 "
                "AND (buckets_json LIKE '%Economics%' OR buckets_json LIKE '%Financials%' "
                "OR buckets_json LIKE '%Companies%' OR buckets_json LIKE '%Politics%' OR buckets_json LIKE '%World%') "
                "ORDER BY market_count DESC LIMIT ?",
                (max_cross_venue_queries,),
            ).fetchall()
        ]
        sig_pairs = match_cross_venue(kalshi_signal_queries, "polymarket", "signal_only_cross_venue")
    finally:
        conn.close()

    return LiveCatalogScanReport(
        db_path=str(p),
        total_events=total_events,
        executable_events=exec_events,
        signal_only_events=sig_events,
        range_above_clusters=tuple(range_above),
        calendar_ladders=tuple(ladders),
        executable_cross_venue_pairs=exec_pairs,
        signal_cross_venue_pairs=sig_pairs,
        scan_seconds=round(time.perf_counter() - t0, 4),
    )
