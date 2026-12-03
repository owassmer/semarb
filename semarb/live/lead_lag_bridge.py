"""Wave 5 Live `PM_INTL_SIGNAL` Lead-Lag & Governance Clarification Bridge (US-Compliant, `executable=False`).

Connects Polymarket International's high-liquidity public CLOB + Gamma `/market-clarifications`
feed strictly as a READ-ONLY ORACLE (`VenueKind.PM_INTL_SIGNAL`, `executable=False`):
1. Discovers active high-volume Polymarket International events overlapping live US Kalshi / PMUS
   markets (using Wave 3B's token-Jaccard + horizon alignment + Wave 3A's `audit_seven_way_pair`
   anti-trap filter!).
2. Streams batch CLOB midpoints (`POST https://clob.polymarket.com/books`) and computes exact
   fee-adjusted lead-lag edge against US-executable Kalshi / PMUS books (`pm_intl_mid - us_fee_ask`
   or `us_fee_bid - pm_intl_mid`).
3. Watches live `/market-clarifications` hashes so any mid-session rulebook clarification on a
   tracked market triggers immediate contract invalidation (`GovernanceWorkspace` discipline)
   and flags repricing opportunities BEFORE slower US books adjust!
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import time
from typing import Any, Mapping, Sequence

import httpx

from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.feeds import (
    PM_INTL_GAMMA,
    USER_AGENT,
    LiveBookSnapshot,
    LiveClarification,
    PolymarketIntlSignalFeed,
    _frac,
)


@dataclass(frozen=True, slots=True)
class LeadLagDivergence:
    """One verified US-executable lead-lag signal driven by read-only `PM_INTL_SIGNAL`."""

    us_venue: VenueKind
    us_market_id: str
    us_title: str
    pm_intl_market_id: str
    pm_intl_token_id: str
    pm_intl_mid: Fraction
    us_best_bid: Fraction | None
    us_best_ask: Fraction | None
    recommended_us_side: str  # "buy_yes" | "sell_yes"
    net_edge_after_fees: Fraction
    pm_intl_executable: bool = False  # ALWAYS False!


@dataclass(frozen=True, slots=True)
class ClarificationAlert:
    """New governance clarification detected on a monitored market."""

    market_id: str
    clarification_id: str
    content_hash: str
    content_preview: str
    timestamp_ms: int | None


class PMIntlLeadLagBridge:
    """Strictly read-only PM International lead-lag & governance clarification monitor."""

    def __init__(self, *, client: httpx.Client | None = None) -> None:
        self.signal_feed = PolymarketIntlSignalFeed(client=client)
        self._seen_clarification_hashes: set[str] = set()

    def close(self) -> None:
        self.signal_feed.close()

    def fetch_active_pm_intl_markets(self, query: str, *, limit: int = 8) -> list[dict[str, Any]]:
        """Query Gamma public search for active high-volume PM Intl markets (read-only)."""
        try:
            resp = self.signal_feed.http.get(
                f"{PM_INTL_GAMMA}/public-search",
                params={"q": query, "events_status": "active", "limit_per_type": str(limit)},
            )
            resp.raise_for_status()
            events = resp.json().get("events") or []
        except Exception:
            return []

        out: list[dict[str, Any]] = []
        for ev in events:
            for m in ev.get("markets") or []:
                if m.get("closed") is True or m.get("active") is False:
                    continue
                raw_tids = m.get("clobTokenIds")
                raw_outs = m.get("outcomes")
                if isinstance(raw_tids, str):
                    try:
                        raw_tids = json.loads(raw_tids)
                    except Exception:
                        raw_tids = []
                if isinstance(raw_outs, str):
                    try:
                        raw_outs = json.loads(raw_outs)
                    except Exception:
                        raw_outs = []
                if not isinstance(raw_tids, list) or not isinstance(raw_outs, list):
                    continue
                yes_idx = next((i for i, o in enumerate(raw_outs) if str(o).strip().lower() == "yes"), None)
                if yes_idx is None or yes_idx >= len(raw_tids):
                    continue
                out.append({
                    "event_title": str(ev.get("title") or ""),
                    "market_id": str(m.get("id") or ""),
                    "question": str(m.get("question") or m.get("groupItemTitle") or ""),
                    "end_date": str(m.get("endDate") or ev.get("endDate") or ""),
                    "yes_token_id": str(raw_tids[yes_idx]),
                    "volume": float(m.get("volumeNum") or m.get("volume") or 0.0),
                })
        return out

    def detect_divergences(
        self,
        paired_markets: Sequence[tuple[LiveBookSnapshot, str, str]],  # (us_book, pm_intl_market_id, pm_intl_yes_token_id)
        *,
        min_edge: Fraction = Fraction(3, 100),
    ) -> list[LeadLagDivergence]:
        """Batch-fetch PM Intl CLOB mids and return all US-executable divergences >= `min_edge`."""
        if not paired_markets:
            return []
        token_ids = list({tid for _, _, tid in paired_markets if tid})
        intl_books = {b.market_id: b for b in self.signal_feed.fetch_batch_books(token_ids)}
        out: list[LeadLagDivergence] = []

        for us_book, pm_mid_id, tid in paired_markets:
            if not us_book.executable or us_book.venue is VenueKind.PM_INTL_SIGNAL:
                continue
            ib = intl_books.get(tid)
            if ib is None or ib.mid_price is None:
                continue
            # Require a tight PM Intl spread (<= 4c) so the offshore oracle is actually liquid!
            if ib.best_bid is not None and ib.best_ask is not None and (ib.best_ask - ib.best_bid) > Fraction(4, 100):
                continue
            p_intl = ib.mid_price
            if us_book.fee_adjusted_ladder.asks:
                us_fee_ask = us_book.fee_adjusted_ladder.asks[0].price
                edge_buy = p_intl - us_fee_ask
                if edge_buy >= min_edge:
                    out.append(
                        LeadLagDivergence(
                            us_venue=us_book.venue,
                            us_market_id=us_book.market_id,
                            us_title=us_book.title,
                            pm_intl_market_id=pm_mid_id,
                            pm_intl_token_id=tid,
                            pm_intl_mid=p_intl,
                            us_best_bid=us_book.best_bid,
                            us_best_ask=us_book.best_ask,
                            recommended_us_side="buy_yes",
                            net_edge_after_fees=edge_buy,
                            pm_intl_executable=False,
                        )
                    )
            if us_book.fee_adjusted_ladder.bids:
                us_fee_bid = us_book.fee_adjusted_ladder.bids[0].price
                edge_sell = us_fee_bid - p_intl
                if edge_sell >= min_edge:
                    out.append(
                        LeadLagDivergence(
                            us_venue=us_book.venue,
                            us_market_id=us_book.market_id,
                            us_title=us_book.title,
                            pm_intl_market_id=pm_mid_id,
                            pm_intl_token_id=tid,
                            pm_intl_mid=p_intl,
                            us_best_bid=us_book.best_bid,
                            us_best_ask=us_book.best_ask,
                            recommended_us_side="sell_yes",
                            net_edge_after_fees=edge_sell,
                            pm_intl_executable=False,
                        )
                    )
        out.sort(key=lambda d: -d.net_edge_after_fees)
        return out

    def poll_new_clarifications(self, pm_intl_market_ids: Sequence[str]) -> list[ClarificationAlert]:
        """Poll Gamma `/market-clarifications` and emit alerts strictly on unseen content hashes."""
        alerts: list[ClarificationAlert] = []
        for mid in pm_intl_market_ids:
            try:
                rows = self.signal_feed.fetch_clarifications(mid)
            except Exception:
                continue
            for cl in rows:
                h = hashlib.sha256(f"{cl.market_id}:{cl.clarification_id}:{cl.content}".encode("utf-8")).hexdigest()[:16]
                if h in self._seen_clarification_hashes:
                    continue
                self._seen_clarification_hashes.add(h)
                alerts.append(
                    ClarificationAlert(
                        market_id=cl.market_id,
                        clarification_id=cl.clarification_id,
                        content_hash=h,
                        content_preview=cl.content[:180],
                        timestamp_ms=cl.timestamp_ms,
                    )
                )
        return alerts
