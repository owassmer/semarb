"""Universal zero-category-filter multi-venue catalog, live RFQ firehose & novel-listing tracker (Stage 1).

STRICTLY READ-ONLY: zero order submission endpoints, zero imports from `executors`,
`live_trader`, `fast_sniper`, or `treasury_rail`.

Unifies into one canonical `UniversalSnapshot`:
1. **Polymarket US** — ALL open categories (`politics`, `finance`, `culture`, `technology`,
   `macro`, `geopolitics`, `climate`, `science`, `crypto`, `sports`), 94 official CFTC
   `contractTermsUrl` PDFs, deep L2 books for prioritized clusters & RFQ legs, and the
   live `/v1/rfqs` customer RFQ firehose.
2. **Kalshi** — ALL 12 open categories (`Elections`, `Economics`, `Politics`, `Financials`,
   `Companies`, `Science and Technology`, `Climate and Weather`, `Entertainment`, `World`,
   `Health`, `Sports`, `Crypto`), preserving explicit `mutually_exclusive`,
   `collateral_return_type` (`MECNET` / `DIRECNET`), `rules_primary`, `rules_secondary`,
   `settlement_sources`, and live dollar bid/ask/size quotes.
3. **Polymarket International (`PM_INTL_SIGNAL`)** — hard-locked `executable=False`,
   ingested strictly for public `/market-clarifications` governance/dispute signals.
4. **External Primary-Source Rulebooks & Cross-Asset US Instruments** — SEC EDGAR filings,
   FRED macro/Treasury series, NOAA/NWS weather stations, and US OPRA model-free surfaces.
5. **Minute-1 Novel-Listing & 3-Axis ATMS Provenance Delta Tracker** (`UniverseStateTracker`).
"""

from __future__ import annotations

import asyncio
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass, field, replace
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path
import time
from typing import Any, Coroutine, Mapping, Sequence, TypeVar
import uuid

import httpx

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import CredentialBundle, load_credentials
from semarb.live.feeds import (
    KALSHI_BASE,
    KalshiFeed,
    PM_INTL_GAMMA,
    PMUS_API,
    PMUS_GATEWAY,
    PolymarketUSFeed,
    USER_AGENT,
    _frac,
    _now_ms,
    _parse_iso_ms,
)
from semarb.universe.settlement_bindings import SettlementBound
from semarb.universe.models import (
    CatalogCoverageCertificate,
    ExternalSignalRecord,
    KALSHI_EMPIRICAL_FEES,
    LiveRFQLeg,
    LiveRFQObservation,
    OPRACrossAssetSnapshot,
    PMUS_EMPIRICAL_FEES,
    PublicRFQTradePrint,
    RulebookDocument,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    VenueFeeSchedule,
    sha256_canonical,
    sound_ladder_has_monotone_violation,
    sound_me_event_has_potential_surplus,
)
from semarb.universe.rulebooks import (
    DEFAULT_FRED_SERIES,
    DEFAULT_NOAA_STATIONS,
    DEFAULT_OPRA_UNDERLYINGS,
    DEFAULT_SEC_CIKS,
    FREDMacroIngestor,
    NOAANWSIngestor,
    OPRACrossAssetSurfaceIngestor,
    PMUSProductTermsRegistry,
    SECEdgarIngestor,
    build_kalshi_rulebook_doc,
)


_T = TypeVar("_T")


def _run_coro_sync(coro: Coroutine[Any, Any, _T]) -> _T:
    """Run an async WS coroutine cleanly whether or not an event loop is already active."""
    try:
        asyncio.get_running_loop()
    except RuntimeError:
        return asyncio.run(coro)
    with ThreadPoolExecutor(max_workers=1) as pool:
        return pool.submit(asyncio.run, coro).result()


def _clean_ladder_strict(ladder: OrderBookLadder | None, *, min_api_qty: Fraction = Fraction(1, 100)) -> OrderBookLadder | None:
    if ladder is None:
        return None
    bids = tuple(
        lv for lv in ladder.bids
        if Fraction(0) < lv.price < Fraction(1) and lv.quantity >= min_api_qty
    )
    asks = tuple(
        lv for lv in ladder.asks
        if Fraction(0) < lv.price < Fraction(1) and lv.quantity >= min_api_qty
    )
    if not bids and not asks:
        return None
    return OrderBookLadder(bids=bids, asks=asks)


def _clamp_prob_frac(val: Fraction | None) -> Fraction | None:
    if val is None:
        return None
    if Fraction(0) < val < Fraction(1):
        return val
    return None


def _build_top_ladder(
    bid: Fraction | None,
    bid_qty: Fraction,
    ask: Fraction | None,
    ask_qty: Fraction,
) -> OrderBookLadder | None:
    bids: list[PriceLevel] = []
    asks: list[PriceLevel] = []
    if bid is not None and bid_qty > 0 and Fraction(0) < bid < Fraction(1):
        bids.append(PriceLevel(price=bid, quantity=bid_qty))
    if ask is not None and ask_qty > 0 and Fraction(0) < ask < Fraction(1):
        asks.append(PriceLevel(price=ask, quantity=ask_qty))
    if not bids and not asks:
        return None
    return OrderBookLadder(bids=tuple(bids), asks=tuple(asks))


def _parse_pmus_numeric_threshold(raw_mkt: Mapping[str, Any]) -> tuple[Fraction | None, str]:
    """Extract numeric threshold strictly from exchange-provided structured metadata (zero title regex!)."""
    apt = raw_mkt.get("assetPriceTerms")
    if isinstance(apt, Mapping):
        lower = _frac(apt.get("rangeLower")) or _frac(apt.get("lower"))
        upper = _frac(apt.get("rangeUpper")) or _frac(apt.get("upper"))
        if lower is not None and upper is not None:
            return lower, "range"
        strike = _frac(apt.get("strike")) or _frac(apt.get("priceThreshold")) or lower
        if strike is not None:
            direction = str(apt.get("direction") or apt.get("kind") or "").upper()
            if "DOWN" in direction or "BELOW" in direction:
                return strike, "below"
            return strike, "above"
        if upper is not None:
            return upper, "below"
    line = _frac(raw_mkt.get("line"))
    if line is not None:
        return line, "above"
    return None, ""


def _parse_kalshi_numeric_threshold(raw_mkt: Mapping[str, Any]) -> tuple[Fraction | None, str]:
    """Extract numeric threshold strictly from Kalshi's explicit `floor_strike`/`cap_strike`/`strike_type`."""
    st = str(raw_mkt.get("strike_type") or "").lower()
    floor_s = _frac(raw_mkt.get("floor_strike"))
    cap_s = _frac(raw_mkt.get("cap_strike"))
    if floor_s is not None and cap_s is not None:
        return floor_s, "range"
    if floor_s is not None:
        return floor_s, "above"
    if cap_s is not None:
        return cap_s, "below"
    if st in ("greater", "greater_or_equal") and floor_s is not None:
        return floor_s, "above"
    return None, ""


def _infer_pmus_event_structure(raw_ev: Mapping[str, Any], active_mkts: Sequence[Mapping[str, Any]]) -> tuple[bool, str]:
    """Classify PMUS event structure strictly from exchange metadata & legal contractTermsUrl class.

    Zero price-sum guessing (a price-sum heuristic misclassifies cumulative achievement markets like
    `ASTATC.pdf` 16.5+ / 20.5+ TDs as mutually exclusive!).
    """
    if len(active_mkts) < 2:
        return False, ""
    if raw_ev.get("mutuallyExclusive") is True or raw_ev.get("mutually_exclusive") is True:
        return True, "PMUS_ME"
    # 1. Explicit numeric lines (`line` populated on >= 2 active markets sharing the SAME subject/base!)
    #    Prevents multi-team events like `nba-2027-04-11-wintotals` (`...-atl`, `...-bos`, `...-chi`)
    #    from being misclassified as a single monotone ladder!
    line_mkts = [m for m in active_mkts if _frac(m.get("line")) is not None]
    if len(line_mkts) >= 2:
        # In PMUS slugs, a true single-subject ladder shares the prefix before the numeric threshold token
        # (e.g. `tsc-epl-cfc-liv-2026-12-05-1pt5` & `-2pt5`, or `aachc-epl-pts-2027-05-30-cfc-60pts` & `-65pts`),
        # and the final token contains a digit (threshold), whereas multi-team events end in team codes (`-atl`, `-bos`).
        by_base: dict[str, int] = {}
        for m in line_mkts:
            slug = str(m.get("slug") or "")
            if "-" in slug:
                base, tail = slug.rsplit("-", 1)
                if any(ch.isdigit() for ch in tail):
                    by_base[base] = by_base.get(base, 0) + 1
        if any(cnt >= 2 for cnt in by_base.values()):
            return False, "PMUS_DIR"
    # 2. Explicit structured `assetPriceTerms`
    apts = [m.get("assetPriceTerms") for m in active_mkts if isinstance(m.get("assetPriceTerms"), Mapping)]
    if len(apts) >= 2:
        spans = []
        for terms in apts:
            lo = _frac(terms.get("rangeLower", terms.get("lower")))
            hi = _frac(terms.get("rangeUpper", terms.get("upper")))
            if lo is not None and hi is not None and lo <= hi:
                spans.append((lo, hi))
        if spans:
            spans.sort()
            # Without endpoint conventions a shared boundary can pay twice.
            # Require the same dated source observable for every interval.
            coordinates = {(str(t.get("symbol") or t.get("underlyingSymbol") or ""),
                            str(m.get("endDate") or ""), str(m.get("contractTermsUrl") or ""))
                           for m,t in zip(active_mkts,apts)}
            if (len(spans) == len(active_mkts) and len(coordinates) == 1 and all(next(iter(coordinates)))
                    and all(left[1] < right[0] for left,right in zip(spans,spans[1:]))):
                return True, "PMUS_ME"
            return False, ""
        return False, "PMUS_DIR"
    # 3. Monotone time-to-event deadline ladder (distinct endDate per child contract)
    end_dates = {str(m.get("endDate") or "") for m in active_mkts if m.get("endDate")}
    if len(end_dates) >= 2 and len(end_dates) == len(active_mkts):
        return False, "PMUS_TIME_LADDER"
    return False, ""


@dataclass
class UniverseStateTracker:
    """Tracks seen markets, events, and 3-axis ATMS provenance hashes across snapshots.

    Detects minute-1 brand-new listings and emits exact `invalidated_rule_deps` and
    `invalidated_obs_deps` sets whenever a legal rulebook PDF, Kalshi CFTC rule, SEC filing,
    FRED print, NOAA reading, or OPRA surface changes.
    """

    seen_events: dict[str, int] = field(default_factory=dict)
    seen_markets: dict[str, int] = field(default_factory=dict)
    rule_hashes_by_id: dict[str, str] = field(default_factory=dict)
    obs_hashes_by_entity: dict[str, str] = field(default_factory=dict)

    def register_snapshot_deltas(
        self,
        *,
        event_ids: Sequence[str],
        market_ids: Sequence[str],
        rulebooks: Mapping[str, RulebookDocument],
        external_signals: Sequence[ExternalSignalRecord],
        opra_surfaces: Mapping[str, OPRACrossAssetSnapshot],
        now_ms: int,
    ) -> tuple[frozenset[str], frozenset[str], frozenset[str], frozenset[str]]:
        novel_events: set[str] = set()
        for eid in event_ids:
            if eid not in self.seen_events:
                self.seen_events[eid] = now_ms
                novel_events.add(eid)

        novel_markets: set[str] = set()
        for mid in market_ids:
            if mid not in self.seen_markets:
                self.seen_markets[mid] = now_ms
                novel_markets.add(mid)

        inv_rules: set[str] = set()
        for doc in rulebooks.values():
            prev = self.rule_hashes_by_id.get(doc.doc_id)
            if prev is not None and prev != doc.content_sha256:
                inv_rules.add(f"rule:{doc.doc_id}:{prev[:16]}")
                inv_rules.add(doc.rule_dep_key)
            self.rule_hashes_by_id[doc.doc_id] = doc.content_sha256

        inv_obs: set[str] = set()
        for sig in external_signals:
            key = f"{sig.source_family}:{sig.entity_key}"
            prev = self.obs_hashes_by_entity.get(key)
            if prev is not None and prev != sig.content_sha256:
                inv_obs.add(f"obs:{key}:{prev[:16]}")
                inv_obs.add(sig.obs_dep_key)
            self.obs_hashes_by_entity[key] = sig.content_sha256

        for u, surf in opra_surfaces.items():
            key = f"opra:{u}"
            prev = self.obs_hashes_by_entity.get(key)
            if prev is not None and prev != surf.content_sha256:
                inv_obs.add(f"obs:opra:{u}:{prev[:16]}")
                inv_obs.add(surf.obs_dep_key)
            self.obs_hashes_by_entity[key] = surf.content_sha256

        return (
            frozenset(novel_events),
            frozenset(novel_markets),
            frozenset(inv_rules),
            frozenset(inv_obs),
        )


class UniversalMarketIngestor:
    """Strictly read-only universal ingestor across PMUS, Kalshi, PM_INTL (signal), OPRA, and external rulebooks."""

    def __init__(
        self,
        *,
        creds: CredentialBundle | None = None,
        rulebook_cache_dir: Path | None = None,
        pmus_fee_schedule: VenueFeeSchedule = PMUS_EMPIRICAL_FEES,
        kalshi_fee_schedule: VenueFeeSchedule = KALSHI_EMPIRICAL_FEES,
        client: httpx.Client | None = None,
        timeout: float = 15.0,
        catalog_refresh_ttl_sec: float = 300.0,
        external_refresh_ttl_sec: float = 60.0,
        pmus_concurrency: int = 10,
        settlement_bounds: Mapping[str, SettlementBound] | None = None,
        public_trades_since_ms: int | None = None,
    ) -> None:
        self.creds = load_credentials() if creds is None else creds
        self._trade_since_ms = public_trades_since_ms
        self._previous_trade_end_ms: int | None = None
        self._trade_coverage: dict[str, Any] = {}
        self._known_trade_legs: dict[str, tuple[tuple[str, str], ...]] = {}
        self.settlement_bounds = dict(settlement_bounds or {})
        self.pmus_fees = pmus_fee_schedule
        self.kalshi_fees = kalshi_fee_schedule
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            limits=httpx.Limits(max_connections=24, max_keepalive_connections=16),
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )
        self.pmus_terms = PMUSProductTermsRegistry(cache_dir=rulebook_cache_dir, client=self.http)
        self.sec_edgar = SECEdgarIngestor()
        self.fred = FREDMacroIngestor(client=self.http)
        self.noaa = NOAANWSIngestor()
        self.opra = OPRACrossAssetSurfaceIngestor(client=self.http)
        self.tracker = UniverseStateTracker()
        self.catalog_refresh_ttl_sec = max(0.0, float(catalog_refresh_ttl_sec))
        self.external_refresh_ttl_sec = max(0.0, float(external_refresh_ttl_sec))
        self.pmus_concurrency = max(1, int(pmus_concurrency))
        # Layer 1 persistent in-memory catalog & parsed base-event registry (avoids re-pulling OR rebuilding 180k+ markets every fast tick!)
        self._pmus_raw_events_by_slug: dict[str, dict[str, Any]] = {}
        self._pmus_base_events_by_slug: dict[str, UniversalEvent] = {}
        self._pmus_base_novel_cleared: bool = False
        self._pmus_last_delta_slugs: set[str] = set()
        self._pmus_catalog_synced_mono: float = 0.0
        self._pmus_last_sync_meta: dict[str, Any] = {
            "complete": False,
            "pages_fetched": 0,
            "truncated_reason": "not_synced",
            "from_cache": False,
            "ws_l2_hydrated": 0,
            "sound_screened_me": 0,
            "sound_screened_dir": 0,
            "promoted_markets": 0,
        }
        self._kalshi_raw_events_by_ticker: dict[str, dict[str, Any]] = {}
        self._kalshi_base_events_by_ticker: dict[str, UniversalEvent] = {}
        self._kalshi_base_rulebooks: dict[str, RulebookDocument] = {}
        self._kalshi_base_novel_cleared: bool = False
        self._kalshi_catalog_synced_mono: float = 0.0
        self._kalshi_last_sync_meta: dict[str, Any] = {
            "complete": False,
            "pages_fetched": 0,
            "truncated_reason": "not_synced",
            "from_cache": False,
            "batch_l2_hydrated": 0,
            "sound_screened_me": 0,
            "sound_screened_dir": 0,
        }
        self._promoted_pmus_markets_by_slug: dict[str, dict[str, Any] | None] = {}
        self._last_rfq_pagination_meta: dict[str, Any] = {"complete": True, "pages_fetched": 0}
        self._ext_signals_cache: list[ExternalSignalRecord] = []
        self._opra_surfaces_cache: dict[str, OPRACrossAssetSnapshot] = {}
        self._ext_synced_mono: float = 0.0
        self._ext_cache_flags: tuple[Any, ...] | None = None

    def close(self) -> None:
        self.sec_edgar.close()
        self.noaa.close()
        if self._owns_client:
            self.http.close()

    # ----------------------------------------------------------------------- #
    # Polymarket US (ALL 10 categories + official PDFs + live L2 books + RFQs)
    # ----------------------------------------------------------------------- #

    def _pmus_api_get(self, path: str, params: Mapping[str, Any] | None = None) -> tuple[int, Any]:
        if self.creds.pmus is None:
            return 401, {"error": "pmus_unauthenticated"}
        hdrs = self.creds.pmus.sign_headers("GET", path)
        r = self.http.get(f"{PMUS_API}{path}", params=params, headers=hdrs)
        body = r.json() if r.headers.get("content-type", "").startswith("application/json") else r.text
        return r.status_code, body

    def _pmus_read_page(self, path: str, params: Mapping[str, Any]) -> tuple[int, Any]:
        """Retry the same cursor on a transient venue or transport failure."""
        delays = (1, 2, 4, 8, 16, 32) if self._owns_client else ()
        for attempt in range(len(delays) + 1):
            try:
                status, body = self._pmus_api_get(path, params)
            except httpx.TransportError:
                status, body = 503, {}
            if status not in (408, 425, 429) and status < 500:
                return status, body
            if attempt < len(delays):
                time.sleep(delays[attempt])
        return status, body

    def fetch_pmus_book(self, slug: str, *, min_api_qty: Fraction = Fraction(1, 100)) -> OrderBookLadder | None:
        """Fetch live L2 book retaining executable depth at `min_api_qty` (`0.01` via PMUS `/v2/orders`)."""
        try:
            r = self.http.get(f"{PMUS_GATEWAY}/markets/{slug}/book")
            if r.status_code != 200:
                return None
            md = r.json().get("marketData") or r.json()
            bids: list[PriceLevel] = []
            asks: list[PriceLevel] = []
            for row in md.get("bids") or []:
                px = _clamp_prob_frac(_frac(row.get("px")))
                qty = _frac(row.get("qty"))
                if px is not None and qty is not None and qty >= min_api_qty:
                    bids.append(PriceLevel(price=px, quantity=qty))
            for row in md.get("offers") or []:
                px = _clamp_prob_frac(_frac(row.get("px")))
                qty = _frac(row.get("qty"))
                if px is not None and qty is not None and qty >= min_api_qty:
                    asks.append(PriceLevel(price=px, quantity=qty))
            if not bids and not asks:
                return None
            return OrderBookLadder(bids=tuple(bids), asks=tuple(asks))
        except Exception:
            return None

    def fetch_pmus_market_by_slug(self, slug: str) -> dict[str, Any] | None:
        """Promote a single PMUS market via authenticated `GET /v1/market/slug/{slug}` (cached incl. misses)."""
        if not slug:
            return None
        if slug in self._promoted_pmus_markets_by_slug:
            return self._promoted_pmus_markets_by_slug[slug]
        st, body = self._pmus_read_page(f"/v1/market/slug/{slug}", {})
        if st != 200 or not isinstance(body, Mapping):
            if st == 404:
                self._promoted_pmus_markets_by_slug[slug] = None
            return None
        mkt = body.get("market") if isinstance(body.get("market"), Mapping) else body
        if not isinstance(mkt, Mapping) or not (mkt.get("slug") or slug):
            self._promoted_pmus_markets_by_slug[slug] = None
            return None
        raw_copy = dict(mkt)
        raw_copy.setdefault("slug", slug)
        self._promoted_pmus_markets_by_slug[slug] = raw_copy
        return raw_copy

    def fetch_pmus_books_ws_batch(
        self,
        raw_markets: Sequence[Mapping[str, Any]],
        *,
        min_api_qty: Fraction = Fraction(1, 100),
        ws_timeout_seconds: float = 3.5,
        chunk_size: int = 500,
    ) -> dict[str, OrderBookLadder]:
        """Hydrate full multi-level PMUS L2 ladders concurrently over `wss://api.polymarket.us/v1/ws/markets`."""
        if not raw_markets or self.creds.pmus is None:
            return {}
        chunks = [raw_markets[start : start + chunk_size] for start in range(0, len(raw_markets), chunk_size)]
        feed = PolymarketUSFeed(signer=self.creds.pmus, client=self.http)

        async def _gather_chunks() -> list[Any]:
            tasks = [
                feed.fetch_ws_book_snapshots(ch, timeout_seconds=ws_timeout_seconds)
                for ch in chunks
            ]
            return list(await asyncio.gather(*tasks, return_exceptions=True))

        try:
            chunk_results = _run_coro_sync(_gather_chunks())
        except Exception:
            return {}

        out: dict[str, OrderBookLadder] = {}
        for res in chunk_results:
            if isinstance(res, Exception) or not isinstance(res, list):
                continue
            for snap in res:
                cleaned = _clean_ladder_strict(snap.raw_ladder, min_api_qty=min_api_qty)
                if cleaned is not None:
                    out[snap.market_id] = cleaned
        return out

    def _fetch_pmus_raw_events_page(self, offset: int, limit: int = 100) -> tuple[int, list[dict[str, Any]], bool]:
        """Fetch one PMUS `/events` page with 1 retry on transient error -> `(offset, batch, ok)`."""
        params = {"active": "true", "closed": "false", "limit": limit, "offset": offset}
        for attempt in range(2):
            try:
                r = self.http.get(f"{PMUS_GATEWAY}/events", params=params)
                if r.status_code == 200:
                    batch = r.json().get("events") or []
                    if isinstance(batch, list):
                        return offset, batch, True
                if r.status_code in (429, 500, 502, 503, 504) and attempt == 0:
                    time.sleep(0.25)
                    continue
                return offset, [], False
            except Exception:
                if attempt == 0:
                    time.sleep(0.25)
                    continue
                return offset, [], False
        return offset, [], False

    def _sync_pmus_raw_catalog(
        self,
        *,
        max_events: int | None = None,
        force_full_sync: bool = False,
        max_pages_safety: int = 200,
    ) -> tuple[list[dict[str, Any]], dict[str, Any]]:
        """Layer 1 exhaustive concurrent PMUS catalog sync with persistent registry & fail-closed certificate."""
        eff_max = None if (max_events is None or max_events <= 0) else int(max_events)
        now_mono = time.monotonic()
        cache_fresh = (
            not force_full_sync
            and eff_max is None
            and bool(self._pmus_raw_events_by_slug)
            and bool(self._pmus_last_sync_meta.get("complete"))
            and self.catalog_refresh_ttl_sec > 0.0
            and (now_mono - self._pmus_catalog_synced_mono) < self.catalog_refresh_ttl_sec
        )
        if cache_fresh:
            # Fast volume-sorted delta sweep (top 2 pages) to refresh actively trading markets immediately!
            delta_pages = 0
            delta_slugs: set[str] = set()
            for d_off in (0, 100):
                try:
                    r = self.http.get(
                        f"{PMUS_GATEWAY}/events",
                        params={
                            "active": "true",
                            "closed": "false",
                            "limit": 100,
                            "offset": d_off,
                            "orderBy": "volume",
                            "ascending": "false",
                        },
                    )
                    if r.status_code == 200:
                        delta_pages += 1
                        for ev in r.json().get("events") or []:
                            slug = str(ev.get("slug") or ev.get("id") or "")
                            if slug:
                                self._pmus_raw_events_by_slug[slug] = ev
                                delta_slugs.add(slug)
                except Exception:
                    break
            self._pmus_last_delta_slugs = delta_slugs
            meta = dict(self._pmus_last_sync_meta)
            meta["from_cache"] = True
            meta["delta_pages_refreshed"] = delta_pages
            self._pmus_last_sync_meta = dict(meta)
            return list(self._pmus_raw_events_by_slug.values()), meta

        page_sz = 100
        pages_by_offset: dict[int, list[dict[str, Any]]] = {}
        pages_fetched = 0
        had_error = False
        hit_natural_end = False

        if eff_max is not None:
            for offset in range(0, eff_max, page_sz):
                lim = min(page_sz, eff_max - offset)
                _, batch, ok = self._fetch_pmus_raw_events_page(offset, lim)
                pages_fetched += 1
                if not ok:
                    had_error = True
                    break
                pages_by_offset[offset] = batch
                if len(batch) < lim:
                    hit_natural_end = True
                    break
        elif not self._owns_client or self.pmus_concurrency <= 1:
            for p_idx in range(max_pages_safety):
                offset = p_idx * page_sz
                _, batch, ok = self._fetch_pmus_raw_events_page(offset, page_sz)
                pages_fetched += 1
                if not ok:
                    had_error = True
                    break
                pages_by_offset[offset] = batch
                if len(batch) < page_sz:
                    hit_natural_end = True
                    break
        else:
            # Concurrent wave pagination: fetches all ~48 PMUS pages in ~1.5-2.5s!
            wave_sz = max(1, min(12, self.pmus_concurrency))
            next_page = 0
            with ThreadPoolExecutor(max_workers=wave_sz) as pool:
                while next_page < max_pages_safety and not hit_natural_end and not had_error:
                    wave_offsets = [
                        (next_page + i) * page_sz
                        for i in range(min(wave_sz, max_pages_safety - next_page))
                    ]
                    futs = [pool.submit(self._fetch_pmus_raw_events_page, off, page_sz) for off in wave_offsets]
                    wave_res = [f.result() for f in futs]
                    wave_res.sort(key=lambda t: t[0])
                    for off, batch, ok in wave_res:
                        pages_fetched += 1
                        if not ok:
                            had_error = True
                            break
                        pages_by_offset[off] = batch
                        if len(batch) < page_sz:
                            hit_natural_end = True
                            break
                    next_page += len(wave_offsets)

        dedup: dict[str, dict[str, Any]] = {}
        for off in sorted(pages_by_offset.keys()):
            for ev in pages_by_offset[off]:
                slug = str(ev.get("slug") or ev.get("id") or "")
                if slug:
                    dedup[slug] = ev

        trunc_reason = ""
        if eff_max is not None:
            trunc_reason = f"explicit_max_events_cap:{eff_max}"
        elif had_error:
            trunc_reason = "http_page_error"
        elif not hit_natural_end:
            trunc_reason = f"safety_page_limit:{max_pages_safety}"

        complete = (eff_max is None) and (not had_error) and hit_natural_end
        self._pmus_last_delta_slugs = set()
        if complete:
            self._pmus_raw_events_by_slug = dict(dedup)
            self._pmus_base_events_by_slug.clear()
            self._pmus_base_novel_cleared = False
            self._pmus_catalog_synced_mono = now_mono
        meta = {
            "complete": complete,
            "pages_fetched": pages_fetched,
            "truncated_reason": trunc_reason,
            "from_cache": False,
        }
        self._pmus_last_sync_meta = dict(meta)
        return list(dedup.values()), meta

    def _build_pmus_events_from_raw(
        self,
        raw_events: Sequence[Mapping[str, Any]],
        *,
        rulebooks: Mapping[str, RulebookDocument],
        l2_map: Mapping[str, OrderBookLadder],
        now: int,
    ) -> list[UniversalEvent]:
        events_out: list[UniversalEvent] = []
        for ev in raw_events:
            ev_slug = str(ev.get("slug") or ev.get("id") or "")
            if not ev_slug:
                continue
            cat = str(ev.get("category") or "unknown")
            active_raw = [m for m in (ev.get("markets") or []) if m.get("active", True) and not m.get("closed", False)]
            if not active_raw:
                continue
            is_me, crt = _infer_pmus_event_structure(ev, active_raw)
            ev_meta: dict[str, Any] = {
                "combos_meta": ev.get("combos") or {},
                "promoted_from_rfq": bool(ev.get("_promoted_from_rfq", False)),
            }
            urls = {str(m.get("contractTermsUrl") or "").strip() for m in active_raw}
            documents = [rulebooks.get(url) or self.pmus_terms._mem.get(url) for url in urls]
            explicit_me = ev.get("mutuallyExclusive", ev.get("mutually_exclusive"))
            conditional_terms = any(doc and doc.structured_sections.get("exclusivity_scope") == "requires_listing_binding"
                                    for doc in documents)
            if crt == "PMUS_ME" and (explicit_me is False or (conditional_terms and explicit_me is not True)):
                is_me, crt = False, ""
            # Only common terms can license a relation over the entire listed family.
            for m_raw in (active_raw[:1] if len(urls) == 1 else ()):
                t_url = str(m_raw.get("contractTermsUrl") or "").strip()
                d_pdf = rulebooks.get(t_url) or (self.pmus_terms._mem.get(t_url) if t_url else None)
                if d_pdf is not None:
                    if explicit_me is not False and d_pdf.structured_sections.get("is_mutually_exclusive_single_winner") == "true" and not is_me and not crt:
                        is_me, crt = True, "PMUS_ME"
                    if "cardinality_k" in d_pdf.structured_sections and "cardinality_k" not in ev_meta:
                        try:
                            ev_meta["cardinality_k"] = int(d_pdf.structured_sections["cardinality_k"])
                        except ValueError:
                            pass
                    if "has_tie_clause" in d_pdf.structured_sections:
                        ev_meta["has_tie_clause"] = (d_pdf.structured_sections["has_tie_clause"] == "true")
                    if "has_tiebreak_rule" in d_pdf.structured_sections:
                        ev_meta["has_tiebreak_rule"] = (d_pdf.structured_sections["has_tiebreak_rule"] == "true")
                    if "is_parameterized_rank_template" in d_pdf.structured_sections:
                        ev_meta["is_parameterized_rank_template"] = (
                            d_pdf.structured_sections["is_parameterized_rank_template"] == "true"
                        )
                    break

            ev_rule_deps: set[str] = set()
            binding = self.settlement_bounds.get(ev_slug)
            if binding and binding.applies(active_raw, {doc.uri: doc.content_sha256 for doc in documents if doc}):
                ev_meta.update(cardinality_k=binding.maximum, cardinality_relation="at_most",
                               cardinality_bound_source=binding.provenance)
                ev_rule_deps.add(binding.provenance)
                if binding.maximum > 1 and explicit_me is not True:
                    is_me, crt = False, ""
            if len(active_raw) > 1 and not crt and not ev_meta.get("cardinality_bound_source"):
                ev_meta["unbound_payout_group"] = True
            ev_sources: set[str] = set()
            if ev.get("resolutionSource"):
                ev_sources.add(str(ev["resolutionSource"]))

            mkts_out: list[UniversalMarket] = []
            for m in active_raw:
                m_slug = str(m.get("slug") or "")
                if not m_slug:
                    continue
                terms_url = str(m.get("contractTermsUrl") or "").strip()
                doc = rulebooks.get(terms_url) or (self.pmus_terms._mem.get(terms_url) if terms_url else None)
                m_rule_deps: set[str] = set()
                m_sources = set(ev_sources)
                if doc is not None:
                    m_rule_deps.add(doc.rule_dep_key)
                    ev_rule_deps.add(doc.rule_dep_key)
                    m_sources.update(doc.source_agencies[:4])

                ladder = l2_map.get(m_slug)
                if ladder is not None:
                    bb = ladder.bids[0].price if ladder.bids else _clamp_prob_frac(_frac(m.get("bestBidQuote")))
                    ba = ladder.asks[0].price if ladder.asks else _clamp_prob_frac(_frac(m.get("bestAskQuote")))
                    bq = ladder.bids[0].quantity if ladder.bids else Fraction(0)
                    aq = ladder.asks[0].quantity if ladder.asks else Fraction(0)
                else:
                    # ZERO fabricated `qty=1` placeholders: keep exact top-of-book prices for lossless screening,
                    # with honest `bid_qty=0, ask_qty=0, orderbook=None, has_l2=False` until WS/REST L2 hydrated!
                    bb = _clamp_prob_frac(_frac(m.get("bestBidQuote")))
                    ba = _clamp_prob_frac(_frac(m.get("bestAskQuote")))
                    bq = Fraction(0)
                    aq = Fraction(0)

                num_thr, thr_dir = _parse_pmus_numeric_threshold(m)
                clearing_struct = (
                    "mutually_exclusive"
                    if is_me
                    else ("directional_ladder" if crt in ("PMUS_DIR", "PMUS_TIME_LADDER") else "standalone")
                )
                first_seen = self.tracker.seen_markets.get(f"pmus:{m_slug}", now)
                mkts_out.append(
                    UniversalMarket(
                        venue=VenueKind.PMUS,
                        market_id=m_slug,
                        event_id=ev_slug,
                        category=cat,
                        subcategory=str(m.get("eventSubcategory") or ev.get("subcategory") or ""),
                        title=str(m.get("question") or m.get("title") or ev.get("title") or m_slug),
                        subtitle=str(m.get("titleShort") or m.get("title") or ""),
                        executable=True,
                        clearing_structure=clearing_struct,
                        best_bid=bb,
                        best_ask=ba,
                        bid_qty=bq,
                        ask_qty=aq,
                        orderbook=ladder,
                        close_time_ms=_parse_iso_ms(m.get("endDate") or ev.get("endDate")),
                        first_seen_ms=first_seen,
                        is_novel_listing=(f"pmus:{m_slug}" not in self.tracker.seen_markets),
                        fee_schedule=self.pmus_fees,
                        contract_terms_url=terms_url,
                        rules_text=(doc.raw_text[:2000] if doc is not None else str(m.get("description") or "")[:1000]),
                        settlement_sources=tuple(sorted(m_sources)),
                        rule_doc_deps=frozenset(m_rule_deps),
                        numeric_threshold=num_thr,
                        threshold_direction=thr_dir,
                        min_trade_qty=_frac(m.get("minimumTradeQty")) or Fraction(1, 100),
                        combo_enabled_flag=bool(m.get("comboEnabled")),
                        metadata={
                            "listing_description": str(m.get("description") or ""),
                            "raw_fee_coeff": m.get("feeCoefficient"),
                            "min_trade_qty": m.get("minimumTradeQty"),
                            "end_date": m.get("endDate"),
                            "has_l2": m_slug in l2_map,
                            "promoted_from_rfq": bool(ev.get("_promoted_from_rfq", False)),
                        },
                    )
                )

            if mkts_out:
                ev_first = self.tracker.seen_events.get(f"pmus:{ev_slug}", now)
                events_out.append(
                    UniversalEvent(
                        venue=VenueKind.PMUS,
                        event_id=ev_slug,
                        category=cat,
                        title=str(ev.get("title") or ev_slug),
                        markets=tuple(mkts_out),
                        mutually_exclusive=is_me,
                        collateral_return_type=crt,
                        settlement_sources=tuple(sorted(ev_sources)),
                        rule_doc_deps=frozenset(ev_rule_deps),
                        first_seen_ms=ev_first,
                        is_novel_listing=(f"pmus:{ev_slug}" not in self.tracker.seen_events),
                        metadata=ev_meta,
                    )
                )
        return events_out

    def fetch_pmus_events(
        self,
        *,
        max_events: int | None = None,
        fetch_rulebook_pdfs: bool = True,
        max_pdfs_per_pass: int = 100,
        enrich_l2_books_max: int = 40,
        hot_slugs: Sequence[str] = (),
        promote_missing_hot_slugs: bool = True,
        use_ws_l2: bool = True,
        force_full_sync: bool = False,
    ) -> tuple[list[UniversalEvent], dict[str, RulebookDocument]]:
        """Exhaustive Layer 1-3 PMUS catalog sync + first-class RFQ promotion + sound-screened WS L2 hydration."""
        raw_events, sync_meta = self._sync_pmus_raw_catalog(
            max_events=max_events,
            force_full_sync=force_full_sync,
        )
        now = _now_ms()

        # Index all raw markets by slug so we know immediately which `hot_slugs` are outside `/events`
        raw_mkt_by_slug: dict[str, dict[str, Any]] = {}
        for ev in raw_events:
            for m in ev.get("markets") or []:
                s = str(m.get("slug") or "")
                if s:
                    raw_mkt_by_slug[s] = m

        # Layer 2A: Concurrent + WS-first promotion of missing hot/RFQ constituent slugs!
        # Empirically ~82% of live PMUS RFQ legs (`tsc-*`, `astatc-*`, `asc-*`) live outside `/events`.
        # Fetch full REST metadata concurrently for up to 60 uncached slugs/pass (accumulating in cache),
        # and immediately promote ALL remaining active RFQ slugs via WS L2 directly (zero serial stall!).
        promoted_events: list[dict[str, Any]] = []
        promoted_slug_set: set[str] = set()
        promoted_count = 0
        if promote_missing_hot_slugs and hot_slugs:
            missing = [s for s in dict.fromkeys(hot_slugs) if s and s not in raw_mkt_by_slug]
            # Pace authenticated `/v1/market/slug/{slug}` metadata lookups gently on live client
            # (Cloudflare ~10 req/10s cap on api.polymarket.us!) while promoting 100% via WS L2 immediately!
            meta_cap = 4 if self._owns_client else 60
            uncached_meta = [s for s in missing if s not in self._promoted_pmus_markets_by_slug][:meta_cap]
            if uncached_meta:
                for idx_u, slug in enumerate(uncached_meta):
                    if self._owns_client and idx_u > 0:
                        time.sleep(0.15)
                    self.fetch_pmus_market_by_slug(slug)
            for slug in missing:
                pm = self._promoted_pmus_markets_by_slug.get(slug)
                if pm is None and slug in self._promoted_pmus_markets_by_slug:
                    # Explicitly known 404/invalid slug
                    continue
                if pm is not None:
                    if pm.get("closed") is True or pm.get("active") is False:
                        continue
                    mkt_dict = pm
                else:
                    # Promote immediately via WS L2 without stalling on 1,000+ REST metadata calls!
                    mkt_dict = {
                        "slug": slug,
                        "question": slug,
                        "category": "promoted_rfq",
                        "active": True,
                        "closed": False,
                        "minimumTradeQty": "0.01",
                    }
                raw_mkt_by_slug[slug] = mkt_dict
                promoted_slug_set.add(slug)
                promoted_count += 1
                promoted_events.append(
                    {
                        "slug": f"promoted:{slug}",
                        "title": str(mkt_dict.get("question") or mkt_dict.get("title") or slug),
                        "category": str(mkt_dict.get("category") or "promoted_rfq"),
                        "subcategory": str(mkt_dict.get("eventSubcategory") or ""),
                        "endDate": mkt_dict.get("endDate"),
                        "markets": [mkt_dict],
                        "_promoted_from_rfq": True,
                    }
                )
        all_raw_events = list(raw_events) + promoted_events

        # Pass 1: discover distinct contractTermsUrl PDFs (cached on disk after first fetch!)
        rulebooks: dict[str, RulebookDocument] = {}
        if fetch_rulebook_pdfs:
            fetched_urls: set[str] = set()
            seen_urls_ordered: list[str] = []
            for ev in all_raw_events:
                for m in ev.get("markets") or []:
                    u = str(m.get("contractTermsUrl") or "").strip()
                    if u and u not in fetched_urls:
                        fetched_urls.add(u)
                        seen_urls_ordered.append(u)
            for u in seen_urls_ordered[:max_pdfs_per_pass]:
                doc = self.pmus_terms.get_or_fetch(u)
                if doc is not None:
                    rulebooks[doc.uri] = doc

        # Layer 3: Reuse cached base UniversalEvents on warm ticks (rebuilding ONLY delta + promoted events!),
        # then run EXACT O(n) lossless screening over 100% of PMUS!
        if sync_meta.get("from_cache") and self._pmus_base_events_by_slug:
            if not self._pmus_base_novel_cleared and self.tracker.seen_events:
                for k_ev, ev_c in list(self._pmus_base_events_by_slug.items()):
                    if ev_c.is_novel_listing or any(m.is_novel_listing for m in ev_c.markets):
                        self._pmus_base_events_by_slug[k_ev] = replace(
                            ev_c,
                            is_novel_listing=False,
                            markets=tuple(
                                replace(m, is_novel_listing=False) if m.is_novel_listing else m
                                for m in ev_c.markets
                            ),
                        )
                self._pmus_base_novel_cleared = True
            delta_raw = [
                self._pmus_raw_events_by_slug[s]
                for s in self._pmus_last_delta_slugs
                if s in self._pmus_raw_events_by_slug
            ]
            if delta_raw:
                for ev_upd in self._build_pmus_events_from_raw(delta_raw, rulebooks=rulebooks, l2_map={}, now=now):
                    self._pmus_base_events_by_slug[ev_upd.event_id] = ev_upd
            promo_built = (
                self._build_pmus_events_from_raw(promoted_events, rulebooks=rulebooks, l2_map={}, now=now)
                if promoted_events
                else []
            )
            prelim_events = list(self._pmus_base_events_by_slug.values()) + promo_built
        else:
            base_built = self._build_pmus_events_from_raw(raw_events, rulebooks=rulebooks, l2_map={}, now=now)
            if sync_meta.get("complete") and max_events is None:
                self._pmus_base_events_by_slug = {e.event_id: e for e in base_built}
                self._pmus_base_novel_cleared = bool(self.tracker.seen_events)
            promo_built = (
                self._build_pmus_events_from_raw(promoted_events, rulebooks=rulebooks, l2_map={}, now=now)
                if promoted_events
                else []
            )
            prelim_events = base_built + promo_built

        critical_l2_slugs: list[str] = []
        seen_l2: set[str] = set()
        screened_me_cnt = 0
        screened_dir_cnt = 0

        def _add_slug(slug: str, dest: list[str]) -> None:
            if slug and slug not in seen_l2:
                seen_l2.add(slug)
                dest.append(slug)

        # (1) 100% of hot slugs (carried inventory + active RFQ legs + recurring historical RFQ legs)
        for s in hot_slugs:
            _add_slug(s, critical_l2_slugs)

        # (2) 100% of quoted candidate legs from EVERY event passing the exact lossless fee-adjusted screen!
        for ev_obj in prelim_events:
            if (ev_obj.mutually_exclusive or ev_obj.metadata.get("cardinality_bound_source")
                    or ev_obj.metadata.get("unbound_payout_group")):
                k_val = int(ev_obj.metadata.get("cardinality_k") or 1)
                can_arb, _, _ = sound_me_event_has_potential_surplus(
                    ev_obj,
                    fees=self.pmus_fees,
                    cardinality_k=k_val,
                    include_fees=True,
                    check_long_partition=bool(ev_obj.metadata.get("exhaustive_verified", False)),
                )
                if can_arb:
                    screened_me_cnt += 1
                    for m in ev_obj.markets:
                        if m.best_bid is not None or m.best_ask is not None:
                            _add_slug(m.market_id, critical_l2_slugs)
            elif ev_obj.collateral_return_type in ("PMUS_DIR", "PMUS_TIME_LADDER"):
                if sound_ladder_has_monotone_violation(ev_obj):
                    screened_dir_cnt += 1
                    for m in ev_obj.markets:
                        if m.best_bid is not None or m.best_ask is not None:
                            _add_slug(m.market_id, critical_l2_slugs)

        # (3) Balanced multi-category tight-spread sample (for continuous calibration & FTAP audit)
        extra_sample_slugs: list[str] = []
        if enrich_l2_books_max > 0:
            by_cat: dict[str, list[str]] = {}
            for ev_obj in prelim_events:
                for m in ev_obj.markets[:4]:
                    if (
                        m.best_bid is not None
                        and m.best_ask is not None
                        and Fraction(0) < (m.best_ask - m.best_bid) <= Fraction(5, 100)
                        and m.market_id not in seen_l2
                    ):
                        by_cat.setdefault(ev_obj.category, []).append(m.market_id)
            cats = sorted(by_cat.keys())
            while len(extra_sample_slugs) < enrich_l2_books_max and any(by_cat.values()):
                progressed = False
                for c in cats:
                    if by_cat[c] and len(extra_sample_slugs) < enrich_l2_books_max:
                        cand_s = by_cat[c].pop(0)
                        if cand_s not in seen_l2:
                            seen_l2.add(cand_s)
                            extra_sample_slugs.append(cand_s)
                        progressed = True
                if not progressed:
                    break

        all_l2_slugs = critical_l2_slugs + extra_sample_slugs
        l2_map: dict[str, OrderBookLadder] = {}
        ws_hydrated_cnt = 0

        # Layer 2B: ONE authenticated PMUS WS batch session hydrates the ENTIRE hot set in 40-slug frames!
        if all_l2_slugs and use_ws_l2 and self.creds.pmus is not None:
            ws_raw_mkts = [
                raw_mkt_by_slug.get(s, {"slug": s, "active": True, "closed": False})
                for s in all_l2_slugs
            ]
            ws_books = self.fetch_pmus_books_ws_batch(ws_raw_mkts)
            l2_map.update(ws_books)
            ws_hydrated_cnt = len(ws_books)

        # REST fallback strictly for non-promoted catalog slugs missed by WS (zero redundant REST storms
        # on dead promoted RFQ slugs that WS just returned empty on!).
        missed_critical = [
            s
            for s in critical_l2_slugs
            if s not in l2_map and (ws_hydrated_cnt == 0 or s not in promoted_slug_set)
        ][:20]
        if missed_critical:
            if not self._owns_client or len(missed_critical) <= 3:
                for s in missed_critical:
                    bk = self.fetch_pmus_book(s)
                    if bk is not None:
                        l2_map[s] = bk
            else:
                with ThreadPoolExecutor(max_workers=min(8, len(missed_critical))) as pool:
                    for s, bk in zip(missed_critical, pool.map(self.fetch_pmus_book, missed_critical)):
                        if bk is not None:
                            l2_map[s] = bk

        # Rebuild ONLY affected events (events containing at least one hydrated market) to stay blazing fast!
        if l2_map:
            hydrated_slugs = set(l2_map.keys())
            raw_by_ev_slug = {str(e.get("slug") or e.get("id") or ""): e for e in all_raw_events}
            final_events: list[UniversalEvent] = []
            for ev_obj in prelim_events:
                if any(m.market_id in hydrated_slugs for m in ev_obj.markets):
                    raw_ev = raw_by_ev_slug.get(ev_obj.event_id)
                    if raw_ev is not None:
                        rebuilt = self._build_pmus_events_from_raw(
                            [raw_ev], rulebooks=rulebooks, l2_map=l2_map, now=now
                        )
                        if rebuilt:
                            final_events.append(rebuilt[0])
                            continue
                final_events.append(ev_obj)
        else:
            final_events = prelim_events

        self._pmus_last_sync_meta.update(
            {
                "ws_l2_hydrated": ws_hydrated_cnt,
                "total_l2_hydrated": len(l2_map),
                "sound_screened_me": screened_me_cnt,
                "sound_screened_dir": screened_dir_cnt,
                "promoted_markets": promoted_count,
                "active_events": len(final_events),
                "active_markets": sum(len(e.markets) for e in final_events),
            }
        )
        return final_events, rulebooks

    def _fetch_pmus_raw_rfqs_paginated(
        self,
        *,
        limit: int | None = None,
        paginate_all: bool = True,
        max_pages: int | None = None,
    ) -> tuple[list[dict[str, Any]], bool, int]:
        """Paginate open `/v1/rfqs` via `cursor` (`status=RFQ_STATUS_OPEN`) so ZERO open RFQs are dropped."""
        per_page = 100 if (limit is None or limit <= 0) else min(100, int(limit))
        raw_rfqs: list[dict[str, Any]] = []
        seen_ids: set[str] = set()
        cursor: str | None = None
        seen_cursors: set[str] = set()
        pages_fetched = 0
        had_error = False
        exhausted = False

        while max_pages is None or pages_fetched < max(1, max_pages):
            page_idx = pages_fetched
            params: dict[str, Any] = {"limit": per_page, "status": "RFQ_STATUS_OPEN"}
            if cursor:
                params["cursor"] = cursor
            if self._owns_client and page_idx:
                time.sleep(1)
            st, data = self._pmus_read_page("/v1/rfqs", params)
            pages_fetched += 1
            if st != 200 or not isinstance(data, Mapping):
                had_error = True
                break
            batch = data.get("rfqs") or []
            for r in batch:
                rid = str(r.get("id") or "")
                if rid and rid not in seen_ids:
                    seen_ids.add(rid)
                    raw_rfqs.append(r)
            next_cur = data.get("cursor") or None
            if not paginate_all:
                exhausted = not next_cur
                break
            if limit is not None and limit > 0 and len(raw_rfqs) >= limit:
                raw_rfqs = raw_rfqs[:limit]
                exhausted = not next_cur
                break
            if not next_cur:
                exhausted = True
                break
            if str(next_cur) in seen_cursors:
                break
            seen_cursors.add(str(next_cur))
            cursor = str(next_cur)

        self._last_rfq_pagination_meta = {
            "complete": (not had_error) and exhausted,
            "pages_fetched": pages_fetched,
        }
        return raw_rfqs, ((not had_error) and exhausted), pages_fetched

    def _build_rfq_observations(
        self,
        raw_rfqs: Sequence[Mapping[str, Any]],
        *,
        known_books: Mapping[str, OrderBookLadder] | None = None,
        max_leg_count_for_book_fetch: int = 50,
        max_rfqs_enriched: int = 1000,
        max_unique_leg_books: int = 0,
    ) -> list[LiveRFQObservation]:
        now = _now_ms()
        book_cache: dict[str, OrderBookLadder | None] = dict(known_books) if known_books else {}
        fetched_new_books = 0
        enriched_count = 0
        out: list[LiveRFQObservation] = []

        for r in raw_rfqs:
            rfq_id = str(r.get("id") or "")
            sym = str(r.get("symbol") or "")
            raw_legs = r.get("comboLegs") or []
            if not rfq_id or not sym or not raw_legs:
                continue

            do_enrich = (
                2 <= len(raw_legs) <= max_leg_count_for_book_fetch
                and enriched_count < max_rfqs_enriched
            )
            if do_enrich:
                enriched_count += 1

            legs_out: list[LiveRFQLeg] = []
            for leg in raw_legs:
                l_slug = str(leg.get("symbol") or "")
                l_side = str(leg.get("side") or "SIDE_BUY")
                bb = ba = None
                bq = aq = Fraction(0)
                if do_enrich and l_slug:
                    if l_slug not in book_cache and fetched_new_books < max_unique_leg_books:
                        book_cache[l_slug] = self.fetch_pmus_book(l_slug)
                        fetched_new_books += 1
                    bk = book_cache.get(l_slug)
                    if bk is not None:
                        if bk.bids:
                            bb, bq = bk.bids[0].price, bk.bids[0].quantity
                        if bk.asks:
                            ba, aq = bk.asks[0].price, bk.asks[0].quantity
                legs_out.append(
                    LiveRFQLeg(
                        market_id=l_slug,
                        side=l_side,
                        best_bid=bb,
                        best_ask=ba,
                        bid_qty=bq,
                        ask_qty=aq,
                    )
                )

            out.append(
                LiveRFQObservation(
                    rfq_id=rfq_id,
                    combo_symbol=sym,
                    cash_order_qty_usd=_frac(r.get("cashOrderQty")),
                    legs=tuple(legs_out),
                    status=str(r.get("status") or ""),
                    tick_size=_frac(r.get("tickSize")) or Fraction(1, 10_000),
                    existing_quote_count=0,
                    best_existing_quote=None,
                    created_at_ms=_parse_iso_ms(r.get("createdTime")) or now,
                    observed_at_ms=now,
                    order_qty_contracts=_frac(r.get("orderQty") or r.get("qtyDecimal") or r.get("quantity")),
                    quotes_queried=False,
                    quote_visibility="private_to_requester",
                )
            )
        return out

    def fetch_pmus_live_rfqs(
        self,
        *,
        limit: int | None = None,
        paginate_all: bool = True,
        max_pages: int | None = None,
        max_leg_count_for_book_fetch: int = 50,
        max_rfqs_enriched: int = 1000,
        max_unique_leg_books: int = 250,
        known_books: Mapping[str, OrderBookLadder] | None = None,
    ) -> list[LiveRFQObservation]:
        """Stream ALL live open PMUS customer RFQs via cursor pagination (`2..50` legs) with straight-leg L2 books."""
        raw_rfqs, _, _ = self._fetch_pmus_raw_rfqs_paginated(
            limit=limit, paginate_all=paginate_all, max_pages=max_pages
        )
        return self._build_rfq_observations(
            raw_rfqs,
            known_books=known_books,
            max_leg_count_for_book_fetch=max_leg_count_for_book_fetch,
            max_rfqs_enriched=max_rfqs_enriched,
            max_unique_leg_books=max_unique_leg_books,
        )

    def fetch_pmus_rfq_trades(self, *, limit: int = 100, window_end_ms: int | None = None) -> list[PublicRFQTradePrint]:
        """Read a time-bounded public feed. A first latest-page bootstrap is labeled explicitly."""
        now = _now_ms() if window_end_ms is None else window_end_ms
        start = self._trade_since_ms
        def iso(t: int) -> str:
            return datetime.fromtimestamp(t / 1000, timezone.utc).isoformat(timespec="milliseconds")
        params: dict[str, Any] = {"limit": min(100, max(1, limit)), "endTime": iso(now)}
        if start is not None:
            params["startTime"] = iso(start)
        rows = {}
        seen = set()
        pages = 0
        complete = False
        while True:
            if pages and self._owns_client:
                time.sleep(1)
            st, data = self._pmus_read_page("/v1/rfqs/trades", params)
            pages += 1
            if st != 200 or not isinstance(data, Mapping):
                break
            for trade in data.get("trades", ()):
                if trade.get("tradeId"):
                    rows[trade["tradeId"]] = trade
            cursor = data.get("cursor")
            if not cursor:
                complete = True
                break
            if start is None or cursor in seen:
                break
            seen.add(cursor)
            params["cursor"] = cursor
        self._trade_coverage = dict(public_trade_start_ms=start, public_trade_end_ms=now,
                                    public_trade_pages=pages, public_trade_window_complete=complete)
        if complete or (start is None and rows):
            # Re-read the preceding complete interval to catch eventual publication.
            self._trade_since_ms = self._previous_trade_end_ms or start or now
            self._previous_trade_end_ms = now
        out: list[PublicRFQTradePrint] = []
        for tr in rows.values():
            tid = str(tr.get("tradeId") or "")
            sym = str(tr.get("symbol") or "")
            px = _clamp_prob_frac(_frac(tr.get("price")))
            qty = _frac(tr.get("qtyDecimal") or tr.get("qty"))
            if not tid or not sym or px is None or qty is None or qty <= 0:
                continue
            out.append(
                PublicRFQTradePrint(
                    trade_id=tid,
                    combo_symbol=sym,
                    price=px,
                    qty_decimal=qty,
                    aggressor_side=str(tr.get("aggressorSide") or ""),
                    executed_at_ms=_parse_iso_ms(tr.get("executedTime")) or now,
                )
            )
        return out

    def attach_trade_terms(self, trades: Sequence[PublicRFQTradePrint], rfqs: Sequence[Mapping[str, Any]]) -> list[PublicRFQTradePrint]:
        def signed(raw: Sequence[Mapping[str, Any]]) -> tuple[tuple[str, str], ...]:
            pairs = tuple((leg.get("symbol", ""), leg.get("side", "")) for leg in raw)
            if not all(m and side in ("SIDE_BUY", "SIDE_SELL") for m, side in pairs):
                return ()
            return pairs if len({m for m, _ in pairs}) == len(pairs) else ()

        for rfq in rfqs:
            legs = signed(rfq.get("comboLegs") or ())
            if legs and rfq.get("symbol"):
                self._known_trade_legs[rfq["symbol"]] = legs
        missing = {t.combo_symbol for t in trades if t.combo_symbol not in self._known_trade_legs}
        def lookup(symbol: str) -> tuple[str, tuple[tuple[str, str], ...]]:
            st, body = self._pmus_read_page("/v1/combos", {"symbol": symbol})
            if st == 200 and isinstance(body, Mapping):
                for combo in body.get("combos", ()):
                    if combo.get("id") == symbol:
                        return symbol, signed(combo.get("legs") or ())
                # The RFQ trade feed also contains straight instruments.
                market = self.fetch_pmus_market_by_slug(symbol)
                if market and market.get("slug") == symbol and market.get("outcomes") in ('["Yes","No"]', ["Yes","No"]):
                    return symbol, ((symbol,"SIDE_BUY"),)
            return symbol, ()
        if missing:
            with ThreadPoolExecutor(max_workers=min(self.pmus_concurrency, len(missing))) as workers:
                for symbol, legs in workers.map(lookup, sorted(missing)):
                    if legs:
                        self._known_trade_legs[symbol] = legs
        return [replace(t, signed_legs=self._known_trade_legs.get(t.combo_symbol, ())) for t in trades]

    # ----------------------------------------------------------------------- #
    # Kalshi (ALL 12 categories + exhaustive cursor sync + 100-ticker L2 batch)
    # ----------------------------------------------------------------------- #

    def _sync_kalshi_raw_catalog(
        self,
        *,
        max_events: int | None = None,
        force_full_sync: bool = False,
        max_pages_safety: int = 200,
    ) -> tuple[list[dict[str, Any]], dict[str, Any]]:
        """Layer 1 exhaustive Kalshi `limit=200` cursor pagination with persistent registry & completeness flag."""
        eff_max = None if (max_events is None or max_events <= 0) else int(max_events)
        now_mono = time.monotonic()
        cache_fresh = (
            not force_full_sync
            and eff_max is None
            and bool(self._kalshi_raw_events_by_ticker)
            and bool(self._kalshi_last_sync_meta.get("complete"))
            and self.catalog_refresh_ttl_sec > 0.0
            and (now_mono - self._kalshi_catalog_synced_mono) < self.catalog_refresh_ttl_sec
        )
        if cache_fresh:
            meta = dict(self._kalshi_last_sync_meta)
            meta["from_cache"] = True
            self._kalshi_last_sync_meta = dict(meta)
            return list(self._kalshi_raw_events_by_ticker.values()), meta

        raw_events_by_tkr: dict[str, dict[str, Any]] = {}
        cursor: str | None = None
        seen_cursors: set[str] = set()
        pages_fetched = 0
        had_error = False
        hit_natural_end = False

        while pages_fetched < max_pages_safety:
            if eff_max is not None and len(raw_events_by_tkr) >= eff_max:
                break
            req_lim = 200 if eff_max is None else min(200, eff_max - len(raw_events_by_tkr))
            params: dict[str, Any] = {
                "limit": req_lim,
                "status": "open",
                "with_nested_markets": "true",
            }
            if cursor:
                params["cursor"] = cursor

            page_ok = False
            payload: dict[str, Any] = {}
            for attempt in range(2):
                try:
                    r = self.http.get(f"{KALSHI_BASE}/trade-api/v2/events", params=params)
                    if r.status_code == 200:
                        payload = r.json()
                        page_ok = True
                        break
                    if r.status_code in (429, 500, 502, 503, 504) and attempt == 0:
                        time.sleep(0.3)
                        continue
                    break
                except Exception:
                    if attempt == 0:
                        time.sleep(0.3)
                        continue
                    break

            pages_fetched += 1
            if not page_ok:
                had_error = True
                break

            batch = payload.get("events") or []
            for ev in batch:
                et = str(ev.get("event_ticker") or "")
                if et:
                    raw_events_by_tkr[et] = ev
            next_cur = payload.get("cursor") or None
            if not next_cur or str(next_cur) in seen_cursors or (not batch and not next_cur):
                hit_natural_end = True
                break
            seen_cursors.add(str(next_cur))
            cursor = str(next_cur)

        trunc_reason = ""
        if eff_max is not None:
            trunc_reason = f"explicit_max_events_cap:{eff_max}"
        elif had_error:
            trunc_reason = "http_page_error"
        elif not hit_natural_end:
            trunc_reason = f"safety_page_limit:{max_pages_safety}"

        complete = (eff_max is None) and (not had_error) and hit_natural_end
        if complete:
            self._kalshi_raw_events_by_ticker = dict(raw_events_by_tkr)
            self._kalshi_base_events_by_ticker.clear()
            self._kalshi_base_rulebooks.clear()
            self._kalshi_base_novel_cleared = False
            self._kalshi_catalog_synced_mono = now_mono
        meta = {
            "complete": complete,
            "pages_fetched": pages_fetched,
            "truncated_reason": trunc_reason,
            "from_cache": False,
        }
        self._kalshi_last_sync_meta = dict(meta)
        return list(raw_events_by_tkr.values()), meta

    def fetch_kalshi_books_batch(
        self,
        tickers: Sequence[str],
        *,
        market_meta: Mapping[str, Mapping[str, Any]] | None = None,
    ) -> dict[str, OrderBookLadder]:
        """Hydrate real multi-level Kalshi L2 ladders in concurrent 100-ticker batches."""
        uniq = list(dict.fromkeys(t for t in tickers if t))
        if not uniq:
            return {}
        out: dict[str, OrderBookLadder] = {}
        chunks = [uniq[i : i + 100] for i in range(0, len(uniq), 100)]

        def _fetch_chunk(ch: list[str]) -> list[Any]:
            kf = KalshiFeed(signer=self.creds.kalshi, client=self.http)
            try:
                return kf.fetch_batch_orderbooks(ch, market_meta=market_meta)
            except Exception:
                return []

        if not self._owns_client or len(chunks) <= 1:
            all_snaps = [s for ch in chunks for s in _fetch_chunk(ch)]
        else:
            with ThreadPoolExecutor(max_workers=min(6, len(chunks))) as pool:
                all_snaps = [s for batch in pool.map(_fetch_chunk, chunks) for s in batch]
        for snap in all_snaps:
            cleaned = _clean_ladder_strict(snap.raw_ladder, min_api_qty=Fraction(1, 100))
            if cleaned is not None:
                out[snap.market_id] = cleaned
        return out

    def _build_kalshi_events_from_raw(
        self,
        raw_events: Sequence[Mapping[str, Any]],
        *,
        l2_map: Mapping[str, OrderBookLadder],
        now: int,
    ) -> tuple[list[UniversalEvent], dict[str, RulebookDocument]]:
        events_out: list[UniversalEvent] = []
        rulebooks: dict[str, RulebookDocument] = {}

        for ev in raw_events:
            ev_ticker = str(ev.get("event_ticker") or "")
            if not ev_ticker:
                continue
            cat = str(ev.get("category") or "unknown")
            crt = str(ev.get("collateral_return_type") or "")
            is_me = bool(ev.get("mutually_exclusive")) or (crt == "MECNET")
            sources = tuple(
                str(s.get("name") or s.get("url") or "").strip()
                for s in (ev.get("settlement_sources") or [])
                if isinstance(s, Mapping) and (s.get("name") or s.get("url"))
            )
            raw_mkts = [m for m in (ev.get("markets") or []) if str(m.get("status") or "") in ("active", "open")]
            if not raw_mkts:
                continue

            rp0 = str(raw_mkts[0].get("rules_primary") or "")
            rs0 = str(raw_mkts[0].get("rules_secondary") or "")
            doc = build_kalshi_rulebook_doc(ev_ticker, str(ev.get("title") or ev_ticker), rp0, rs0, sources)
            rulebooks[doc.uri] = doc
            ev_rule_deps = frozenset({doc.rule_dep_key})

            mkts_out: list[UniversalMarket] = []
            for m in raw_mkts:
                ticker = str(m.get("ticker") or "")
                if not ticker:
                    continue
                ladder = l2_map.get(ticker)
                if ladder is not None:
                    bb = ladder.bids[0].price if ladder.bids else _clamp_prob_frac(_frac(m.get("yes_bid_dollars")))
                    ba = ladder.asks[0].price if ladder.asks else _clamp_prob_frac(_frac(m.get("yes_ask_dollars")))
                    bq = ladder.bids[0].quantity if ladder.bids else Fraction(0)
                    aq = ladder.asks[0].quantity if ladder.asks else Fraction(0)
                else:
                    bb = _clamp_prob_frac(_frac(m.get("yes_bid_dollars")))
                    ba = _clamp_prob_frac(_frac(m.get("yes_ask_dollars")))
                    # Use ONLY genuine exchange-reported top-of-book size (NEVER fabricate `qty=1`!)
                    bq = _frac(m.get("yes_bid_size_fp")) or Fraction(0)
                    aq = _frac(m.get("yes_ask_size_fp")) or Fraction(0)
                    ladder = _build_top_ladder(bb, bq, ba, aq)
                num_thr, thr_dir = _parse_kalshi_numeric_threshold(m)
                clearing_struct = (
                    "mutually_exclusive"
                    if is_me
                    else ("directional_ladder" if crt == "DIRECNET" else "standalone")
                )
                first_seen = self.tracker.seen_markets.get(f"kalshi:{ticker}", now)
                mkts_out.append(
                    UniversalMarket(
                        venue=VenueKind.KALSHI,
                        market_id=ticker,
                        event_id=ev_ticker,
                        category=cat,
                        subcategory=str(ev.get("series_ticker") or ""),
                        title=str(m.get("title") or ev.get("title") or ticker),
                        subtitle=str(m.get("yes_sub_title") or ""),
                        executable=True,
                        clearing_structure=clearing_struct,
                        best_bid=bb,
                        best_ask=ba,
                        bid_qty=bq,
                        ask_qty=aq,
                        orderbook=ladder,
                        close_time_ms=_parse_iso_ms(m.get("close_time") or m.get("expected_expiration_time")),
                        first_seen_ms=first_seen,
                        is_novel_listing=(f"kalshi:{ticker}" not in self.tracker.seen_markets),
                        fee_schedule=self.kalshi_fees,
                        contract_terms_url=doc.uri,
                        rules_text=f"{m.get('rules_primary') or ''}\n{m.get('rules_secondary') or ''}".strip()[:2000],
                        settlement_sources=sources,
                        rule_doc_deps=ev_rule_deps,
                        numeric_threshold=num_thr,
                        threshold_direction=thr_dir,
                        metadata={
                            "exchange_index": m.get("exchange_index"),
                            "strike_type": m.get("strike_type"),
                            "volume_24h": m.get("volume_24h_fp"),
                            "open_interest": m.get("open_interest_fp"),
                            "collateral_return_type": crt,
                            "has_l2": ticker in l2_map,
                        },
                    )
                )

            if mkts_out:
                ev_first = self.tracker.seen_events.get(f"kalshi:{ev_ticker}", now)
                events_out.append(
                    UniversalEvent(
                        venue=VenueKind.KALSHI,
                        event_id=ev_ticker,
                        category=cat,
                        title=str(ev.get("title") or ev_ticker),
                        markets=tuple(mkts_out),
                        mutually_exclusive=is_me,
                        collateral_return_type=crt,
                        settlement_sources=sources,
                        rule_doc_deps=ev_rule_deps,
                        first_seen_ms=ev_first,
                        is_novel_listing=(f"kalshi:{ev_ticker}" not in self.tracker.seen_events),
                        metadata={"series_ticker": ev.get("series_ticker"), "exchange_index": ev.get("exchange_index")},
                    )
                )
        return events_out, rulebooks

    def fetch_kalshi_events(
        self,
        *,
        max_events: int | None = None,
        hot_tickers: Sequence[str] = (),
        enrich_batch_l2: bool = True,
        force_full_sync: bool = False,
    ) -> tuple[list[UniversalEvent], dict[str, RulebookDocument]]:
        """Exhaustive Layer 1-3 Kalshi sync + lossless sound screening + 100-ticker batch L2 orderbooks."""
        raw_events, k_sync_meta = self._sync_kalshi_raw_catalog(
            max_events=max_events,
            force_full_sync=force_full_sync,
        )
        now = _now_ms()
        if k_sync_meta.get("from_cache") and self._kalshi_base_events_by_ticker:
            if not self._kalshi_base_novel_cleared and self.tracker.seen_events:
                for k_ev, ev_c in list(self._kalshi_base_events_by_ticker.items()):
                    if ev_c.is_novel_listing or any(m.is_novel_listing for m in ev_c.markets):
                        self._kalshi_base_events_by_ticker[k_ev] = replace(
                            ev_c,
                            is_novel_listing=False,
                            markets=tuple(
                                replace(m, is_novel_listing=False) if m.is_novel_listing else m
                                for m in ev_c.markets
                            ),
                        )
                self._kalshi_base_novel_cleared = True
            prelim_events = list(self._kalshi_base_events_by_ticker.values())
            rulebooks = dict(self._kalshi_base_rulebooks)
        else:
            prelim_events, rulebooks = self._build_kalshi_events_from_raw(raw_events, l2_map={}, now=now)
            if k_sync_meta.get("complete") and max_events is None:
                self._kalshi_base_events_by_ticker = {e.event_id: e for e in prelim_events}
                self._kalshi_base_rulebooks = dict(rulebooks)
                self._kalshi_base_novel_cleared = bool(self.tracker.seen_events)

        # Layer 3 exact lossless O(n) screen across 100% of open Kalshi events -> hydrate full L2 via 100-ticker batch!
        l2_tickers: list[str] = []
        seen_t: set[str] = set()
        screened_me_cnt = 0
        screened_dir_cnt = 0

        for t in hot_tickers:
            if t and t not in seen_t:
                seen_t.add(t)
                l2_tickers.append(t)

        for ev_obj in prelim_events:
            if ev_obj.mutually_exclusive:
                can_arb, _, _ = sound_me_event_has_potential_surplus(
                    ev_obj,
                    fees=self.kalshi_fees,
                    cardinality_k=1,
                    include_fees=True,
                    check_long_partition=bool(ev_obj.metadata.get("exhaustive_verified", False)),
                )
                if can_arb:
                    screened_me_cnt += 1
                    for m in ev_obj.markets:
                        if (m.best_bid is not None or m.best_ask is not None) and m.market_id not in seen_t:
                            seen_t.add(m.market_id)
                            l2_tickers.append(m.market_id)
            elif ev_obj.collateral_return_type == "DIRECNET":
                if sound_ladder_has_monotone_violation(ev_obj):
                    screened_dir_cnt += 1
                    for m in ev_obj.markets:
                        if (m.best_bid is not None or m.best_ask is not None) and m.market_id not in seen_t:
                            seen_t.add(m.market_id)
                            l2_tickers.append(m.market_id)

        l2_map: dict[str, OrderBookLadder] = {}
        if enrich_batch_l2 and l2_tickers:
            raw_mkt_meta: dict[str, Mapping[str, Any]] = {}
            t_set = set(l2_tickers)
            for ev in raw_events:
                for m in ev.get("markets") or []:
                    tkr = str(m.get("ticker") or "")
                    if tkr in t_set:
                        raw_mkt_meta[tkr] = m
            l2_map = self.fetch_kalshi_books_batch(l2_tickers, market_meta=raw_mkt_meta)

        if l2_map:
            hydrated_t = set(l2_map.keys())
            raw_by_et = {str(e.get("event_ticker") or ""): e for e in raw_events}
            final_events: list[UniversalEvent] = []
            for ev_obj in prelim_events:
                if any(m.market_id in hydrated_t for m in ev_obj.markets):
                    raw_ev = raw_by_et.get(ev_obj.event_id)
                    if raw_ev is not None:
                        rebuilt, rb_upd = self._build_kalshi_events_from_raw([raw_ev], l2_map=l2_map, now=now)
                        rulebooks.update(rb_upd)
                        if rebuilt:
                            final_events.append(rebuilt[0])
                            continue
                final_events.append(ev_obj)
        else:
            final_events = prelim_events

        self._kalshi_last_sync_meta.update(
            {
                "batch_l2_hydrated": len(l2_map),
                "sound_screened_me": screened_me_cnt,
                "sound_screened_dir": screened_dir_cnt,
                "active_events": len(final_events),
                "active_markets": sum(len(e.markets) for e in final_events),
            }
        )
        return final_events, rulebooks

    # ----------------------------------------------------------------------- #
    # Polymarket International Governance Clarifications (SIGNAL-ONLY!)
    # ----------------------------------------------------------------------- #

    def fetch_pm_intl_clarifications(self, *, limit: int = 20) -> list[ExternalSignalRecord]:
        """Read-only non-executable PM Intl governance clarifications (NEVER tradeable!)."""
        url = f"{PM_INTL_GAMMA}/events"
        try:
            r = self.http.get(url, params={"limit": limit, "active": "true", "closed": "false", "order": "updatedAt", "ascending": "false"})
            if r.status_code != 200:
                return []
            rows = r.json() if isinstance(r.json(), list) else []
        except Exception:
            return []
        now = _now_ms()
        out: list[ExternalSignalRecord] = []
        for ev in rows[:limit]:
            if not isinstance(ev, Mapping):
                continue
            slug = str(ev.get("slug") or ev.get("id") or "")
            if not slug:
                continue
            payload = {
                "slug": slug,
                "title": str(ev.get("title") or ""),
                "updated_at": ev.get("updatedAt"),
                "executable": False,
                "venue": VenueKind.PM_INTL_SIGNAL.value,
            }
            out.append(
                ExternalSignalRecord(
                    signal_id=f"pm_intl:{slug}",
                    source_family="pm_intl_clarification",
                    entity_key=slug[:64],
                    observed_at_ms=now,
                    content_sha256=sha256_canonical(payload),
                    payload=payload,
                    uri=f"{PM_INTL_GAMMA}/events?slug={slug}",
                )
            )
        return out

    # ----------------------------------------------------------------------- #
    # Full Unified 100%-Universe Snapshot (Layers 1, 2, and 3)
    # ----------------------------------------------------------------------- #

    def capture_snapshot(
        self,
        *,
        pmus_max_events: int | None = None,
        kalshi_max_events: int | None = None,
        fetch_pmus_pdfs: bool = True,
        max_pmus_pdfs: int = 100,
        enrich_pmus_l2_max: int = 30,
        rfq_limit: int | None = None,
        rfq_enrich_max: int = 1000,
        hot_pmus_slugs: Sequence[str] = (),
        hot_kalshi_tickers: Sequence[str] = (),
        use_ws_l2: bool = True,
        enrich_kalshi_l2: bool = True,
        promote_rfq_constituents: bool = True,
        force_full_catalog_sync: bool = False,
        include_sec_edgar: bool = True,
        sec_tickers: Sequence[str] = ("TSLA", "NVDA", "MSFT", "GOOGL", "META", "JPM", "COIN"),
        include_fred: bool = True,
        include_noaa: bool = True,
        include_opra: bool = True,
        opra_underlyings: Sequence[str] = DEFAULT_OPRA_UNDERLYINGS,
        include_pm_intl_signals: bool = True,
    ) -> UniversalSnapshot:
        """Capture one complete 100%-coverage cross-venue snapshot with fail-closed `CatalogCoverageCertificate`."""
        now = _now_ms()
        rulebooks: dict[str, RulebookDocument] = {}
        events: list[UniversalEvent] = []

        # Step 1: Paginate ALL open RFQs FIRST so every RFQ constituent enters the PMUS WS L2 hot-set & promotion pass!
        raw_rfqs, rfqs_complete, rfq_pages = self._fetch_pmus_raw_rfqs_paginated(
            limit=rfq_limit,
            paginate_all=True,
        )
        rfq_trades = self.attach_trade_terms(self.fetch_pmus_rfq_trades(limit=max(50, rfq_limit or 100), window_end_ms=now), raw_rfqs)

        rfq_leg_slugs: list[str] = []
        seen_rfq_slug: set[str] = set()
        for r in raw_rfqs:
            for leg in r.get("comboLegs") or []:
                s = str(leg.get("symbol") or "")
                if s and s not in seen_rfq_slug:
                    seen_rfq_slug.add(s)
                    rfq_leg_slugs.append(s)

        combined_hot_pmus = list(dict.fromkeys(list(hot_pmus_slugs) + rfq_leg_slugs))

        # Steps 2 + 3 + 5: Run PMUS, Kalshi, and External/OPRA concurrently on live clients (independent venues!)
        ext_flags = (
            include_sec_edgar,
            tuple(sec_tickers),
            include_fred,
            include_noaa,
            include_opra,
            tuple(opra_underlyings),
            include_pm_intl_signals,
        )
        now_mono_ext = time.monotonic()
        ext_cache_fresh = (
            not force_full_catalog_sync
            and self.external_refresh_ttl_sec > 0.0
            and self._ext_cache_flags == ext_flags
            and self._ext_synced_mono > 0.0
            and (now_mono_ext - self._ext_synced_mono) < self.external_refresh_ttl_sec
        )

        def _run_pmus() -> tuple[list[UniversalEvent], dict[str, RulebookDocument]]:
            return self.fetch_pmus_events(
                max_events=pmus_max_events,
                fetch_rulebook_pdfs=fetch_pmus_pdfs,
                max_pdfs_per_pass=max_pmus_pdfs,
                enrich_l2_books_max=enrich_pmus_l2_max,
                hot_slugs=combined_hot_pmus,
                promote_missing_hot_slugs=promote_rfq_constituents,
                use_ws_l2=use_ws_l2,
                force_full_sync=force_full_catalog_sync,
            )

        def _run_kalshi() -> tuple[list[UniversalEvent], dict[str, RulebookDocument]]:
            return self.fetch_kalshi_events(
                max_events=kalshi_max_events,
                hot_tickers=hot_kalshi_tickers,
                enrich_batch_l2=enrich_kalshi_l2,
                force_full_sync=force_full_catalog_sync,
            )

        def _run_external_and_opra() -> tuple[list[ExternalSignalRecord], dict[str, OPRACrossAssetSnapshot]]:
            if ext_cache_fresh:
                return list(self._ext_signals_cache), dict(self._opra_surfaces_cache)
            sig_out: list[ExternalSignalRecord] = []
            opra_out: dict[str, OPRACrossAssetSnapshot] = {}

            def _fetch_sec() -> list[ExternalSignalRecord]:
                if not include_sec_edgar:
                    return []
                res: list[ExternalSignalRecord] = []
                for tkr in sec_tickers:
                    cik = DEFAULT_SEC_CIKS.get(tkr.upper())
                    if cik:
                        res.extend(self.sec_edgar.fetch_company_recent_filings(tkr, cik, limit=3))
                res.extend(self.sec_edgar.fetch_recent_market_wide_filings(limit=15))
                return res

            def _fetch_fred() -> list[ExternalSignalRecord]:
                return list(self.fred.fetch_series(DEFAULT_FRED_SERIES)) if include_fred else []

            def _fetch_noaa() -> list[ExternalSignalRecord]:
                return list(self.noaa.fetch_stations(DEFAULT_NOAA_STATIONS)) if include_noaa else []

            def _fetch_pm_intl() -> list[ExternalSignalRecord]:
                return list(self.fetch_pm_intl_clarifications(limit=15)) if include_pm_intl_signals else []

            def _fetch_opra() -> dict[str, OPRACrossAssetSnapshot]:
                return dict(self.opra.fetch_many(opra_underlyings)) if include_opra else {}

            if not self._owns_client:
                sig_out.extend(_fetch_sec())
                sig_out.extend(_fetch_fred())
                sig_out.extend(_fetch_noaa())
                sig_out.extend(_fetch_pm_intl())
                opra_out = _fetch_opra()
            else:
                with ThreadPoolExecutor(max_workers=5) as ext_pool:
                    f_sec = ext_pool.submit(_fetch_sec)
                    f_fred = ext_pool.submit(_fetch_fred)
                    f_noaa = ext_pool.submit(_fetch_noaa)
                    f_pmi = ext_pool.submit(_fetch_pm_intl)
                    f_opra = ext_pool.submit(_fetch_opra)
                    sig_out.extend(f_sec.result())
                    sig_out.extend(f_fred.result())
                    sig_out.extend(f_noaa.result())
                    sig_out.extend(f_pmi.result())
                    opra_out = f_opra.result()

            self._ext_signals_cache = list(sig_out)
            self._opra_surfaces_cache = dict(opra_out)
            self._ext_synced_mono = time.monotonic()
            self._ext_cache_flags = ext_flags
            return sig_out, opra_out

        if not self._owns_client:
            pm_evs, pm_docs = _run_pmus()
            k_evs, k_docs = _run_kalshi()
            ext_signals, opra_surfaces = _run_external_and_opra()
        else:
            with ThreadPoolExecutor(max_workers=3) as stage_pool:
                f_pm = stage_pool.submit(_run_pmus)
                f_ka = stage_pool.submit(_run_kalshi)
                f_ex = stage_pool.submit(_run_external_and_opra)
                pm_evs, pm_docs = f_pm.result()
                k_evs, k_docs = f_ka.result()
                ext_signals, opra_surfaces = f_ex.result()

        events.extend(pm_evs)
        rulebooks.update(pm_docs)
        events.extend(k_evs)
        rulebooks.update(k_docs)

        # Step 4: Attach already-hydrated WS L2 books straight onto LiveRFQObservations (ZERO duplicate HTTP!)
        known_pmus_books: dict[str, OrderBookLadder] = {
            m.market_id: m.orderbook
            for ev in pm_evs
            for m in ev.markets
            if m.orderbook is not None and m.metadata.get("has_l2") is True
        }
        pm_ws_cnt = int(self._pmus_last_sync_meta.get("ws_l2_hydrated", 0))
        rfqs = self._build_rfq_observations(
            raw_rfqs,
            known_books=known_pmus_books,
            max_rfqs_enriched=max(rfq_enrich_max, len(raw_rfqs)),
            max_unique_leg_books=(0 if (use_ws_l2 and pm_ws_cnt > 0) else 25),
        )

        event_keys = [f"{ev.venue.value}:{ev.event_id}" for ev in events]
        market_keys = [f"{m.venue.value}:{m.market_id}" for ev in events for m in ev.markets]
        novel_evs, novel_mkts, inv_rules, inv_obs = self.tracker.register_snapshot_deltas(
            event_ids=event_keys,
            market_ids=market_keys,
            rulebooks=rulebooks,
            external_signals=ext_signals,
            opra_surfaces=opra_surfaces,
            now_ms=now,
        )

        pm_meta = self._pmus_last_sync_meta
        k_meta = self._kalshi_last_sync_meta
        coverage = CatalogCoverageCertificate(
            pmus_catalog_complete=bool(pm_meta.get("complete", False)),
            kalshi_catalog_complete=bool(k_meta.get("complete", False)),
            pmus_pages_fetched=int(pm_meta.get("pages_fetched", 0)),
            kalshi_pages_fetched=int(k_meta.get("pages_fetched", 0)),
            pmus_total_active_events=len(pm_evs),
            pmus_total_active_markets=sum(len(e.markets) for e in pm_evs),
            kalshi_total_active_events=len(k_evs),
            kalshi_total_active_markets=sum(len(e.markets) for e in k_evs),
            rfqs_paginated_complete=rfqs_complete,
            rfq_pages_fetched=rfq_pages,
            capture_completed_at_ms=_now_ms(),
            public_trades_with_terms=sum(bool(t.signed_legs) for t in rfq_trades),
            **self._trade_coverage,
            rfq_promoted_markets_count=int(pm_meta.get("promoted_markets", 0)),
            pmus_ws_l2_hydrated_count=int(pm_meta.get("ws_l2_hydrated", 0)),
            kalshi_batch_l2_hydrated_count=int(k_meta.get("batch_l2_hydrated", 0)),
            sound_screened_me_events_count=int(pm_meta.get("sound_screened_me", 0)) + int(k_meta.get("sound_screened_me", 0)),
            sound_screened_dir_events_count=int(pm_meta.get("sound_screened_dir", 0)) + int(k_meta.get("sound_screened_dir", 0)),
            catalog_served_from_cache=bool(pm_meta.get("from_cache", False) and k_meta.get("from_cache", False)),
            pmus_truncated_reason=str(pm_meta.get("truncated_reason", "")),
            kalshi_truncated_reason=str(k_meta.get("truncated_reason", "")),
        )

        return UniversalSnapshot(
            snapshot_id=f"usnap_{now}_{uuid.uuid4().hex[:8]}",
            captured_at_ms=now,
            events=tuple(events),
            rfqs=tuple(rfqs),
            rfq_trades=tuple(rfq_trades),
            rulebooks=rulebooks,
            external_signals=tuple(ext_signals),
            opra_surfaces=opra_surfaces,
            novel_event_ids=novel_evs,
            novel_market_ids=novel_mkts,
            invalidated_rule_deps=inv_rules,
            invalidated_obs_deps=inv_obs,
            coverage=coverage,
        )
