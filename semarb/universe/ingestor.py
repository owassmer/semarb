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

from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Mapping, Sequence
import uuid

import httpx

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.live.auth import CredentialBundle, load_credentials
from semarb.live.feeds import (
    KALSHI_BASE,
    PM_INTL_GAMMA,
    PMUS_API,
    PMUS_GATEWAY,
    USER_AGENT,
    _frac,
    _now_ms,
    _parse_iso_ms,
)
from semarb.universe.models import (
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


# Official Polymarket US CFTC Product-Terms PDF codes that legally define k=1 mutually exclusive
# single-winner partitions (verified directly against official CFTC product-terms PDFs; strictly
# excluding k>=2 multi-winner qualification classes like `AQC.pdf` and cumulative stats `ASTATC.pdf`!).
_PMUS_MUTUALLY_EXCLUSIVE_TERMS_CODES: frozenset[str] = frozenset(
    {
        "EWC.pdf",     # Election Winner Contracts (k=1)
        "USSEWC.pdf",  # US Senate Election Winner Contracts (k=1)
        "USHREWC.pdf", # US House Election Winner Contracts (k=1)
        "ENWC.pdf",    # Election Nominee Winner Contracts (k=1)
        "MLAEC.pdf",   # Major League Award / Election Contracts (k=1)
        "TPOYC.pdf",   # TIME Person of the Year Contracts (k=1)
        "TAC.pdf",     # Tournament / Award Contracts (k=1)
        "TEC.pdf",     # Tournament Event Champion Contracts (k=1)
        "TRC.pdf",     # Temperature Rank Contracts (k=1 exact annual rank)
        "AIMRC.pdf",   # AI Model Rank Contracts (k=1 #1 model)
    }
)


def _infer_pmus_event_structure(raw_ev: Mapping[str, Any], active_mkts: Sequence[Mapping[str, Any]]) -> tuple[bool, str]:
    """Classify PMUS event structure strictly from exchange metadata & legal contractTermsUrl class.

    Zero price-sum guessing (a price-sum heuristic misclassifies cumulative achievement markets like
    `ASTATC.pdf` 16.5+ / 20.5+ TDs as mutually exclusive!).
    """
    if len(active_mkts) < 2:
        return False, ""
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
        has_range = sum(
            1
            for a in apts
            if (a.get("rangeLower") is not None or a.get("lower") is not None)
            and (a.get("rangeUpper") is not None or a.get("upper") is not None)
        )
        if has_range >= 2:
            return True, "PMUS_ME"
        return False, "PMUS_DIR"
    # 3. Monotone time-to-event deadline ladder (distinct endDate per child contract)
    end_dates = {str(m.get("endDate") or "") for m in active_mkts if m.get("endDate")}
    if len(end_dates) >= 2 and len(end_dates) == len(active_mkts):
        return False, "PMUS_TIME_LADDER"
    # 4. Authoritative legal CFTC single-winner product class (`contractTermsUrl`)
    terms_files = {
        str(m.get("contractTermsUrl") or "").rstrip("/").rsplit("/", 1)[-1]
        for m in active_mkts
        if m.get("contractTermsUrl")
    }
    if terms_files and terms_files.issubset(_PMUS_MUTUALLY_EXCLUSIVE_TERMS_CODES):
        return True, "PMUS_ME"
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
    ) -> None:
        self.creds = load_credentials() if creds is None else creds
        self.pmus_fees = pmus_fee_schedule
        self.kalshi_fees = kalshi_fee_schedule
        self._owns_client = client is None
        self.http = client or httpx.Client(
            timeout=timeout,
            headers={"User-Agent": USER_AGENT, "Accept": "application/json"},
        )
        self.pmus_terms = PMUSProductTermsRegistry(cache_dir=rulebook_cache_dir, client=self.http)
        self.sec_edgar = SECEdgarIngestor()
        self.fred = FREDMacroIngestor(client=self.http)
        self.noaa = NOAANWSIngestor()
        self.opra = OPRACrossAssetSurfaceIngestor(client=self.http)
        self.tracker = UniverseStateTracker()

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

    def fetch_pmus_events(
        self,
        *,
        max_events: int = 800,
        fetch_rulebook_pdfs: bool = True,
        max_pdfs_per_pass: int = 20,
        enrich_l2_books_max: int = 40,
    ) -> tuple[list[UniversalEvent], dict[str, RulebookDocument]]:
        """Paginate ALL open PMUS events with ZERO category filtering."""
        raw_events: list[dict[str, Any]] = []
        page_sz = 100
        for offset in range(0, max_events, page_sz):
            try:
                r = self.http.get(
                    f"{PMUS_GATEWAY}/events",
                    params={"limit": min(page_sz, max_events - offset), "offset": offset, "closed": "false"},
                )
                if r.status_code != 200:
                    break
                batch = r.json().get("events") or []
                if not batch:
                    break
                raw_events.extend(batch)
                if len(batch) < page_sz:
                    break
            except Exception:
                break

        now = _now_ms()
        rulebooks: dict[str, RulebookDocument] = {}
        fetched_urls: set[str] = set()
        events_out: list[UniversalEvent] = []
        l2_candidates: list[str] = []

        # Pass 1: discover distinct contractTermsUrl PDFs (breadth-first across ALL categories!)
        if fetch_rulebook_pdfs:
            seen_urls_ordered: list[str] = []
            for ev in raw_events:
                for m in ev.get("markets") or []:
                    u = str(m.get("contractTermsUrl") or "").strip()
                    if u and u not in fetched_urls:
                        fetched_urls.add(u)
                        seen_urls_ordered.append(u)
            for u in seen_urls_ordered[:max_pdfs_per_pass]:
                doc = self.pmus_terms.get_or_fetch(u)
                if doc is not None:
                    rulebooks[doc.uri] = doc

        # Demand-driven + balanced multi-category L2 book enrichment (`CorpusClosure.lean`):
        # 1) Priority 1: Multi-outcome events whose top-of-book signals potential sub-basket surplus
        #    (sum of best bids > 1.0 on ME events) so real structural arb candidates get verified L2 depth!
        # 2) Priority 2: Balanced round-robin across ALL categories for tight-spread multi-outcome markets.
        if enrich_l2_books_max > 0:
            seen_l2: set[str] = set()
            priority_slugs: list[str] = []
            by_cat: dict[str, list[str]] = {}
            for ev in raw_events:
                cat = str(ev.get("category") or "unknown")
                active_mkts = [m for m in (ev.get("markets") or []) if m.get("active") and not m.get("closed")]
                if len(active_mkts) < 2:
                    continue
                is_me_cand, _ = _infer_pmus_event_structure(ev, active_mkts)
                bid_sum = sum(
                    float(bb)
                    for m in active_mkts
                    for bb in (_clamp_prob_frac(_frac(m.get("bestBidQuote"))),)
                    if bb is not None
                )
                if is_me_cand and bid_sum > 1.02:
                    # Demand-driven closure: fetch full L2 for the top bid legs of actionable events first!
                    scored_mkts = sorted(
                        (
                            (float(bb), str(m.get("slug") or ""))
                            for m in active_mkts
                            for bb in (_clamp_prob_frac(_frac(m.get("bestBidQuote"))),)
                            if bb is not None and m.get("slug")
                        ),
                        reverse=True,
                    )
                    for _, slug in scored_mkts[: min(12, len(scored_mkts))]:
                        if slug not in seen_l2:
                            seen_l2.add(slug)
                            priority_slugs.append(slug)
                for m in active_mkts[:4]:
                    bb = _clamp_prob_frac(_frac(m.get("bestBidQuote")))
                    ba = _clamp_prob_frac(_frac(m.get("bestAskQuote")))
                    if bb is not None and ba is not None and (ba - bb) <= Fraction(5, 100):
                        slug = str(m.get("slug") or "")
                        if slug and slug not in seen_l2:
                            by_cat.setdefault(cat, []).append(slug)

            for slug in priority_slugs:
                if len(l2_candidates) < enrich_l2_books_max:
                    l2_candidates.append(slug)
            cats = sorted(by_cat.keys())
            while len(l2_candidates) < enrich_l2_books_max and any(by_cat.values()):
                progressed = False
                for c in cats:
                    if by_cat[c] and len(l2_candidates) < enrich_l2_books_max:
                        cand_slug = by_cat[c].pop(0)
                        if cand_slug not in seen_l2:
                            seen_l2.add(cand_slug)
                            l2_candidates.append(cand_slug)
                        progressed = True
                if not progressed:
                    break

        l2_map: dict[str, OrderBookLadder] = {}
        for slug in l2_candidates:
            bk = self.fetch_pmus_book(slug)
            if bk is not None:
                l2_map[slug] = bk

        # Build canonical UniversalEvents & UniversalMarkets
        for ev in raw_events:
            ev_slug = str(ev.get("slug") or ev.get("id") or "")
            if not ev_slug:
                continue
            cat = str(ev.get("category") or "unknown")
            active_raw = [m for m in (ev.get("markets") or []) if m.get("active") and not m.get("closed")]
            if not active_raw:
                continue
            is_me, crt = _infer_pmus_event_structure(ev, active_raw)
            ev_meta: dict[str, Any] = {"combos_meta": ev.get("combos") or {}}
            # Resolve PDF-derived structural metadata BEFORE building child markets so
            # `UniversalMarket.clearing_structure` stays 100% synchronized with `UniversalEvent`!
            for m_raw in active_raw:
                t_url = str(m_raw.get("contractTermsUrl") or "").strip()
                d_pdf = rulebooks.get(t_url) or (self.pmus_terms._mem.get(t_url) if t_url else None)
                if d_pdf is not None:
                    if d_pdf.structured_sections.get("is_mutually_exclusive_single_winner") == "true" and not is_me and not crt:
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
                    bb = _clamp_prob_frac(_frac(m.get("bestBidQuote")))
                    ba = _clamp_prob_frac(_frac(m.get("bestAskQuote")))
                    # Top-of-book fallback ladder uses conservative unit depth indicator when L2 not fetched
                    bq = Fraction(1) if bb is not None else Fraction(0)
                    aq = Fraction(1) if ba is not None else Fraction(0)
                    ladder = _build_top_ladder(bb, bq, ba, aq)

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
                            "raw_fee_coeff": m.get("feeCoefficient"),
                            "min_trade_qty": m.get("minimumTradeQty"),
                            "end_date": m.get("endDate"),
                            "has_l2": m_slug in l2_map,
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
        return events_out, rulebooks

    def fetch_pmus_live_rfqs(
        self,
        *,
        limit: int = 50,
        max_leg_count_for_book_fetch: int = 50,
        max_rfqs_enriched: int = 40,
        max_unique_leg_books: int = 250,
        known_books: Mapping[str, OrderBookLadder] | None = None,
    ) -> list[LiveRFQObservation]:
        """Stream live open PMUS customer RFQs across ALL leg counts (`2..50`) and attach straight-leg books.

        Reuses already-fetched `known_books` (zero duplicate HTTP calls!) and raises unique leg-book
        capacity so 5..50 leg RFQs don't starve enrichment of subsequent RFQs.
        """
        st, data = self._pmus_api_get("/v1/rfqs", {"limit": limit})
        if st != 200 or not isinstance(data, Mapping):
            return []
        raw_rfqs = data.get("rfqs") or []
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

    def fetch_pmus_rfq_trades(self, *, limit: int = 50) -> list[PublicRFQTradePrint]:
        """Fetch anonymous public RFQ-originated trade prints (`GET /v1/rfqs/trades`) as demand evidence."""
        st, data = self._pmus_api_get("/v1/rfqs/trades", {"limit": limit})
        if st != 200 or not isinstance(data, Mapping):
            return []
        now = _now_ms()
        out: list[PublicRFQTradePrint] = []
        for tr in data.get("trades") or []:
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

    # ----------------------------------------------------------------------- #
    # Kalshi (ALL 12 categories + CFTC rules + MECNET / DIRECNET metadata)
    # ----------------------------------------------------------------------- #

    def fetch_kalshi_events(
        self,
        *,
        max_events: int = 400,
    ) -> tuple[list[UniversalEvent], dict[str, RulebookDocument]]:
        """Paginate ALL open Kalshi events across ALL 12 categories with zero filtering."""
        raw_events: list[dict[str, Any]] = []
        cursor: str | None = None
        while len(raw_events) < max_events:
            params: dict[str, Any] = {
                "limit": min(100, max_events - len(raw_events)),
                "status": "open",
                "with_nested_markets": "true",
            }
            if cursor:
                params["cursor"] = cursor
            try:
                r = self.http.get(f"{KALSHI_BASE}/trade-api/v2/events", params=params)
                if r.status_code != 200:
                    break
                payload = r.json()
                batch = payload.get("events") or []
                if not batch:
                    break
                raw_events.extend(batch)
                cursor = payload.get("cursor") or None
                if not cursor or len(batch) < 100:
                    break
            except Exception:
                break

        now = _now_ms()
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

            # Build event-level canonical Kalshi CFTC rulebook doc from market rules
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
                bb = _clamp_prob_frac(_frac(m.get("yes_bid_dollars")))
                ba = _clamp_prob_frac(_frac(m.get("yes_ask_dollars")))
                bq = _frac(m.get("yes_bid_size_fp")) or (Fraction(1) if bb is not None else Fraction(0))
                aq = _frac(m.get("yes_ask_size_fp")) or (Fraction(1) if ba is not None else Fraction(0))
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
    # Full Unified Multi-Category, Multi-Asset & External-Rulebook Snapshot
    # ----------------------------------------------------------------------- #

    def capture_snapshot(
        self,
        *,
        pmus_max_events: int = 600,
        kalshi_max_events: int = 400,
        fetch_pmus_pdfs: bool = True,
        max_pmus_pdfs: int = 20,
        enrich_pmus_l2_max: int = 30,
        rfq_limit: int = 50,
        rfq_enrich_max: int = 12,
        include_sec_edgar: bool = True,
        sec_tickers: Sequence[str] = ("TSLA", "NVDA", "MSFT", "GOOGL", "META", "JPM", "COIN"),
        include_fred: bool = True,
        include_noaa: bool = True,
        include_opra: bool = True,
        opra_underlyings: Sequence[str] = DEFAULT_OPRA_UNDERLYINGS,
        include_pm_intl_signals: bool = True,
    ) -> UniversalSnapshot:
        """Capture one complete cross-venue, cross-category, cross-asset & external-rulebook snapshot."""
        now = _now_ms()
        rulebooks: dict[str, RulebookDocument] = {}
        events: list[UniversalEvent] = []

        pm_evs, pm_docs = self.fetch_pmus_events(
            max_events=pmus_max_events,
            fetch_rulebook_pdfs=fetch_pmus_pdfs,
            max_pdfs_per_pass=max_pmus_pdfs,
            enrich_l2_books_max=enrich_pmus_l2_max,
        )
        events.extend(pm_evs)
        rulebooks.update(pm_docs)

        k_evs, k_docs = self.fetch_kalshi_events(max_events=kalshi_max_events)
        events.extend(k_evs)
        rulebooks.update(k_docs)

        known_pmus_books: dict[str, OrderBookLadder] = {
            m.market_id: m.orderbook
            for ev in pm_evs
            for m in ev.markets
            if m.orderbook is not None and m.metadata.get("has_l2") is True
        }
        rfqs = self.fetch_pmus_live_rfqs(
            limit=rfq_limit,
            max_rfqs_enriched=max(rfq_enrich_max, 25),
            known_books=known_pmus_books,
        )
        rfq_trades = self.fetch_pmus_rfq_trades(limit=rfq_limit)

        ext_signals: list[ExternalSignalRecord] = []
        if include_sec_edgar:
            for tkr in sec_tickers:
                cik = DEFAULT_SEC_CIKS.get(tkr.upper())
                if cik:
                    ext_signals.extend(self.sec_edgar.fetch_company_recent_filings(tkr, cik, limit=3))
            ext_signals.extend(self.sec_edgar.fetch_recent_market_wide_filings(limit=15))

        if include_fred:
            ext_signals.extend(self.fred.fetch_series(DEFAULT_FRED_SERIES))

        if include_noaa:
            ext_signals.extend(self.noaa.fetch_stations(DEFAULT_NOAA_STATIONS))

        if include_pm_intl_signals:
            ext_signals.extend(self.fetch_pm_intl_clarifications(limit=15))

        opra_surfaces: dict[str, OPRACrossAssetSnapshot] = {}
        if include_opra:
            opra_surfaces = self.opra.fetch_many(opra_underlyings)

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
        )
