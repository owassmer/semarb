"""Tests for 3-Layer 100% Exhaustive Universe Coverage, Fail-Closed Completeness, Sound Screening & Incremental ATMS."""

from __future__ import annotations

from fractions import Fraction
import random
from types import SimpleNamespace
from typing import Any

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.s1_seam import find_market_consistent_prior
from semarb.latent.controller import DecisionActionKind, UniversalBothSidesController
from semarb.latent.world_model import UniversalLatentWorldModel
from semarb.live.auth import CredentialBundle
from semarb.universe.ingestor import UniversalMarketIngestor
from semarb.universe.models import (
    ExternalSignalRecord,
    KALSHI_EMPIRICAL_FEES,
    PMUS_EMPIRICAL_FEES,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    sound_ladder_has_monotone_violation,
    sound_me_event_has_potential_surplus,
)
from semarb.universe.seam_compiler import UniversalSeamCompiler


def _ladder(bid: str | None, ask: str | None, qty: str = "50") -> OrderBookLadder:
    bids = (PriceLevel(price=Fraction(bid), quantity=Fraction(qty)),) if bid is not None else ()
    asks = (PriceLevel(price=Fraction(ask), quantity=Fraction(qty)),) if ask is not None else ()
    return OrderBookLadder(bids=bids, asks=asks)


class _FakeHTTPResp:
    def __init__(self, status_code: int, payload: Any) -> None:
        self.status_code = status_code
        self._payload = payload
        self.headers = {"content-type": "application/json"}
        self.text = str(payload)

    def json(self) -> Any:
        return self._payload

    def raise_for_status(self) -> None:
        if self.status_code >= 400:
            raise RuntimeError(f"HTTP {self.status_code}")


def _make_raw_pmus_event(idx: int, bid: str = "0.40", ask: str = "0.44", *, me: bool = False) -> dict[str, Any]:
    terms = "https://www.polymarketexchange.com/files/product-terms/EWC.pdf" if me else ""
    return {
        "slug": f"pm-ev-{idx}",
        "title": f"PMUS Event {idx}",
        "category": "politics" if idx % 2 == 0 else "finance",
        "markets": [
            {
                "slug": f"pm-mkt-{idx}-a",
                "question": f"PMUS Event {idx} Outcome A",
                "active": True,
                "closed": False,
                "bestBidQuote": bid,
                "bestAskQuote": ask,
                "contractTermsUrl": terms,
                "minimumTradeQty": "0.01",
            },
            {
                "slug": f"pm-mkt-{idx}-b",
                "question": f"PMUS Event {idx} Outcome B",
                "active": True,
                "closed": False,
                "bestBidQuote": bid,
                "bestAskQuote": ask,
                "contractTermsUrl": terms,
                "minimumTradeQty": "0.01",
            },
        ],
    }


def _make_raw_kalshi_event(idx: int, bid: str = "0.40", ask: str = "0.44") -> dict[str, Any]:
    return {
        "event_ticker": f"KXEV-{idx}",
        "title": f"Kalshi Event {idx}",
        "category": "Economics",
        "mutually_exclusive": True,
        "collateral_return_type": "MECNET",
        "markets": [
            {
                "ticker": f"KXEV-{idx}-A",
                "title": f"Kalshi Event {idx} A",
                "status": "active",
                "yes_bid_dollars": bid,
                "yes_ask_dollars": ask,
                "yes_bid_size_fp": "25",
                "yes_ask_size_fp": "30",
            },
            {
                "ticker": f"KXEV-{idx}-B",
                "title": f"Kalshi Event {idx} B",
                "status": "active",
                "yes_bid_dollars": bid,
                "yes_ask_dollars": ask,
                "yes_bid_size_fp": "25",
                "yes_ask_size_fp": "30",
            },
        ],
    }


def test_fail_closed_catalog_coverage_certificate_and_persistent_ttl_cache() -> None:
    """Layer 1: Exhaustive sync certifies complete=True; cap or mid-sync error fails closed to complete=False."""
    pmus_pages = {
        0: [_make_raw_pmus_event(i) for i in range(0, 100)],
        100: [_make_raw_pmus_event(i) for i in range(100, 200)],
        200: [_make_raw_pmus_event(i) for i in range(200, 235)],
    }
    kalshi_pages = {
        None: ([_make_raw_kalshi_event(i) for i in range(0, 200)], "cur-page-2"),
        "cur-page-2": ([_make_raw_kalshi_event(i) for i in range(200, 240)], ""),
    }
    fail_kalshi_page2 = False
    call_log: list[tuple[str, dict[str, Any]]] = []

    class _StubHTTP:
        def get(self, url: str, params: dict[str, Any] | None = None, headers: Any = None) -> _FakeHTTPResp:
            p = dict(params or {})
            call_log.append((url, p))
            if "gateway.polymarket.us/v1/events" in url:
                if p.get("orderBy") == "volume":
                    return _FakeHTTPResp(200, {"events": pmus_pages[0][:5]})
                off = int(p.get("offset", 0))
                lim = int(p.get("limit", 100))
                return _FakeHTTPResp(200, {"events": pmus_pages.get(off, [])[:lim]})
            if "/trade-api/v2/events" in url:
                cur = p.get("cursor")
                if cur == "cur-page-2" and fail_kalshi_page2:
                    return _FakeHTTPResp(500, {"error": "server_error"})
                evs, next_c = kalshi_pages.get(cur, ([], ""))
                lim = int(p.get("limit", 200))
                return _FakeHTTPResp(200, {"events": evs[:lim], "cursor": next_c})
            return _FakeHTTPResp(404, {})

    creds_none = CredentialBundle(pmus=None, kalshi=None)
    ing = UniversalMarketIngestor(
        creds=creds_none,
        client=_StubHTTP(),  # type: ignore[arg-type]
        catalog_refresh_ttl_sec=300.0,
    )

    # 1) Unbounded exhaustive sync -> complete=True on BOTH exchanges & ZERO fabricated qty=1 on unhydrated PMUS!
    snap1 = ing.capture_snapshot(
        pmus_max_events=None,
        kalshi_max_events=None,
        fetch_pmus_pdfs=False,
        enrich_pmus_l2_max=0,
        use_ws_l2=False,
        enrich_kalshi_l2=False,
        include_sec_edgar=False,
        include_fred=False,
        include_noaa=False,
        include_opra=False,
        include_pm_intl_signals=False,
    )
    assert snap1.coverage is not None
    assert snap1.coverage.is_complete is True
    assert snap1.coverage.pmus_catalog_complete is True
    assert snap1.coverage.kalshi_catalog_complete is True
    assert snap1.coverage.pmus_pages_fetched == 3
    assert snap1.coverage.kalshi_pages_fetched == 2
    assert snap1.coverage.pmus_total_active_events == 235
    assert snap1.coverage.kalshi_total_active_events == 240
    assert snap1.coverage.catalog_served_from_cache is False
    # Verify zero fabricated qty=1 placeholders on non-L2 PMUS markets!
    pm_mkts = [m for m in snap1.all_markets if m.venue is VenueKind.PMUS]
    assert len(pm_mkts) == 470
    assert all(m.bid_qty == Fraction(0) and m.ask_qty == Fraction(0) and m.orderbook is None and m.metadata["has_l2"] is False for m in pm_mkts)

    # 2) Second tick inside TTL reuses persistent 100%-coverage cache (plus fast volume delta sweep only)!
    calls_before = len(call_log)
    snap2 = ing.capture_snapshot(
        pmus_max_events=None,
        kalshi_max_events=None,
        fetch_pmus_pdfs=False,
        enrich_pmus_l2_max=0,
        use_ws_l2=False,
        enrich_kalshi_l2=False,
        include_sec_edgar=False,
        include_fred=False,
        include_noaa=False,
        include_opra=False,
        include_pm_intl_signals=False,
    )
    assert snap2.coverage is not None
    assert snap2.coverage.is_complete is True
    assert snap2.coverage.catalog_served_from_cache is True
    assert snap2.coverage.pmus_total_active_events == 235
    assert snap2.coverage.kalshi_total_active_events == 240
    # Zero Kalshi full-catalog re-fetches occurred on the warm tick!
    new_kalshi_calls = [u for u, _ in call_log[calls_before:] if "/trade-api/v2/events" in u]
    assert new_kalshi_calls == []

    # 3) Explicit cap fails closed (`pmus_catalog_complete=False` with explicit reason!)
    snap_cap = ing.capture_snapshot(
        pmus_max_events=100,
        kalshi_max_events=None,
        fetch_pmus_pdfs=False,
        enrich_pmus_l2_max=0,
        use_ws_l2=False,
        enrich_kalshi_l2=False,
        include_sec_edgar=False,
        include_fred=False,
        include_noaa=False,
        include_opra=False,
        include_pm_intl_signals=False,
    )
    assert snap_cap.coverage is not None
    assert snap_cap.coverage.pmus_catalog_complete is False
    assert snap_cap.coverage.is_complete is False
    assert snap_cap.coverage.pmus_truncated_reason == "explicit_max_events_cap:100"

    # 4) Mid-pagination HTTP 500 on Kalshi page 2 fails closed (`kalshi_catalog_complete=False`)!
    fail_kalshi_page2 = True
    snap_err = ing.capture_snapshot(
        pmus_max_events=None,
        kalshi_max_events=None,
        force_full_catalog_sync=True,
        fetch_pmus_pdfs=False,
        enrich_pmus_l2_max=0,
        use_ws_l2=False,
        enrich_kalshi_l2=False,
        include_sec_edgar=False,
        include_fred=False,
        include_noaa=False,
        include_opra=False,
        include_pm_intl_signals=False,
    )
    assert snap_err.coverage is not None
    assert snap_err.coverage.kalshi_catalog_complete is False
    assert snap_err.coverage.is_complete is False
    assert snap_err.coverage.kalshi_truncated_reason == "http_page_error"


def test_rfq_cursor_pagination_first_class_promotion_and_ws_l2_hydration() -> None:
    """Layer 2: Cursor-paginates ALL RFQs, promotes missing constituent slug, and hydrates via WS batch."""
    rfq_page_1 = {
        "cursor": "rfq-p2",
        "rfqs": [
            {
                "id": "rfq-1",
                "symbol": "crossd-combo-1",
                "cashOrderQty": "50.0",
                "comboLegs": [
                    {"symbol": "pm-mkt-0-a", "side": "SIDE_BUY"},
                    {"symbol": "outside-catalog-hot-slug", "side": "SIDE_SELL"},
                ],
                "status": "RFQ_STATUS_OPEN",
            }
        ],
    }
    rfq_page_2 = {
        "cursor": "",
        "rfqs": [
            {
                "id": "rfq-2",
                "symbol": "crossd-combo-2",
                "cashOrderQty": "25.0",
                "comboLegs": [
                    {"symbol": "outside-catalog-hot-slug", "side": "SIDE_BUY"},
                    {"symbol": "pm-mkt-0-b", "side": "SIDE_BUY"},
                ],
                "status": "RFQ_STATUS_OPEN",
            }
        ],
    }

    class _PromoHTTP:
        def get(self, url: str, params: dict[str, Any] | None = None, headers: Any = None) -> _FakeHTTPResp:
            p = dict(params or {})
            if "gateway.polymarket.us/v1/events" in url:
                return _FakeHTTPResp(200, {"events": [_make_raw_pmus_event(0)]})
            if "/trade-api/v2/events" in url:
                return _FakeHTTPResp(200, {"events": [], "cursor": ""})
            if url.endswith("/v1/rfqs"):
                return _FakeHTTPResp(200, rfq_page_2 if p.get("cursor") == "rfq-p2" else rfq_page_1)
            if url.endswith("/v1/rfqs/trades"):
                return _FakeHTTPResp(200, {"trades": []})
            if "/v1/market/slug/outside-catalog-hot-slug" in url:
                return _FakeHTTPResp(
                    200,
                    {
                        "market": {
                            "slug": "outside-catalog-hot-slug",
                            "question": "Promoted Near-Term Contract",
                            "category": "sports",
                            "active": True,
                            "closed": False,
                            "bestBidQuote": "0.52",
                            "bestAskQuote": "0.55",
                            "minimumTradeQty": "0.01",
                        }
                    },
                )
            return _FakeHTTPResp(404, {})

    creds_stub = CredentialBundle(
        pmus=SimpleNamespace(sign_headers=lambda m, p: {"X-Auth": "ok"}),  # type: ignore[arg-type]
        kalshi=None,
    )
    ing = UniversalMarketIngestor(creds=creds_stub, client=_PromoHTTP())  # type: ignore[arg-type]

    # Stub WS batch snapshot so we test full WS integration deterministically without live sockets!
    ws_called_slugs: list[str] = []

    from semarb.live.feeds import LiveBookSnapshot

    def _fake_ws_batch(raw_markets: Any, **kwargs: Any) -> dict[str, LiveBookSnapshot]:
        out: dict[str, LiveBookSnapshot] = {}
        for rm in raw_markets:
            s = str(rm.get("slug") or "")
            ws_called_slugs.append(s)
            ladder = OrderBookLadder(
                bids=(
                    PriceLevel(Fraction("0.52"), Fraction("40")),
                    PriceLevel(Fraction("0.50"), Fraction("100")),
                ),
                asks=(
                    PriceLevel(Fraction("0.55"), Fraction("35")),
                    PriceLevel(Fraction("0.57"), Fraction("80")),
                ),
            )
            out[s] = LiveBookSnapshot(VenueKind.PMUS, s, "", "", ladder, ladder, 10, 20, 0, True)
        return out

    ing.fetch_pmus_books_ws_batch = _fake_ws_batch  # type: ignore[method-assign]

    snap = ing.capture_snapshot(
        pmus_max_events=None,
        kalshi_max_events=None,
        fetch_pmus_pdfs=False,
        enrich_pmus_l2_max=0,
        use_ws_l2=True,
        enrich_kalshi_l2=False,
        include_sec_edgar=False,
        include_fred=False,
        include_noaa=False,
        include_opra=False,
        include_pm_intl_signals=False,
    )
    assert snap.coverage is not None
    assert snap.coverage.rfqs_paginated_complete is True
    assert snap.coverage.rfq_pages_fetched == 2
    assert len(snap.rfqs) == 2
    assert snap.coverage.rfq_promoted_markets_count == 1
    assert snap.coverage.pmus_ws_l2_hydrated_count == 3
    assert "outside-catalog-hot-slug" in ws_called_slugs

    promoted = next((m for m in snap.all_markets if m.market_id == "outside-catalog-hot-slug"), None)
    assert promoted is not None
    assert promoted.metadata["promoted_from_rfq"] is True
    assert promoted.metadata["has_l2"] is True
    assert promoted.orderbook is not None and len(promoted.orderbook.bids) == 2
    assert promoted.bid_qty == Fraction("40") and promoted.ask_qty == Fraction("35")
    # Live RFQ legs inherit exact WS L2 quotes directly!
    rfq1 = next(r for r in snap.rfqs if r.rfq_id == "rfq-1")
    leg_out = next(l for l in rfq1.legs if l.market_id == "outside-catalog-hot-slug")
    assert leg_out.best_bid == Fraction("0.52") and leg_out.bid_qty == Fraction("40")


def test_sound_upper_bound_screen_zero_false_negatives_vs_exact_ftap_lp() -> None:
    """Layer 3: Analytical O(n) screens agree 100% (ZERO false negatives) with exact HiGHS FTAP LP."""
    rng = random.Random(20261204)
    compiler = UniversalSeamCompiler()

    # 1) 60 random mutually-exclusive events (arb-free, short-YES arb, long-YES arb, one-sided, crossed)
    me_events: list[UniversalEvent] = []
    for i in range(60):
        n = rng.randint(2, 6)
        mkts: list[UniversalMarket] = []
        base_ps = [rng.uniform(0.05, 0.45) for _ in range(n)]
        if i % 4 == 0:
            # Normalize to arb-free
            tot = sum(base_ps)
            base_ps = [p / (tot * 1.15) for p in base_ps]
        for j, p in enumerate(base_ps):
            b = Fraction(max(1, min(97, int(round((p - 0.02) * 100)))), 100)
            a = Fraction(max(int(b * 100) + 1, min(99, int(round((p + 0.02) * 100)))), 100)
            bb = None if (i % 9 == 0 and j == n - 1) else b
            ba = None if (i % 11 == 0 and j == n - 1) else a
            if bb is None and ba is None:
                bb = b
            mkts.append(
                UniversalMarket(
                    venue=VenueKind.KALSHI,
                    market_id=f"me-{i}-{j}",
                    event_id=f"ev-me-{i}",
                    category="Economics",
                    title=f"Outcome {j}",
                    best_bid=bb,
                    best_ask=ba,
                    bid_qty=Fraction(20) if bb is not None else Fraction(0),
                    ask_qty=Fraction(20) if ba is not None else Fraction(0),
                    orderbook=_ladder(str(bb) if bb else None, str(ba) if ba else None, "20"),
                    fee_schedule=KALSHI_EMPIRICAL_FEES,
                )
            )
        ev = UniversalEvent(
            venue=VenueKind.KALSHI,
            event_id=f"ev-me-{i}",
            category="Economics",
            title=f"ME {i}",
            markets=tuple(mkts),
            mutually_exclusive=True,
            collateral_return_type="MECNET",
        )
        me_events.append(ev)

        can_arb, _, _ = sound_me_event_has_potential_surplus(ev, cardinality_k=1, include_fees=False)
        bundle = compiler._compile_mutually_exclusive_event(ev, snapshot_obs_deps=frozenset(), timestamp_ms=1000)
        assert bundle is not None
        if not bundle.ftap_arbitrage_free:
            # ZERO FALSE NEGATIVES invariant: every genuine FTAP violation MUST pass the O(n) screen!
            assert can_arb is True, f"False negative on ME event {i}: bid_sum={bundle.structural_bid_sum}, ask_sum={bundle.structural_ask_sum}"

    # 2) 40 random directional ladders ("above" and "below") -> exact O(m) iff vs HiGHS FTAP LP!
    dir_events: list[UniversalEvent] = []
    for i in range(40):
        n = rng.randint(2, 6)
        direction = "above" if i % 2 == 0 else "below"
        mkts = []
        for j in range(n):
            k_thr = Fraction(100 + 10 * j)
            b_val = Fraction(rng.randint(10, 85), 100)
            a_val = min(Fraction(98, 100), b_val + Fraction(rng.randint(1, 8), 100))
            mkts.append(
                UniversalMarket(
                    venue=VenueKind.KALSHI,
                    market_id=f"dir-{i}-{j}",
                    event_id=f"ev-dir-{i}",
                    category="Financials",
                    title=f"Strike {k_thr}",
                    best_bid=b_val,
                    best_ask=a_val,
                    bid_qty=Fraction(20),
                    ask_qty=Fraction(20),
                    orderbook=_ladder(str(b_val), str(a_val), "20"),
                    numeric_threshold=k_thr,
                    threshold_direction=direction,
                    fee_schedule=KALSHI_EMPIRICAL_FEES,
                )
            )
        ev = UniversalEvent(
            venue=VenueKind.KALSHI,
            event_id=f"ev-dir-{i}",
            category="Financials",
            title=f"Dir {i}",
            markets=tuple(mkts),
            mutually_exclusive=False,
            collateral_return_type="DIRECNET",
        )
        dir_events.append(ev)
        viol = sound_ladder_has_monotone_violation(ev)
        dir_bundles = compiler._compile_directional_ladder_events(
            ev, snapshot_obs_deps=frozenset(), opra_surfaces={}, timestamp_ms=1000
        )
        assert len(dir_bundles) == 1
        bundle = dir_bundles[0]
        _, lp_arb_free = find_market_consistent_prior(bundle.packet.contracts, bundle.books_by_contract, len(bundle.packet.worlds))
        assert viol == (not lp_arb_free), f"Ladder {i} ({direction}) mismatch: viol={viol} vs lp_arb_free={lp_arb_free}"

    # 3) `compile_snapshot(only_potential_arbitrage=True)` returns 100% of genuine arb clusters!
    snap_all = UniversalSnapshot(snapshot_id="s_screen", captured_at_ms=1000, events=tuple(me_events + dir_events))
    full_arbs = {b.packet.packet_id for b in compiler.compile_snapshot(snap_all, only_potential_arbitrage=False) if not b.ftap_arbitrage_free}
    fast_arbs = {b.packet.packet_id for b in compiler.compile_snapshot(snap_all, only_potential_arbitrage=True) if not b.ftap_arbitrage_free}
    assert full_arbs == fast_arbs

    # 4) Unhydrated PMUS event (`orderbook=None`, `has_l2=False`) with `eff_bid_sum > 1` fails closed to `fetch_full_l2_depth`!
    unhyd_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS,
            market_id=f"unhyd-{j}",
            event_id="ev-unhyd-pmus",
            category="politics",
            title=f"Cand {j}",
            best_bid=Fraction("0.60"),
            best_ask=Fraction("0.64"),
            bid_qty=Fraction(0),
            ask_qty=Fraction(0),
            orderbook=None,
            fee_schedule=PMUS_EMPIRICAL_FEES,
            metadata={"has_l2": False},
        )
        for j in range(3)
    )
    snap_unhyd = UniversalSnapshot(
        snapshot_id="s_unhyd",
        captured_at_ms=2000,
        events=(
            UniversalEvent(
                venue=VenueKind.PMUS,
                event_id="ev-unhyd-pmus",
                category="politics",
                title="Unhydrated High-Bid Event",
                markets=unhyd_mkts,
                mutually_exclusive=True,
                collateral_return_type="PMUS_ME",
            ),
        ),
    )
    ctrl_res = UniversalBothSidesController().run_cycle(snap_unhyd, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69})
    sub_d = next(d for d in ctrl_res.decisions if d.strategy_family == "variable_qty_subbasket_lp")
    assert sub_d.action_kind is DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
    assert sub_d.recommended_signal_query == "fetch_full_l2_depth:pmus:ev-unhyd-pmus"


def test_incremental_atms_embedding_cache_and_2stage_100pct_cross_venue_retrieval() -> None:
    """Layer 3: Finds cross-venue & SEC signal matches buried past index 1000 + reuses ATMS embedding cache."""
    pm_evs: list[UniversalEvent] = []
    ka_evs: list[UniversalEvent] = []
    for i in range(1060):
        is_target = (i == 1050)
        pm_title = "Federal Reserve Cuts Interest Rates by 50bps in December 2026" if is_target else f"Sports Game Matchup Alpha {i}"
        ka_title = "Federal Reserve Cuts Interest Rates by 50bps in December 2026" if is_target else f"Weather Temperature City Beta {i}"
        pm_cat = "macro" if is_target else "sports"
        ka_cat = "Economics" if is_target else "Climate"
        pm_m = UniversalMarket(
            venue=VenueKind.PMUS,
            market_id=f"pm-big-{i}",
            event_id=f"pm-ev-big-{i}",
            category=pm_cat,
            title=pm_title,
            best_bid=Fraction("0.45"),
            best_ask=Fraction("0.48"),
            close_time_ms=1_800_000_000_000,
            rule_doc_deps=frozenset({f"rule:pm:{i}"}),
        )
        ka_m = UniversalMarket(
            venue=VenueKind.KALSHI,
            market_id=f"ka-big-{i}",
            event_id=f"ka-ev-big-{i}",
            category=ka_cat,
            title=ka_title,
            best_bid=Fraction("0.55"),
            best_ask=Fraction("0.58"),
            close_time_ms=1_800_000_000_000,
            rule_doc_deps=frozenset({f"rule:ka:{i}"}),
        )
        pm_evs.append(UniversalEvent(VenueKind.PMUS, f"pm-ev-big-{i}", pm_cat, pm_title, (pm_m,), rule_doc_deps=frozenset({f"rule:pm:{i}"})))
        ka_evs.append(UniversalEvent(VenueKind.KALSHI, f"ka-ev-big-{i}", ka_cat, ka_title, (ka_m,), rule_doc_deps=frozenset({f"rule:ka:{i}"})))

    ext_sig = ExternalSignalRecord(
        signal_id="fred:FEDFUNDS",
        source_family="fred",
        entity_key="FEDFUNDS",
        observed_at_ms=1000,
        content_sha256="abc123",
        payload={"title": "Federal Reserve Interest Rates December 2026", "description": "Federal Reserve Cuts Interest Rates"},
    )
    snap = UniversalSnapshot(
        snapshot_id="big_1",
        captured_at_ms=1000,
        events=tuple(pm_evs + ka_evs),
        external_signals=(ext_sig,),
    )
    wm = UniversalLatentWorldModel()
    rep1 = wm.analyze_snapshot(snap)
    # Must discover the exact match buried at index 1050 (> 900 old cap!)
    assert any(c.pmus_market.market_id == "pm-big-1050" and c.kalshi_market.market_id == "ka-big-1050" for c in rep1.cross_venue_clashes)
    # Must discover the external signal link buried at index 1050 (> 600 old cap!)
    inward, = (scope for scope in rep1.external_scopes if scope.originating_listing is None)
    assert {(VenueKind.PMUS, "pm-big-1050"), (VenueKind.KALSHI, "ka-big-1050")} <= set(inward.instruments)

    misses_after_1 = wm.incremental_cache_misses
    hits_before_2 = wm.incremental_cache_hits
    # Cycle 2 on unchanged universe: 100% cache hit, ZERO new encodings!
    wm.analyze_snapshot(snap)
    assert wm.incremental_cache_misses == misses_after_1
    assert wm.incremental_cache_hits > hits_before_2

    # Cycle 3 with rulebook invalidation on event 1050 ONLY -> re-encodes ONLY event/market 1050!
    snap_inv = UniversalSnapshot(
        snapshot_id="big_3",
        captured_at_ms=2000,
        events=tuple(pm_evs + ka_evs),
        external_signals=(ext_sig,),
        invalidated_rule_deps=frozenset({"rule:pm:1050"}),
    )
    wm.analyze_snapshot(snap_inv)
    # Only the 1 invalidated event + its 1 market re-encoded (not all 2,120 events!)
    assert 1 <= (wm.incremental_cache_misses - misses_after_1) <= 2
