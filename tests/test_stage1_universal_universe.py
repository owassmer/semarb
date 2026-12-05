"""Comprehensive unit & safety tests for Stage 1 Universal Multi-Asset & External Rulebook Ingestion."""

from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sqlite3

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.cross_asset import OptionQuote
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.s1_seam import S1SeamAdapter
from semarb.universe import (
    ExternalSignalRecord,
    KALSHI_EMPIRICAL_FEES,
    LiveRFQLeg,
    LiveRFQObservation,
    OPRACrossAssetSnapshot,
    PMUS_EMPIRICAL_FEES,
    RulebookDocument,
    UniversalEvent,
    UniversalMarket,
    UniversalSeamCompiler,
    UniversalShadowTapeStore,
    UniversalSnapshot,
    UniverseStateTracker,
    analyze_live_rfq,
    build_opra_price_law_constraints,
    compute_model_free_digital_bounds_from_puts,
    evaluate_universal_snapshot,
    parse_pmus_product_terms_text,
    sha256_canonical,
)


def _ladder(bid: str | None, ask: str | None, qty: int = 50) -> OrderBookLadder:
    bids = (PriceLevel(price=Fraction(bid), quantity=Fraction(qty)),) if bid is not None else ()
    asks = (PriceLevel(price=Fraction(ask), quantity=Fraction(qty)),) if ask is not None else ()
    return OrderBookLadder(bids=bids, asks=asks)


# --------------------------------------------------------------------------- #
# 1. Hard AST Strictly-Read-Only Safety & US Compliance Invariants
# --------------------------------------------------------------------------- #


def test_universe_package_is_strictly_read_only_ast() -> None:
    """AST-audit every file in `semarb/universe/` for zero order execution imports or HTTP write calls."""
    forbidden_modules = {"executors", "live_trader", "fast_sniper", "treasury_rail", "unified_engine"}
    forbidden_literals = {"/v1/orders", "/v1/combos", "CONFIRM_LIVE_CAPITAL", "LIVE_ARMED"}
    forbidden_http_methods = {"post", "put", "delete", "patch"}
    pkg_dir = Path("semarb/universe")
    files = sorted(pkg_dir.glob("*.py"))
    assert len(files) >= 5

    for py_file in files:
        src = py_file.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_file))
        # This route also serves the public signed combo definition. Permit its
        # exact literal only as the path argument of the signed GET transport.
        read_paths = {id(n.args[0]) for n in ast.walk(tree)
                      if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                      and n.func.attr in {"_pmus_api_get", "_pmus_read_page"} and n.args
                      and isinstance(n.args[0], ast.Constant) and n.args[0].value == "/v1/combos"}
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not any(f in alias.name for f in forbidden_modules), f"Forbidden import in {py_file}: {alias.name}"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                assert not any(f in mod for f in forbidden_modules), f"Forbidden import-from in {py_file}: {mod}"
            elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                assert node.func.attr not in forbidden_http_methods, (
                    f"Forbidden HTTP write call .{node.func.attr}() in strictly read-only {py_file}"
                )
            elif isinstance(node, ast.Constant) and isinstance(node.value, str) and id(node) not in read_paths:
                for lit in forbidden_literals:
                    assert lit not in node.value, f"Forbidden execution literal {lit!r} in {py_file}"


def test_pm_intl_signal_hard_non_executable() -> None:
    m = UniversalMarket(
        venue=VenueKind.PM_INTL_SIGNAL,
        market_id="intl-test",
        event_id="ev-intl",
        category="politics",
        title="International Signal Only",
        executable=True,
    )
    assert m.executable is False


def test_empirical_pmus_and_kalshi_fee_calibration() -> None:
    # Matches live verified 2026-12-04 probe fills to the penny!
    # 3 contracts @ 0.50 -> 0.0695 * 3 * 0.25 = 0.052125 -> rounds to $0.05
    assert round(float(PMUS_EMPIRICAL_FEES.taker_fee_upfront(Fraction(1, 2), Fraction(3))), 2) == 0.05
    # 3 contracts @ 0.27 -> 0.0695 * 3 * 0.27 * 0.73 = 0.041095 -> rounds to $0.04
    assert round(float(PMUS_EMPIRICAL_FEES.taker_fee_upfront(Fraction(27, 100), Fraction(3))), 2) == 0.04
    # 70% API taker rebate -> 0.02085 net
    assert PMUS_EMPIRICAL_FEES.taker_coeff_net == Fraction(2085, 100_000)
    assert PMUS_EMPIRICAL_FEES.maker_fee(Fraction(1, 2), Fraction(100)) == Fraction(0)
    assert PMUS_EMPIRICAL_FEES.maker_fee(Fraction(1, 2), Fraction(10), is_combo=True) == Fraction(75, 1000)
    assert PMUS_EMPIRICAL_FEES.shared_per_instrument_bp is True
    assert PMUS_EMPIRICAL_FEES.collateral_return_enabled is False
    assert KALSHI_EMPIRICAL_FEES.carry_apy == Fraction(35, 1000)
    assert KALSHI_EMPIRICAL_FEES.collateral_return_enabled is True


# --------------------------------------------------------------------------- #
# 2. Legal Product-Terms PDF Parser & 3-Axis ATMS Provenance Delta Tracking
# --------------------------------------------------------------------------- #


def test_parse_pmus_product_terms_text() -> None:
    sample = """
    Attachment A: Terms & Conditions
    ELECTION WINNER CONTRACTS (EWC)
    Product Name: Will {participant} win {election}?
    Category: Politics
    Type: Event Contract
    Size: Each Contract has a notional size of $1.00.
    Minimum Tick: The Minimum Tick size for the Contract will not be less than $0.001.
    Margin: Margin is 100% of the at-risk amount.
    Underlying
    The Underlying for each Contract is the result of the specified election.
    Source Agency
    The official national election authority (https://www.conseil-constitutionnel.fr) or Associated Press.
    Settlement
    Contracts settle to $1.00 if the specified participant is certified winner, else $0.00.
    Contingencies
    If the election is postponed beyond the expiration date, the contract may be extended or voided.
    """
    title, sections, agencies = parse_pmus_product_terms_text(sample)
    assert "ELECTION WINNER CONTRACTS" in title
    assert sections["category"] == "Politics"
    assert "notional size of $1.00" in sections["size"]
    assert "result of the specified election" in sections["underlying"]
    assert "certified winner" in sections["settlement"]
    assert "postponed" in sections["contingencies"]
    assert any("conseil-constitutionnel.fr" in a for a in agencies)


def test_universe_state_tracker_novel_listings_and_atms_invalidation() -> None:
    tracker = UniverseStateTracker()
    doc_v1 = RulebookDocument(
        doc_id="pmus_EWC",
        source_kind="pmus_product_terms_pdf",
        uri="https://example.com/EWC.pdf",
        title="EWC",
        raw_text="v1",
        content_sha256=sha256_canonical("v1"),
    )
    sig_v1 = ExternalSignalRecord(
        signal_id="sec:TSLA:1",
        source_family="sec_edgar",
        entity_key="TSLA",
        observed_at_ms=1000,
        content_sha256=sha256_canonical({"form": "8-K", "v": 1}),
    )
    ne1, nm1, ir1, io1 = tracker.register_snapshot_deltas(
        event_ids=["pmus:ev1"],
        market_ids=["pmus:m1", "pmus:m2"],
        rulebooks={doc_v1.uri: doc_v1},
        external_signals=[sig_v1],
        opra_surfaces={},
        now_ms=1000,
    )
    assert ne1 == frozenset({"pmus:ev1"})
    assert nm1 == frozenset({"pmus:m1", "pmus:m2"})
    assert ir1 == frozenset()
    assert io1 == frozenset()

    # Identical pass -> zero novel listings, zero ATMS invalidations!
    ne2, nm2, ir2, io2 = tracker.register_snapshot_deltas(
        event_ids=["pmus:ev1"],
        market_ids=["pmus:m1", "pmus:m2"],
        rulebooks={doc_v1.uri: doc_v1},
        external_signals=[sig_v1],
        opra_surfaces={},
        now_ms=2000,
    )
    assert not ne2 and not nm2 and not ir2 and not io2

    # Rulebook amended + new SEC 8-K + new brand-new event!
    doc_v2 = RulebookDocument(
        doc_id="pmus_EWC",
        source_kind="pmus_product_terms_pdf",
        uri="https://example.com/EWC.pdf",
        title="EWC",
        raw_text="v2 amended clause",
        content_sha256=sha256_canonical("v2 amended clause"),
    )
    sig_v2 = ExternalSignalRecord(
        signal_id="sec:TSLA:2",
        source_family="sec_edgar",
        entity_key="TSLA",
        observed_at_ms=3000,
        content_sha256=sha256_canonical({"form": "8-K", "v": 2}),
    )
    ne3, nm3, ir3, io3 = tracker.register_snapshot_deltas(
        event_ids=["pmus:ev1", "pmus:ev_brand_new"],
        market_ids=["pmus:m1", "pmus:m2", "pmus:m_brand_new"],
        rulebooks={doc_v2.uri: doc_v2},
        external_signals=[sig_v2],
        opra_surfaces={},
        now_ms=3000,
    )
    assert ne3 == frozenset({"pmus:ev_brand_new"})
    assert nm3 == frozenset({"pmus:m_brand_new"})
    assert doc_v1.rule_dep_key in ir3 and doc_v2.rule_dep_key in ir3
    assert sig_v1.obs_dep_key in io3 and sig_v2.obs_dep_key in io3


# --------------------------------------------------------------------------- #
# 3. Model-Free Breeden-Litzenberger OPRA Digital Bounds & `priceLaws`
# --------------------------------------------------------------------------- #


def test_model_free_opra_digital_bounds_contain_true_survival_prob() -> None:
    # Exact 4-point distribution for terminal price S_T:
    #   S_T in {90, 100, 110, 120} with probs (0.20, 0.30, 0.30, 0.20)
    dist = [(Fraction(90), Fraction(2, 10)), (Fraction(100), Fraction(3, 10)), (Fraction(110), Fraction(3, 10)), (Fraction(120), Fraction(2, 10))]
    strikes = [Fraction(85), Fraction(95), Fraction(105), Fraction(115), Fraction(125)]
    quotes = []
    for k in strikes:
        fp = sum(p * max(Fraction(0), k - s) for s, p in dist)
        quotes.append(OptionQuote(strike=k, forward_put_price=fp, bid=fp, ask=fp))

    bounds = compute_model_free_digital_bounds_from_puts(
        underlying="SPY",
        expiration_date="2026-12-18",
        spot_price=Fraction(105),
        risk_free_apy=Fraction(0),
        dte_days=14,
        quotes=quotes,
    )
    assert len(bounds) == 3  # interior strikes 95, 105, 115
    for b in bounds:
        true_p_above = sum(p for s, p in dist if s >= b.strike)
        assert b.prob_above_lo <= true_p_above <= b.prob_above_hi

    surf = OPRACrossAssetSnapshot(
        underlying="SPY",
        expiration_date="2026-12-18",
        spot_price=Fraction(105),
        risk_free_apy=Fraction(0),
        dte_days=14,
        quotes_used=len(quotes),
        es95_upper_bound_usd=Fraction(15),
        es95_upper_bound_pct=14.29,
        digital_bounds=bounds,
        retrieved_at_ms=1000,
        content_sha256="abc",
    )
    lcs = build_opra_price_law_constraints(surf, [Fraction(95), Fraction(105), Fraction(115)])
    assert len(lcs) == 6
    # Verify true interval law q = (0.20, 0.30, 0.30, 0.20) satisfies EVERY generated linear constraint!
    q_true = [0.20, 0.30, 0.30, 0.20]
    for lc in lcs:
        lhs = sum(r * q for r, q in zip(lc.row, q_true))
        assert lhs <= lc.rhs + 1e-12


# --------------------------------------------------------------------------- #
# 4. Zero-Proxy Multi-Category Compilation, FTAP Zero-Fake-EV, RFQs & SQLite Tape
# --------------------------------------------------------------------------- #


def _make_sample_snapshot(*, inject_arb: bool = False) -> UniversalSnapshot:
    doc_pol = RulebookDocument(
        doc_id="pmus_EWC",
        source_kind="pmus_product_terms_pdf",
        uri="https://www.polymarketexchange.com/files/product-terms/EWC.pdf",
        title="EWC",
        raw_text="Election winner terms",
        content_sha256=sha256_canonical("ewc"),
    )
    # 1. Politics mutually exclusive (3-way election; arb-free unless inject_arb=True)
    b1, a1 = ("0.55", "0.56") if inject_arb else ("0.49", "0.50")
    b2, a2 = ("0.40", "0.41") if inject_arb else ("0.27", "0.28")
    b3, a3 = ("0.25", "0.26") if inject_arb else ("0.10", "0.11")
    ev_pol = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="pres-fra-2027",
        category="politics",
        title="2027 French Presidential Election",
        mutually_exclusive=True,
        collateral_return_type="PMUS_ME",
        rule_doc_deps=frozenset({doc_pol.rule_dep_key}),
        markets=(
            UniversalMarket(venue=VenueKind.PMUS, market_id="fra-a", event_id="pres-fra-2027", category="politics", title="A", clearing_structure="mutually_exclusive", best_bid=Fraction(b1), best_ask=Fraction(a1), bid_qty=Fraction(100), ask_qty=Fraction(100), orderbook=_ladder(b1, a1), fee_schedule=PMUS_EMPIRICAL_FEES),
            UniversalMarket(venue=VenueKind.PMUS, market_id="fra-b", event_id="pres-fra-2027", category="politics", title="B", clearing_structure="mutually_exclusive", best_bid=Fraction(b2), best_ask=Fraction(a2), bid_qty=Fraction(100), ask_qty=Fraction(100), orderbook=_ladder(b2, a2), fee_schedule=PMUS_EMPIRICAL_FEES),
            UniversalMarket(venue=VenueKind.PMUS, market_id="fra-c", event_id="pres-fra-2027", category="politics", title="C", clearing_structure="mutually_exclusive", best_bid=Fraction(b3), best_ask=Fraction(a3), bid_qty=Fraction(100), ask_qty=Fraction(100), orderbook=_ladder(b3, a3), fee_schedule=PMUS_EMPIRICAL_FEES),
        ),
    )

    # 2. Kalshi Economics directional ladder (DIRECNET, arb-free!)
    ev_econ = UniversalEvent(
        venue=VenueKind.KALSHI,
        event_id="KXCPI-26DEC",
        category="Economics",
        title="December CPI YoY",
        mutually_exclusive=False,
        collateral_return_type="DIRECNET",
        markets=(
            UniversalMarket(venue=VenueKind.KALSHI, market_id="KXCPI-2.5", event_id="KXCPI-26DEC", category="Economics", title=">= 2.5%", clearing_structure="directional_ladder", best_bid=Fraction("0.72"), best_ask=Fraction("0.74"), bid_qty=Fraction(100), ask_qty=Fraction(100), orderbook=_ladder("0.72", "0.74"), numeric_threshold=Fraction("2.5"), threshold_direction="above", fee_schedule=KALSHI_EMPIRICAL_FEES),
            UniversalMarket(venue=VenueKind.KALSHI, market_id="KXCPI-3.0", event_id="KXCPI-26DEC", category="Economics", title=">= 3.0%", clearing_structure="directional_ladder", best_bid=Fraction("0.32"), best_ask=Fraction("0.34"), bid_qty=Fraction(100), ask_qty=Fraction(100), orderbook=_ladder("0.32", "0.34"), numeric_threshold=Fraction("3.0"), threshold_direction="above", fee_schedule=KALSHI_EMPIRICAL_FEES),
        ),
    )

    # 3. Finance time-ladder (PMUS OpenAI IPO by Mar 2027 vs Jun 2027)
    ev_fin = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="openai-ipo",
        category="finance",
        title="OpenAI IPO Confirmed By",
        mutually_exclusive=False,
        collateral_return_type="PMUS_TIME_LADDER",
        markets=(
            UniversalMarket(venue=VenueKind.PMUS, market_id="openai-mar", event_id="openai-ipo", category="finance", title="Mar 31", clearing_structure="directional_ladder", best_bid=Fraction("0.12"), best_ask=Fraction("0.13"), bid_qty=Fraction(100), ask_qty=Fraction(100), orderbook=_ladder("0.12", "0.13"), close_time_ms=1_806_451_200_000, fee_schedule=PMUS_EMPIRICAL_FEES),
            UniversalMarket(venue=VenueKind.PMUS, market_id="openai-jun", event_id="openai-ipo", category="finance", title="Jun 30", clearing_structure="directional_ladder", best_bid=Fraction("0.39"), best_ask=Fraction("0.40"), bid_qty=Fraction(100), ask_qty=Fraction(100), orderbook=_ladder("0.39", "0.40"), close_time_ms=1_814_313_600_000, fee_schedule=PMUS_EMPIRICAL_FEES),
        ),
    )

    # 4. Live 2-leg cross-category RFQ (Politics x Finance!)
    rfq = LiveRFQObservation(
        rfq_id="rfq-test-001",
        combo_symbol="crossd-1492a6ec4dfc0b26",
        cash_order_qty_usd=Fraction(50),
        legs=(
            LiveRFQLeg(market_id="fra-a", side="SIDE_BUY", best_bid=Fraction("0.49"), best_ask=Fraction("0.50"), bid_qty=Fraction(500), ask_qty=Fraction(500)),
            LiveRFQLeg(market_id="openai-jun", side="SIDE_BUY", best_bid=Fraction("0.39"), best_ask=Fraction("0.40"), bid_qty=Fraction(500), ask_qty=Fraction(500)),
        ),
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=1000,
        observed_at_ms=1001,
    )

    return UniversalSnapshot(
        snapshot_id="snap_test_001",
        captured_at_ms=1001,
        events=(ev_pol, ev_econ, ev_fin),
        rfqs=(rfq,),
        rulebooks={doc_pol.uri: doc_pol},
        external_signals=(
            ExternalSignalRecord(signal_id="fred:DGS3MO", source_family="fred", entity_key="DGS3MO", observed_at_ms=1000, content_sha256="h1", payload={"value": "4.30"}),
        ),
        novel_event_ids=frozenset({"pmus:pres-fra-2027"}),
        novel_market_ids=frozenset({"pmus:fra-a"}),
    )


def test_universal_seam_compiler_zero_fake_ev_and_detects_real_arb(tmp_path: Path) -> None:
    compiler = UniversalSeamCompiler()
    assert isinstance(compiler, S1SeamAdapter)

    # 1) Arb-free universal snapshot -> ZERO spurious EV violations across Politics, Economics & Finance!
    snap_clean = _make_sample_snapshot(inject_arb=False)
    pkts = compiler.emit_packets({"snapshot": snap_clean})
    assert len(pkts) == 3  # ME politics + DIRECNET Kalshi econ + TIME_LADDER PMUS finance
    # Verify PMUS empirical collateral_return_enabled=False maps to standalone while Kalshi DIRECNET maps to directional_ladder!
    by_id = {p.packet_id: p for p in pkts}
    assert by_id[f"me:{VenueKind.PMUS.value}:pres-fra-2027"].margin_structure == "standalone"
    assert by_id[f"dir:{VenueKind.KALSHI.value}:KXCPI-26DEC"].margin_structure == "directional_ladder"

    report, rfq_analyses = evaluate_universal_snapshot(snap_clean)
    assert report.spurious_ev_violations_count == 0
    assert report.arb_free_clusters_count == 3
    assert report.genuine_structural_arb_clusters_count == 0
    # ZERO fabricated 12.72x multiplier when no empirical opportunity rates are supplied!
    assert report.dinkelbach_prior_uncalibrated is True
    assert report.dinkelbach_breadth_multiplier == 1.0
    assert report.dinkelbach_selected_count == 0
    assert report.pmus_collateral_return_enabled_live is False
    assert report.counterfactual_collat_return_max_cash_usd >= report.live_regime_max_cash_usd

    # Verify RFQ analysis (exact Fréchet bounds + Pillar 6 2-leg exact partition + honest private visibility!)
    assert len(rfq_analyses) == 1
    ra = rfq_analyses[0]
    assert ra.quote_visibility == "private_to_requester"
    assert ra.cheapest_single_leg_cover_usd is not None and ra.cheapest_single_leg_cover_usd > 0.0
    assert ra.min_covered_combo_ask_usd is not None and ra.min_covered_combo_ask_usd > ra.cheapest_single_leg_cover_usd
    assert ra.frechet_prob_lo == pytest.approx(0.0, abs=1e-6)
    assert ra.frechet_prob_hi == pytest.approx(0.40, abs=1e-6)
    assert ra.exact_partition_coverage is not None
    assert ra.exact_partition_coverage.covered_on_entire_cube is True

    # Verify SQLite shadow tape persistence (proper coverable-liability columns, legacy indep_mid left NULL!)
    db = tmp_path / "shadow.sqlite"
    store = UniversalShadowTapeStore(db)
    store.record_snapshot(snap_clean, rfq_analyses)
    store.close()
    conn = sqlite3.connect(str(db))
    assert conn.execute("SELECT COUNT(*) FROM snapshots").fetchone()[0] == 1
    assert conn.execute("SELECT COUNT(*) FROM events").fetchone()[0] == 3
    assert conn.execute("SELECT COUNT(*) FROM markets").fetchone()[0] == 7
    assert conn.execute("SELECT COUNT(*) FROM rfqs").fetchone()[0] == 1
    row_rfq = conn.execute(
        "SELECT indep_mid, cheapest_single_leg_cover_usd, min_covered_combo_ask_usd, quote_visibility FROM rfqs"
    ).fetchone()
    assert row_rfq[0] is None  # Zero silent schema corruption of legacy columns!
    assert row_rfq[1] > 0.0 and row_rfq[2] > row_rfq[1] and row_rfq[3] == "private_to_requester"
    assert conn.execute("SELECT COUNT(*) FROM rulebooks").fetchone()[0] == 1
    assert conn.execute("SELECT COUNT(*) FROM external_signals").fetchone()[0] == 1
    conn.close()

    # 2) Genuine structural arb (bids sum to 1.20 > 1.00) -> flagged as non-arb-free with positive EV!
    snap_arb = _make_sample_snapshot(inject_arb=True)
    report_arb, _ = evaluate_universal_snapshot(snap_arb)
    assert report_arb.spurious_ev_violations_count == 0
    assert report_arb.genuine_structural_arb_clusters_count == 1
    arb_row = next(r for r in report_arb.cluster_samples if not r.ftap_arbitrage_free)
    assert arb_row.unified_linear_ev_usd > 0.0


def test_regression_downward_one_touch_and_non_me_cumulative_achievement() -> None:
    """Regression test for two real live-data semantic catches:
    1. `ASSET_PRICE_DIRECTION_DOWN` ("Below $50k" @ 0.84 vs "Below $45k" @ 0.56 vs "Below $40k" @ 0.35)
       is monotone DECREASING in strike -> arb-free (0.0 EV, NEVER inverted into fake $0.48 arb!).
    2. `ASTATC.pdf` cumulative achievement markets (16.5+ TDs, 20.5+ TDs) whose asks happen to sum near 1
       MUST NOT be misclassified as mutually exclusive via price-sum heuristics!
    """
    from semarb.universe.ingestor import _infer_pmus_event_structure, _parse_pmus_numeric_threshold

    raw_down_mkts = [
        {"slug": "btc-50k", "assetPriceTerms": {"strike": {"value": "50000"}, "direction": "ASSET_PRICE_DIRECTION_DOWN"}},
        {"slug": "btc-45k", "assetPriceTerms": {"strike": {"value": "45000"}, "direction": "ASSET_PRICE_DIRECTION_DOWN"}},
        {"slug": "btc-40k", "assetPriceTerms": {"strike": {"value": "40000"}, "direction": "ASSET_PRICE_DIRECTION_DOWN"}},
    ]
    for rm, exp_k in zip(raw_down_mkts, (Fraction(50_000), Fraction(45_000), Fraction(40_000))):
        thr, direction = _parse_pmus_numeric_threshold(rm)
        assert thr == exp_k
        assert direction == "below"

    ev_down = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="btc-low-2026",
        category="crypto",
        title="How low will Bitcoin get?",
        mutually_exclusive=False,
        collateral_return_type="PMUS_DIR",
        markets=(
            UniversalMarket(venue=VenueKind.PMUS, market_id="btc-50k", event_id="btc-low-2026", category="crypto", title="Below 50k", best_bid=Fraction("0.84"), best_ask=Fraction("0.85"), bid_qty=Fraction(50), ask_qty=Fraction(50), orderbook=_ladder("0.84", "0.85"), numeric_threshold=Fraction(50_000), threshold_direction="below", fee_schedule=PMUS_EMPIRICAL_FEES),
            UniversalMarket(venue=VenueKind.PMUS, market_id="btc-45k", event_id="btc-low-2026", category="crypto", title="Below 45k", best_bid=Fraction("0.56"), best_ask=Fraction("0.57"), bid_qty=Fraction(50), ask_qty=Fraction(50), orderbook=_ladder("0.56", "0.57"), numeric_threshold=Fraction(45_000), threshold_direction="below", fee_schedule=PMUS_EMPIRICAL_FEES),
            UniversalMarket(venue=VenueKind.PMUS, market_id="btc-40k", event_id="btc-low-2026", category="crypto", title="Below 40k", best_bid=Fraction("0.35"), best_ask=Fraction("0.36"), bid_qty=Fraction(50), ask_qty=Fraction(50), orderbook=_ladder("0.35", "0.36"), numeric_threshold=Fraction(40_000), threshold_direction="below", fee_schedule=PMUS_EMPIRICAL_FEES),
        ),
    )
    snap = UniversalSnapshot(snapshot_id="reg_down", captured_at_ms=1000, events=(ev_down,))
    rep, _ = evaluate_universal_snapshot(snap)
    assert rep.arb_free_clusters_count == 1
    assert rep.genuine_structural_arb_clusters_count == 0
    assert rep.spurious_ev_violations_count == 0

    # Cumulative achievement (`ASTATC.pdf`) and k-of-n qualification (`AQC.pdf` Top-4 / Playoffs)
    # must NOT be tagged k=1 mutually exclusive!
    raw_astatc = [
        {"slug": "td-16", "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/ASTATC.pdf", "bestBidQuote": {"value": "0.72"}, "bestAskQuote": {"value": "0.73"}},
        {"slug": "td-20", "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/ASTATC.pdf", "bestBidQuote": {"value": "0.26"}, "bestAskQuote": {"value": "0.27"}},
        {"slug": "td-24", "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/ASTATC.pdf", "bestBidQuote": {"value": "0.03"}, "bestAskQuote": {"value": "0.04"}},
    ]
    is_me, crt = _infer_pmus_event_structure({}, raw_astatc)
    assert is_me is False
    assert crt == ""

    raw_aqc_top4 = [
        {"slug": "epl-top4-ars", "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/AQC.pdf", "bestBidQuote": {"value": "0.95"}, "bestAskQuote": {"value": "0.96"}},
        {"slug": "epl-top4-liv", "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/AQC.pdf", "bestBidQuote": {"value": "0.92"}, "bestAskQuote": {"value": "0.93"}},
        {"slug": "epl-top4-mci", "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/AQC.pdf", "bestBidQuote": {"value": "0.88"}, "bestAskQuote": {"value": "0.89"}},
        {"slug": "epl-top4-cfc", "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/AQC.pdf", "bestBidQuote": {"value": "0.70"}, "bestAskQuote": {"value": "0.71"}},
    ]
    is_me_q, crt_q = _infer_pmus_event_structure({}, raw_aqc_top4)
    assert is_me_q is False
    assert crt_q == ""

