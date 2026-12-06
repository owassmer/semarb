"""Comprehensive unit, AST-safety, and mathematical invariant tests for Stage 2 Latent Researcher & Controller."""

from __future__ import annotations

import ast
import json
from fractions import Fraction
from pathlib import Path

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.latent import (
    ATMSDecisionCache,
    CardinalityEventSpec,
    DecisionActionKind,
    UniversalBothSidesController,
    UniversalLatentWorldModel,
    compile_cross_venue_clash_packet,
    infer_legal_cardinality_k,
    solve_hypersimplex_ftap,
)
from semarb.universe import (
    ExternalSignalRecord,
    KALSHI_EMPIRICAL_FEES,
    LiveRFQLeg,
    LiveRFQObservation,
    OPRACrossAssetSnapshot,
    OPRADigitalBound,
    PMUS_EMPIRICAL_FEES,
    RulebookDocument,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    sha256_canonical,
)


def _ladder(bid: str | None, ask: str | None, qty: int = 100) -> OrderBookLadder:
    bids = (PriceLevel(price=Fraction(bid), quantity=Fraction(qty)),) if bid is not None else ()
    asks = (PriceLevel(price=Fraction(ask), quantity=Fraction(qty)),) if ask is not None else ()
    return OrderBookLadder(bids=bids, asks=asks)


def test_s1_replay_withdraws_a_funded_scope_when_governing_source_revises(tmp_path):
    from semarb.core.clash_duality import solve_clash
    from semarb.growth.s1_seam_consumer import (
        S1PublicationStore, S1ReadTrace, S1ReadTraceEntry, S1SettlementInquiryConsumer, S1SnapshotReads,
    )
    from semarb.latent.datasets import recorded_bracket_instance
    from semarb.live.auth import ExecutionMode
    from semarb.live.decision_replay import replay_funded_decisions
    from semarb.live.universal_executor import UniversalExecutionEngine
    from semarb.universe.shadow_runner import UniversalShadowTapeStore

    original = ExternalSignalRecord("original", "authority", "result", 1000, sha256_canonical("one pays"))
    revision = ExternalSignalRecord(
        "amended", "authority", "result", 1400, sha256_canonical("also permit no winner"),
        revises=(original.signal_id,),
    )
    markets = tuple(
        UniversalMarket(
            venue, name, name, "test", name, best_bid=Fraction("0.14"), best_ask=Fraction("0.16"),
            orderbook=_ladder("0.14", "0.16", 5), metadata={"has_l2": True}, book_received_at_ms=1000,
        )
        for venue, name in ((VenueKind.PMUS, "first"), (VenueKind.KALSHI, "second"), (VenueKind.KALSHI, "third"))
    )
    events = tuple(UniversalEvent(m.venue, m.event_id, m.category, m.title, (m,)) for m in markets)
    snapshots = [
        UniversalSnapshot(f"shot-{stamp}", stamp, events, available_at_ms=stamp, external_signals=sources)
        for stamp, sources in (
            (1050, (original,)), (1200, (original,)), (1400, (original, revision)), (1500, (original, revision)),
        )
    ]
    coordinates = {(m.venue, m.market_id): (m.market_id, m.market_id) for m in markets}

    def publish(snapshot, states, available):
        reads = S1SnapshotReads(snapshot, set(coordinates))
        accessors = [("obs", (original.source_family, original.signal_id))]
        accessors.extend(("block", (venue.value, mid)) for venue, mid in coordinates)
        trace = S1ReadTrace(tuple(
            S1ReadTraceEntry(kind, key, reads.read(kind, key)[0]) for kind, key in accessors
        ))
        support = [tuple(zip((m.market_id for m in markets), state, strict=True)) for state in states]
        law = [[{"__tuple__": [{"__tuple__": [name, val]} for name, val in row]}, [1, len(states)]]
               for row in support]
        return reads.bind_scope(
            scope_id="authoritative_scope", cash_coordinates=coordinates, trace=trace,
            stratum="norm_conseq", available_at_ms=available,
            credal_state={"support": support, "laws": [law]},
        )

    single_winner = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    records = [publish(snapshots[0], single_winner, 1100),
               publish(snapshots[2], single_winner + [(0, 0, 0)], 1450)]
    path = tmp_path / "publications.json"
    path.write_text(json.dumps({"joint_scopes": records}))
    consumer = S1SettlementInquiryConsumer(publication_store=S1PublicationStore(path))

    tape_path = tmp_path / "market.sqlite"
    tape = UniversalShadowTapeStore(tape_path)
    try:
        for snapshot in snapshots:
            tape.record_snapshot(snapshot)
    finally:
        tape.close()
    engine = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY, starting_pmus_cash_usd=30, starting_kalshi_cash_usd=30,
        ledger_path=":memory:",
    )
    try:
        report = replay_funded_decisions(
            (tape_path,), engine, UniversalBothSidesController(), s1_inquiry_consumer=consumer,
        )
        first, priced, withdrawn, amended = report["captures"]
        assert not first["s1_scope_publications"] and not withdrawn["s1_scope_publications"]
        assert priced["selected_structural_policies"] == 1 and priced["selected_structural_floor_usd"] > 0
        assert amended["selected_structural_policies"] == 0 and amended["verified_scopes"] == 1
        assert amended["largest_verified_scope_gross_upper_usd"] == 0
        observations = [
            item["scope_supervision"]
            for packed, in engine.execution_ledger.conn.execute(
                "SELECT alternatives_json FROM decisions ORDER BY ts_ms"
            )
            for item in json.loads(packed) if "scope_supervision" in item
        ]
        assert [len(record["worlds"]) for record in observations] == [3, 4]
        for record in observations:
            market, pool = recorded_bracket_instance(record)
            certificate = solve_clash(market, initial_worlds=pool)
            assert Fraction(record["bracket"]["upper_bound"]) == certificate.to_primal_dual_bracket(market).upper_bound
    finally:
        engine.close()


@pytest.mark.parametrize("from_listing", [False, True])
def test_joint_scope_publication_reaches_the_same_funded_controller_in_both_directions(from_listing, tmp_path, monkeypatch):
    from dataclasses import replace

    from semarb.growth.s1_seam import S1BeliefPacket, SeamContract, WorldAtom
    from semarb.growth.s1_seam_consumer import S1JointScopePublication, S1ReadTrace, S1ReadTraceEntry, S1SettlementInquiryConsumer
    from semarb.live.auth import ExecutionMode
    from semarb.live.universal_executor import UniversalExecutionEngine

    title = "An independent award board selects one of three distinct recipients"
    signal = ExternalSignalRecord(
        "award-board-v1", "test_authority", "award board", 900, sha256_canonical(title),
        {"content": title}, published_at_ms=850,
    )
    markets = tuple(UniversalMarket(
        venue, mid, f"event-{index}", "test_award", title,
        rules_text=title, best_bid=Fraction("0.14"), best_ask=Fraction("0.16"),
        orderbook=_ladder("0.14", "0.16", 5), metadata={"has_l2": True},
        book_received_at_ms=950, is_novel_listing=from_listing and index == 0,
    ) for index, (venue, mid) in enumerate(((VenueKind.PMUS, "shared"), (VenueKind.KALSHI, "shared"),
                                          (VenueKind.KALSHI, "third"))))
    snapshot = UniversalSnapshot(
        "joint-source-fixture", 1000,
        tuple(UniversalEvent(m.venue, m.event_id, m.category, m.title, (m,)) for m in markets),
        external_signals=(signal,), available_at_ms=1000,
    )
    # A zero-price third world for every two-leg subset makes the full scope consequential.
    worlds = tuple(WorldAtom(f"recipient:{i}") for i in range(3))
    contracts = tuple(SeamContract(m.market_id, m.venue, tuple(Fraction(i == j) for j in range(3)))
                      for i, m in enumerate(markets))
    packet = S1BeliefPacket("board:joint_cash", worlds, contracts, (1 / 3,) * 3)
    versions = {(m.venue, m.market_id): m.listing_version(m.listing_terms(), None, sha256_canonical(m.rules_text))
                for m in markets}
    trace = S1ReadTrace((S1ReadTraceEntry("block", ("award-board",), signal.content_sha256),))
    publication = S1JointScopePublication(packet, versions, frozenset({signal.obs_dep_key}), trace, "norm_conseq", 1000, 1000)
    calls = []

    class Publisher:
        def resolve_external_scope(self, proposal, _snapshot):
            if (proposal.originating_listing is not None) != from_listing:
                return None
            calls.append(proposal)
            assert proposal.sources == (signal,)
            return publication

        def resolve_settlement_scope(self, query):
            return None

    truth = {("block", ("award-board",)): signal.content_sha256, ("pub", (packet.packet_id,)): publication.commitment}
    resolver = S1SettlementInquiryConsumer(resolver=Publisher(), trace_reader=lambda kind, key: truth.get((kind, key)))
    budgets = {VenueKind.PMUS: 30, VenueKind.KALSHI: 30}
    ctrl = UniversalBothSidesController()
    plain = ctrl.run_cycle(snapshot, free_bp_by_venue=budgets)
    assert not any(d.funded_policy for d in plain.decisions)
    cycle = ctrl.run_cycle(snapshot, free_bp_by_venue=budgets, s1_inquiry_consumer=resolver)
    assert len(calls) == 1
    if from_listing:
        assert calls[0].originating_listing in versions
    else:
        assert set(calls[0].instruments) == set(versions)
    decision, = (d for d in cycle.decisions if d.strategy_family == "external_joint_scope")
    assert decision.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB
    assert decision.verified_bracket is not None and set(decision.verified_bracket.instruments) == set(versions)
    assert cycle.sequence_allocation.selected_candidate_ids == (decision.decision_id,)
    assert decision.funded_policy.settlement_floor_usd > 0

    ledger_path = tmp_path / "execution.sqlite"
    engine = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY, starting_pmus_cash_usd=30,
                                      starting_kalshi_cash_usd=30, ledger_path=ledger_path)
    try:
        search = replace(ctrl.world_model.search_market_proposals(snapshot), available_at_ms=snapshot.as_of_ms)

        def unexpected_search(_snapshot):
            pytest.fail("Funded pricing entered corpus search")

        monkeypatch.setattr(ctrl.world_model, "search_market_proposals", unexpected_search)
        before_publication, _, _ = engine.price_market_snapshot(
            ctrl, snapshot, s1_inquiry_consumer=resolver,
            semantic_search=replace(search, available_at_ms=snapshot.as_of_ms + 1),
        )
        assert before_publication.discovery.external_scopes == ()
        published, _, _ = engine.price_market_snapshot(ctrl, snapshot, s1_inquiry_consumer=resolver, semantic_search=search)
        assert published.discovery.search_publication_id == snapshot.snapshot_id
        assert published.sequence_allocation.selected_candidate_ids == (decision.decision_id,)

        revised = replace(snapshot, external_signals=(replace(signal, content_sha256=sha256_canonical(title + " revised")),))
        revised_cycle, _, _ = engine.price_market_snapshot(ctrl, revised, s1_inquiry_consumer=resolver, semantic_search=search)
        assert revised_cycle.discovery.external_scopes == ()

        receipt, = engine.process_controller_cycle(cycle, current_books_by_instrument={
            (m.venue, m.market_id): m.orderbook for m in markets
        }, dry_run=True)
        assert receipt.accepted and receipt.dry_run and len(receipt.order_ids) == 3
        assert len({lot.lot_id for lot in engine.owned_inventory}) == 3
        assert engine.scoreboard.completed_trades_count == 0
        ledger = engine.execution_ledger
        fills = tuple(fill for venue in budgets for fill in ledger.fills(venue, book="paper"))
        assert {(fill.venue, fill.instrument_id, fill.yes_qty) for fill in fills} == {
            (leg.venue, leg.instrument_id, leg.quantity) for leg in decision.legs
        }
        assert all(not ledger.fills(venue) and not ledger.unsettled_order_ids(venue) for venue in budgets)
        assert ledger.conn.execute("SELECT ts_ms,arm FROM decisions ORDER BY decision_id").fetchall() == [
            (snapshot.as_of_ms, "paper_observation"), (snapshot.as_of_ms, "paper"),
        ]
        before = dict(engine.free_bp_by_venue)
        assert engine.process_controller_cycle(cycle, dry_run=True) == [receipt]
        assert engine.free_bp_by_venue == before
    finally:
        engine.close()
    restarted = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY, ledger_path=ledger_path)
    try:
        assert restarted.process_controller_cycle(cycle, dry_run=True) == [receipt]
        assert restarted.execution_ledger.conn.execute("SELECT count(*) FROM fills").fetchone() == (3,)
    finally:
        restarted.close()

    # A changed body invalidates the source version even when retrieval still proposes the scope.
    changed = replace(signal, content_sha256=sha256_canonical(title + " changed"))
    calls.clear()
    no_longer_current = replace(snapshot, external_signals=(changed,))
    assert not resolver.resolve_external_scopes(no_longer_current, cycle.discovery.external_scopes)


# --------------------------------------------------------------------------- #
# 1. Hard AST Audit: Read-Only + ZERO UNEXAMINED / Slow-Reader Triage States
# --------------------------------------------------------------------------- #


def test_stage2_latent_modules_read_only_and_zero_unexamined_ast() -> None:
    forbidden_modules = {"executors", "live_trader", "fast_sniper", "treasury_rail", "unified_engine", "live_bridge"}
    forbidden_http = {"post", "put", "delete", "patch"}
    stage2_files = [
        Path("semarb/latent/world_model.py"),
        Path("semarb/latent/cardinality_clash.py"),
        Path("semarb/latent/controller.py"),
    ]
    for py_file in stage2_files:
        src = py_file.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=str(py_file))
        for node in ast.walk(tree):
            if isinstance(node, ast.Import):
                for alias in node.names:
                    assert not any(f in alias.name for f in forbidden_modules), f"Forbidden import in {py_file}: {alias.name}"
            elif isinstance(node, ast.ImportFrom):
                mod = node.module or ""
                assert not any(f in mod for f in forbidden_modules), f"Forbidden import-from in {py_file}: {mod}"
            elif isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
                assert node.func.attr not in forbidden_http, f"Forbidden HTTP write .{node.func.attr}() in {py_file}"
            elif isinstance(node, ast.Name):
                assert node.id not in ("UNEXAMINED", "CellStatus"), f"Legacy slow-reader state {node.id} in {py_file}"


# --------------------------------------------------------------------------- #
# 2. Exact O(n) k-of-n Hypersimplex FTAP & Superhedging Tests
# --------------------------------------------------------------------------- #


def test_hypersimplex_ftap_arb_free_and_violated() -> None:
    # 1) Arb-free Top-4 (6 teams, bids sum to 3.85, asks sum to 4.15 -> inside Delta_{6, 4}!)
    mkts_clean = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS,
            market_id=f"team-{i}",
            event_id="epl-2027-top4",
            category="sports",
            title=f"Team {i} Top 4",
            best_bid=Fraction(b),
            best_ask=Fraction(a),
            bid_qty=Fraction(50),
            ask_qty=Fraction(50),
            orderbook=_ladder(b, a),
            contract_terms_url="https://www.polymarketexchange.com/files/product-terms/AQC.pdf",
            fee_schedule=PMUS_EMPIRICAL_FEES,
        )
        for i, (b, a) in enumerate(
            [("0.88", "0.91"), ("0.82", "0.86"), ("0.75", "0.80"), ("0.65", "0.70"), ("0.45", "0.52"), ("0.30", "0.36")]
        )
    )
    ev_clean = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="epl-2027-top4",
        category="sports",
        title="EPL Top 4 Qualification",
        markets=mkts_clean,
        metadata={"cardinality_k": 4},
    )
    spec = infer_legal_cardinality_k(ev_clean)
    assert spec is not None
    assert spec.cardinality_k == 4
    assert spec.relation == "exact"

    res_clean = solve_hypersimplex_ftap(spec)
    assert res_clean.ftap_arbitrage_free is True
    assert res_clean.certified_worst_case_surplus_usd == 0.0
    assert res_clean.market_consistent_probs is not None
    assert sum(res_clean.market_consistent_probs) == pytest.approx(4.0, abs=1e-4)

    # 2) Violated Top-4: bids sum to 4.25 > 4.00 -> certified $0.25 locked worst-case short-all surplus!
    mkts_arb = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS,
            market_id=f"team-{i}",
            event_id="epl-2027-top4-arb",
            category="sports",
            title=f"Team {i} Top 4",
            best_bid=Fraction(b),
            best_ask=Fraction(a),
            bid_qty=Fraction(50),
            ask_qty=Fraction(50),
            orderbook=_ladder(b, a),
            contract_terms_url="https://www.polymarketexchange.com/files/product-terms/AQC.pdf",
            fee_schedule=PMUS_EMPIRICAL_FEES,
        )
        for i, (b, a) in enumerate(
            [("0.90", "0.92"), ("0.85", "0.87"), ("0.80", "0.82"), ("0.70", "0.72"), ("0.60", "0.62"), ("0.40", "0.42")]
        )
    )
    spec_arb = CardinalityEventSpec(
        event_id="epl-2027-top4-arb",
        venue=VenueKind.PMUS,
        category="sports",
        title="EPL Top 4",
        cardinality_k=4,
        relation="exact",
        markets=mkts_arb,
    )
    res_arb = solve_hypersimplex_ftap(spec_arb)
    assert res_arb.ftap_arbitrage_free is False
    assert res_arb.certified_worst_case_surplus_usd == pytest.approx(0.25, abs=1e-6)
    assert len(res_arb.recommended_legs) == 6
    assert all(side == "sell_yes" for _, side, _ in res_arb.recommended_legs)

    # 3) Truncated field (`relation="at_most"`): asks sum < k must NOT fabricate long-all arb!
    spec_trunc = CardinalityEventSpec(
        event_id="truncated-top4",
        venue=VenueKind.PMUS,
        category="sports",
        title="Truncated Top 4",
        cardinality_k=4,
        relation="at_most",
        markets=mkts_clean[:5],  # asks sum = 3.79 < 4, but unlisted teams exist!
    )
    res_trunc = solve_hypersimplex_ftap(spec_trunc)
    assert res_trunc.ftap_arbitrage_free is True
    assert res_trunc.certified_worst_case_surplus_usd == 0.0


# --------------------------------------------------------------------------- #
# 3. Cross-Venue Clash, OPRA Envelope, External Novel Signals, Funded VoI & ATMS Cache
# --------------------------------------------------------------------------- #


def _build_stage2_universe(*, rule_version: str = "v1") -> UniversalSnapshot:
    doc_ewc = RulebookDocument(
        doc_id="pmus_EWC",
        source_kind="pmus_product_terms_pdf",
        uri="https://www.polymarketexchange.com/files/product-terms/EWC.pdf",
        title="Election Winner Contracts",
        raw_text=f"French Presidential Election Winner {rule_version}",
        content_sha256=sha256_canonical(f"ewc_{rule_version}"),
        source_agencies=("Conseil Constitutionnel", "Associated Press"),
    )
    doc_kalshi = RulebookDocument(
        doc_id="kalshi_KXFRAPRES27",
        source_kind="kalshi_cftc_rules",
        uri="kalshi://event/KXFRAPRES27",
        title="2027 French Presidential Election Winner",
        raw_text="French Presidential Election certified by Conseil Constitutionnel",
        content_sha256=sha256_canonical("kalshi_fra_v1"),
        source_agencies=("Conseil Constitutionnel", "Reuters"),
    )

    # 1. Cross-venue Politics pair with wide price gap (PMUS 0.44/0.45 vs Kalshi 0.56/0.57) & 12h close-time diff
    pm_fra = UniversalMarket(
        venue=VenueKind.PMUS,
        market_id="ewc-pres-fra-2027-marlep",
        event_id="pres-fra-2027",
        category="politics",
        title="2027 French Presidential Election Winner Marine Le Pen",
        subtitle="Marine Le Pen",
        best_bid=Fraction("0.44"),
        best_ask=Fraction("0.45"),
        bid_qty=Fraction(200),
        ask_qty=Fraction(200),
        orderbook=_ladder("0.44", "0.45"),
        close_time_ms=1_807_401_600_000,
        is_novel_listing=True,
        fee_schedule=PMUS_EMPIRICAL_FEES,
        contract_terms_url=doc_ewc.uri,
        settlement_sources=("Conseil Constitutionnel", "Associated Press"),
        rule_doc_deps=frozenset({doc_ewc.rule_dep_key}),
    )
    ka_fra = UniversalMarket(
        venue=VenueKind.KALSHI,
        market_id="KXFRAPRES27-MLEP",
        event_id="KXFRAPRES27",
        category="Elections",
        title="2027 French Presidential Election Winner Marine Le Pen",
        subtitle="Marine Le Pen",
        best_bid=Fraction("0.56"),
        best_ask=Fraction("0.57"),
        bid_qty=Fraction(200),
        ask_qty=Fraction(200),
        orderbook=_ladder("0.56", "0.57"),
        close_time_ms=1_807_444_800_000,  # 12h later -> non-zero graded clash divergence!
        fee_schedule=KALSHI_EMPIRICAL_FEES,
        contract_terms_url=doc_kalshi.uri,
        settlement_sources=("Conseil Constitutionnel", "Reuters"),
        rule_doc_deps=frozenset({doc_kalshi.rule_dep_key}),
    )

    # 2. OPRA-anchored SPY macro market trading OUTSIDE Breeden-Litzenberger no-arb envelope!
    #    OPRA says Q(SPY >= 740) in [0.22, 0.30], while prediction market bids 0.48!
    ka_spy = UniversalMarket(
        venue=VenueKind.KALSHI,
        market_id="KXINX-740",
        event_id="KXINX-DEC",
        category="Financials",
        subcategory="SPY",
        title="Will S&P 500 SPY close above 740?",
        best_bid=Fraction("0.48"),
        best_ask=Fraction("0.50"),
        bid_qty=Fraction(100),
        ask_qty=Fraction(100),
        orderbook=_ladder("0.48", "0.50"),
        numeric_threshold=Fraction(740),
        threshold_direction="above",
        fee_schedule=KALSHI_EMPIRICAL_FEES,
    )
    opra_spy = OPRACrossAssetSnapshot(
        underlying="SPY",
        expiration_date="2026-12-07",
        spot_price=Fraction(732),
        risk_free_apy=Fraction(4, 100),
        dte_days=3,
        quotes_used=50,
        es95_upper_bound_usd=Fraction(18),
        es95_upper_bound_pct=2.46,
        digital_bounds=(
            OPRADigitalBound("SPY", "2026-12-07", Fraction(735), Fraction(732), Fraction(4, 100), Fraction("0.40"), Fraction("0.48"), Fraction(730), Fraction(740), 3),
            OPRADigitalBound("SPY", "2026-12-07", Fraction(740), Fraction(732), Fraction(4, 100), Fraction("0.22"), Fraction("0.30"), Fraction(735), Fraction(745), 3),
        ),
        retrieved_at_ms=1000,
        content_sha256=sha256_canonical("spy_opra_v1"),
    )

    # 3. Violated Top-4 k-of-n qualification event (for ATMS cache + hypersimplex test)
    top4_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS,
            market_id=f"lal-top4-{i}",
            event_id="lal-2027-top4",
            category="sports",
            title=f"La Liga Team {i} Top 4",
            best_bid=Fraction(b),
            best_ask=Fraction(a),
            bid_qty=Fraction(100),
            ask_qty=Fraction(100),
            orderbook=_ladder(b, a),
            contract_terms_url=doc_ewc.uri.replace("EWC.pdf", "AQC.pdf"),
            rule_doc_deps=frozenset({doc_ewc.rule_dep_key}),
            fee_schedule=PMUS_EMPIRICAL_FEES,
        )
        for i, (b, a) in enumerate(
            [("0.92", "0.94"), ("0.88", "0.90"), ("0.82", "0.84"), ("0.76", "0.78"), ("0.65", "0.67"), ("0.45", "0.47")]
        )
    )

    # 4. External SEC EDGAR signal matching a novel Tesla/Elon corporate market
    pm_tsla = UniversalMarket(
        venue=VenueKind.PMUS,
        market_id="apdc-elonmusk-tsla-ceo-2027",
        event_id="elonmusk-tsla-ceo",
        category="finance",
        title="Elon Musk Announced Out As Tesla CEO",
        best_bid=Fraction("0.28"),
        best_ask=Fraction("0.30"),
        bid_qty=Fraction(100),
        ask_qty=Fraction(100),
        orderbook=_ladder("0.28", "0.30"),
        is_novel_listing=True,
        fee_schedule=PMUS_EMPIRICAL_FEES,
    )
    sig_sec = ExternalSignalRecord(
        signal_id="sec:TSLA:8K",
        source_family="sec_edgar",
        entity_key="TSLA",
        observed_at_ms=1000,
        content_sha256=sha256_canonical("tsla_8k"),
        payload={"ticker": "TSLA", "entity_name": "Tesla, Inc.", "form": "8-K", "description": "Elon Musk CEO corporate governance filing"},
    )

    # 5. Live 2-leg cross-category RFQ
    rfq = LiveRFQObservation(
        rfq_id="rfq-stage2-001",
        combo_symbol="crossd-pol-fin-001",
        cash_order_qty_usd=Fraction(25),
        legs=(
            LiveRFQLeg(market_id="ewc-pres-fra-2027-marlep", side="SIDE_BUY", best_bid=Fraction("0.44"), best_ask=Fraction("0.45"), bid_qty=Fraction(200), ask_qty=Fraction(200)),
            LiveRFQLeg(market_id="apdc-elonmusk-tsla-ceo-2027", side="SIDE_BUY", best_bid=Fraction("0.28"), best_ask=Fraction("0.30"), bid_qty=Fraction(200), ask_qty=Fraction(200)),
        ),
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=1000,
        observed_at_ms=1001,
    )

    return UniversalSnapshot(
        snapshot_id=f"stage2_snap_{rule_version}",
        captured_at_ms=1001,
        events=(
            UniversalEvent(venue=VenueKind.PMUS, event_id="pres-fra-2027", category="politics", title="2027 French Presidential Election Winner", markets=(pm_fra,), is_novel_listing=True, rule_doc_deps=frozenset({doc_ewc.rule_dep_key})),
            UniversalEvent(venue=VenueKind.KALSHI, event_id="KXFRAPRES27", category="Elections", title="2027 French Presidential Election Winner", markets=(ka_fra,), rule_doc_deps=frozenset({doc_kalshi.rule_dep_key})),
            UniversalEvent(venue=VenueKind.KALSHI, event_id="KXINX-DEC", category="Financials", title="S&P 500 SPY Close", markets=(ka_spy,)),
            UniversalEvent(venue=VenueKind.PMUS, event_id="lal-2027-top4", category="sports", title="La Liga Top 4", markets=top4_mkts, rule_doc_deps=frozenset({doc_ewc.rule_dep_key}), metadata={"cardinality_k": 4}),
            UniversalEvent(venue=VenueKind.PMUS, event_id="elonmusk-tsla-ceo", category="finance", title="Elon Musk Tesla CEO", markets=(pm_tsla,), is_novel_listing=True),
        ),
        rfqs=(rfq,),
        rulebooks={doc_ewc.uri: doc_ewc, doc_kalshi.uri: doc_kalshi},
        external_signals=(sig_sec,),
        opra_surfaces={"SPY": opra_spy},
        novel_event_ids=frozenset({"pmus:pres-fra-2027", "pmus:elonmusk-tsla-ceo"}),
        invalidated_rule_deps=(
            frozenset({f"rule:pmus_EWC:{sha256_canonical('ewc_v1')[:16]}"})
            if rule_version != "v1"
            else frozenset()
        ),
    )


def test_stage2_full_controller_discovery_clash_opra_voi_and_atms_invalidation() -> None:
    ctrl = UniversalBothSidesController()
    snap_v1 = _build_stage2_universe(rule_version="v1")

    # Pass 1: Cold cache -> discovers cross-venue Politics clash, OPRA SPY violation, SEC TSLA novel link, Top-4 hypersimplex arb, Dinkelbach quotes & live RFQ!
    s1 = ctrl.run_cycle(snap_v1, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69})
    assert len(s1.discovery.cross_venue_clashes) >= 1
    fra_clash = s1.discovery.cross_venue_clashes[0]
    assert fra_clash.graded_clash_divergence > 0.0  # Continuous clash divergence preserved (no binary collapse!)

    # Verify non-convex 4-world clash packet structure
    clash_pkt, clash_books = compile_cross_venue_clash_packet(fra_clash)
    assert len(clash_pkt.worlds) == 4
    assert clash_pkt.ambiguity.is_non_convex_family is True
    assert len(clash_pkt.ambiguity.explicit_laws) == 2
    assert len(clash_books) == 2

    # Verify OPRA SPY digital-envelope violation detected STRICTLY as non-executable valuation signal!
    opra_decs = [d for d in s1.decisions if d.strategy_family == "opra_valuation_signal"]
    assert len(opra_decs) == 1
    assert opra_decs[0].action_kind == DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
    assert opra_decs[0].diagnostics["executable_hedge"] is False
    assert opra_decs[0].research_surplus_ceiling_usd > 0.0
    assert opra_decs[0].legs == ()

    # Verify k-of-n Top-4 variable-quantity L2 sub-basket LP detected & gated on governing verification!
    # Unverified metadata MUST NOT inflate `subbasket_arb_hits` or emit `ACT_STRUCTURAL_ARB`!
    assert s1.subbasket_events_analyzed == 1
    assert s1.subbasket_arb_hits == 0
    # Zero self-grading encoder updates from heuristic divergence!
    assert s1.encoder_certificate_updates == 0
    sub_decs = [d for d in s1.decisions if d.strategy_family == "variable_qty_subbasket_lp"]
    assert len(sub_decs) == 1
    assert sub_decs[0].action_kind == DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
    assert sub_decs[0].funded_policy is not None
    assert sub_decs[0].certified_net_surplus_upfront_usd == pytest.approx(sub_decs[0].funded_policy.settlement_floor_usd, abs=1e-6)
    assert all(leg.quantity > 0.0 for leg in sub_decs[0].legs)

    # Positive completeness: once governing cardinality is explicitly verified (on a fresh controller so
    # `ctrl`'s Pass-1 -> Pass-2 ATMS cache reuse test below stays unperturbed!), certifies cleanly!
    s_ver = UniversalBothSidesController().run_cycle(snap_v1, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69}, verified_tie_rule_event_ids=frozenset({"lal-2027-top4"}))
    assert s_ver.subbasket_arb_hits == 1
    sub_ver = [d for d in s_ver.decisions if d.strategy_family == "variable_qty_subbasket_lp"][0]
    assert sub_ver.action_kind == DecisionActionKind.ACT_STRUCTURAL_ARB

    # Verify Pillar 6 Funded VoI_C <= I(S; Z) invariant across every decision!
    for d in s1.decisions:
        assert d.funded_voi_nats >= -1e-9
        assert d.funded_voi_nats <= d.funded_voi_mi_nats + 1e-6

    # Verify SEC EDGAR external signal matched the novel Tesla/Elon finance market!
    assert any(scope.originating_listing is not None and any(s.source_family == "sec_edgar" for s in scope.sources)
               for scope in s1.discovery.external_scopes)

    # Verify Covered-Liability RFQ plan & price-driven disagreement queries evaluated!
    assert len(s1.covered_rfq_plans) >= 1
    assert any(d.strategy_family == "covered_liability_rfq" for d in s1.decisions)

    # Pass 2: Identical snapshot -> exact 3-axis ATMS cache hit!
    s2 = ctrl.run_cycle(snap_v1, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69})
    assert s2.atms_cache_hits > s1.atms_cache_hits
    assert any(d.from_atms_cache for d in s2.decisions if d.strategy_family == "variable_qty_subbasket_lp")

    # Pass 3: Rulebook PDF SHA-256 amended -> surgical ATMS invalidation triggers cleanly!
    snap_v2 = _build_stage2_universe(rule_version="v2")
    s3 = ctrl.run_cycle(snap_v2, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69})
    assert s3.atms_cache_invalidations >= 1
    assert s3.discovery.atms_invalidated_entries >= 1
    assert all(not d.from_atms_cache for d in s3.decisions if d.strategy_family == "variable_qty_subbasket_lp")


def test_stage2_live_microstructure_and_entity_regressions() -> None:
    """Regression suite for 4 real live-data catches from Stage 2 live audit:
    1. Multi-team `nba-2027-04-11-wintotals` (`-atl`, `-bos`, `-chi`) MUST NOT become `PMUS_DIR`.
    2. PMUS `subcategory='COIN'` on Bitcoin markets MUST link to `IBIT` OPRA, NEVER `COIN` stock OPRA.
    3. Cross-venue pairs > 90 days apart (e.g. 2027 vs 2036 Fed Funds) MUST be rejected by horizon guard.
    4. Unverified PMUS top-of-book (`has_l2=False`, risking 0.15-share dust!) MUST emit
       `ACQUIRE_EXTERNAL_SIGNAL` (`fetch_full_l2_depth`) rather than `ACT_STRUCTURAL_ARB`.
    """
    from semarb.universe.ingestor import _infer_pmus_event_structure

    # 1. Zero slug-tail / display-sort `line` proxying: untyped `line` events MUST stay `""`!
    raw_nba = [
        {"slug": "aachc-nba-2027-04-11-wintotals-atl", "line": 43},
        {"slug": "aachc-nba-2027-04-11-wintotals-bos", "line": 51},
        {"slug": "aachc-nba-2027-04-11-wintotals-chi", "line": 28},
    ]
    is_me, crt = _infer_pmus_event_structure({}, raw_nba)
    assert is_me is False and crt == ""
    raw_cfc = [
        {"slug": "aachc-epl-pts-2027-05-30-cfc-60pts", "line": 100},
        {"slug": "aachc-epl-pts-2027-05-30-cfc-65pts", "line": 200},
    ]
    _, crt_cfc = _infer_pmus_event_structure({}, raw_cfc)
    assert crt_cfc == ""
    # Genuine typed `assetPriceTerms` monotone thresholds on identical fixing DO classify as `PMUS_DIR`!
    raw_typed_btc = [
        {"slug": "cpc-btc-above-50k", "assetPriceTerms": {"marketType": "ASSET_PRICE_MARKET_TYPE_ABOVE_BELOW", "indexSymbol": "BRTI", "asset": {"symbol": "btc"}, "windowEnd": "2026-12-05T22:00:00Z", "strike": {"value": "50000"}}},
        {"slug": "cpc-btc-above-55k", "assetPriceTerms": {"marketType": "ASSET_PRICE_MARKET_TYPE_ABOVE_BELOW", "indexSymbol": "BRTI", "asset": {"symbol": "btc"}, "windowEnd": "2026-12-05T22:00:00Z", "strike": {"value": "55000"}}},
    ]
    is_me_t, crt_t = _infer_pmus_event_structure({}, raw_typed_btc)
    assert is_me_t is False and crt_t == "PMUS_DIR"

    # 2. BTC market with PMUS subcategory="COIN" matches IBIT, NOT COIN stock!
    btc_m = UniversalMarket(
        venue=VenueKind.PMUS, market_id="cpc-btc-100k", event_id="btc-yr", category="crypto",
        subcategory="COIN", title="Bitcoin above $100,000", best_bid=Fraction("0.20"), best_ask=Fraction("0.22"),
        orderbook=_ladder("0.20", "0.22"),
    )
    surf_coin = OPRACrossAssetSnapshot("COIN", "2026-12-11", Fraction(95), Fraction(4, 100), 7, 50, Fraction(25), 26.0, (), 1000, "h_coin")
    surf_ibit = OPRACrossAssetSnapshot("IBIT", "2026-12-07", Fraction(29), Fraction(4, 100), 3, 50, Fraction(8), 28.0, (), 1000, "h_ibit")
    snap_opra = UniversalSnapshot(
        snapshot_id="reg_opra", captured_at_ms=1000,
        events=(UniversalEvent(venue=VenueKind.PMUS, event_id="btc-yr", category="crypto", title="Bitcoin Price 2026", markets=(btc_m,)),),
        opra_surfaces={"COIN": surf_coin, "IBIT": surf_ibit},
    )
    links = UniversalLatentWorldModel().discover_opra_links(snap_opra)
    assert len(links) == 1 and links[0].underlying == "IBIT"

    # 3. 9-year horizon gap (2027 vs 2036 Fed Funds) rejected by cross-venue horizon guard!
    pm_27 = UniversalMarket(venue=VenueKind.PMUS, market_id="fed-2027", event_id="fed27", category="macro", title="Fed Funds Rate end of 2027", best_bid=Fraction("0.40"), best_ask=Fraction("0.42"), orderbook=_ladder("0.40", "0.42"), close_time_ms=1_830_297_600_000)
    ka_36 = UniversalMarket(venue=VenueKind.KALSHI, market_id="KXFED-2036", event_id="kxfed36", category="Economics", title="Fed Funds Rate end of 2036", best_bid=Fraction("0.43"), best_ask=Fraction("0.45"), orderbook=_ladder("0.43", "0.45"), close_time_ms=2_114_380_800_000)
    snap_gap = UniversalSnapshot(
        snapshot_id="reg_gap", captured_at_ms=1000,
        events=(
            UniversalEvent(venue=VenueKind.PMUS, event_id="fed27", category="macro", title="Fed Funds Rate", markets=(pm_27,)),
            UniversalEvent(venue=VenueKind.KALSHI, event_id="kxfed36", category="Economics", title="Fed Funds Rate", markets=(ka_36,)),
        ),
    )
    assert UniversalLatentWorldModel().discover_cross_venue_clashes(snap_gap) == []

    # 4. Unverified PMUS top-of-book (`has_l2=False`) routes to `ACQUIRE_EXTERNAL_SIGNAL`, NOT `ACT_STRUCTURAL_ARB`!
    dust_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS, market_id=f"dust-{i}", event_id="lal-dust-top4", category="sports",
            title=f"Team {i}", best_bid=Fraction(b), best_ask=Fraction(a), orderbook=_ladder(b, a),
            contract_terms_url="https://www.polymarketexchange.com/files/product-terms/AQC.pdf",
            fee_schedule=PMUS_EMPIRICAL_FEES, metadata={"has_l2": False},
        )
        for i, (b, a) in enumerate([("0.98", "0.99"), ("0.98", "0.99"), ("0.97", "0.98"), ("0.76", "0.77"), ("0.60", "0.61"), ("0.45", "0.46")])
    )
    snap_dust = UniversalSnapshot(
        snapshot_id="reg_dust", captured_at_ms=1000,
        events=(UniversalEvent(venue=VenueKind.PMUS, event_id="lal-dust-top4", category="sports", title="La Liga Top 4", markets=dust_mkts, metadata={"cardinality_k": 4}),),
    )
    res_dust = UniversalBothSidesController().run_cycle(snap_dust, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69})
    k_dec = next(d for d in res_dust.decisions if d.strategy_family == "variable_qty_subbasket_lp")
    assert k_dec.action_kind == DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
    assert k_dec.recommended_signal_query == "fetch_full_l2_depth:pmus:lal-dust-top4"

    # 5. Ungrounded TSLA -> TIME Person of the Year collision MUST be rejected by OPRA financial gate!
    poty_m = UniversalMarket(
        venue=VenueKind.PMUS, market_id="cult-time-poty-elon", event_id="time-poty-2026",
        category="culture", title="Will Elon Musk be TIME Person of the Year 2026?",
        best_bid=Fraction("0.15"), best_ask=Fraction("0.18"), orderbook=_ladder("0.15", "0.18"),
    )
    surf_tsla = OPRACrossAssetSnapshot("TSLA", "2026-12-18", Fraction(350), Fraction(4, 100), 14, 50, Fraction(25), 55.0, (), 1000, "h_tsla")
    snap_poty = UniversalSnapshot(
        snapshot_id="reg_poty", captured_at_ms=1000,
        events=(UniversalEvent(venue=VenueKind.PMUS, event_id="time-poty-2026", category="culture", title="TIME Person of the Year", markets=(poty_m,)),),
        opra_surfaces={"TSLA": surf_tsla},
    )
    assert UniversalLatentWorldModel().discover_opra_links(snap_poty) == []

    # 6. Heuristic self-grading encoder updates MUST raise ValueError; only formal_verifier / s1_rulebook / realized_settlement allowed!
    wm = UniversalLatentWorldModel()
    z_a = wm.encoder.encode_market(poty_m)
    with pytest.raises(ValueError, match="Self-grading blocked"):
        wm.encoder.update_from_certificate_feedback(z_a, z_a, is_verified_relation=True, certificate_source="heuristic_self_grade")
    assert wm.encoder.updates_applied == 0
    wm.encoder.update_from_certificate_feedback(z_a, z_a, is_verified_relation=True, certificate_source="formal_verifier")
    assert wm.encoder.updates_applied == 1

    # 7. Canonical open-world cardinality source separation:
    #    Unverified PMUS `mutually_exclusive` stays `unverified_mutually_exclusive` with open-world upper bound `len(quoted)`,
    #    while Kalshi exchange-enforced `MECNET` certifies `exchange_mutually_exclusive` with `(1,)`!
    from semarb.latent.cardinality_clash import infer_legal_cardinality_k

    pol_me_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS, market_id=f"fra-cand-{i}", event_id="pres-fra-me-2027",
            category="politics", title=f"Candidate {i}", best_bid=Fraction("0.40"), best_ask=Fraction("0.42"),
            orderbook=_ladder("0.40", "0.42"), fee_schedule=PMUS_EMPIRICAL_FEES,
        )
        for i in range(4)
    )
    ev_pol_me = UniversalEvent(
        venue=VenueKind.PMUS, event_id="pres-fra-me-2027", category="politics",
        title="2027 French Presidential Election", markets=pol_me_mkts, mutually_exclusive=True,
    )
    spec_pol = infer_legal_cardinality_k(ev_pol_me)
    assert spec_pol is not None and spec_pol.cardinality_k == 1
    assert spec_pol.cardinality_source == "unverified_mutually_exclusive"
    assert spec_pol.admissible_k_bounds == (1, 4)

    kalshi_me_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.KALSHI, market_id=f"K-FRA-{i}", event_id="KXFRA-27",
            category="Elections", title=f"Candidate {i}", best_bid=Fraction("0.40"), best_ask=Fraction("0.42"),
            orderbook=_ladder("0.40", "0.42"), fee_schedule=KALSHI_EMPIRICAL_FEES,
        )
        for i in range(4)
    )
    ev_k_me = UniversalEvent(
        venue=VenueKind.KALSHI, event_id="KXFRA-27", category="Elections",
        title="2027 French Presidential Election", markets=kalshi_me_mkts,
        mutually_exclusive=True, collateral_return_type="MECNET",
    )
    spec_k = infer_legal_cardinality_k(ev_k_me)
    assert spec_k is not None and spec_k.cardinality_k == 1
    assert spec_k.cardinality_source == "exchange_mutually_exclusive"
    assert spec_k.admissible_k_bounds == (1,)

