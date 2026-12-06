"""Milestone M1 Real-Tape Soundness, Positive Completeness & Data-Floor CI Gate.

Anti-Red-Queen verification discipline (`AGENTS.md`):
- Runs the FULL live decision & execution chain
  (`UniversalSnapshot -> UniversalSeamCompiler -> UniversalLatentWorldModel ->
    UniversalBothSidesController -> UniversalExecutionEngine`)
  directly over **real recorded exchange snapshots** (`tests/fixtures/real_tape_m1_snapshot.json`,
  extracted verbatim from `data/tapes/universal_shadow_24h.sqlite`, plus the full local DB when present).
- Pairs every soundness assertion (`0` fake arbs on real 5-to-10-winner Oscar/Globe `TAC.pdf`
  nominees, cumulative `nomcount` ladders, multi-winner `TPOYC.pdf`, unverified `TEC.pdf`, and
  false-positive `PMUS_TIME_LADDER` Senate races) with positive completeness assertions (Kalshi
  exchange-enforced `MECNET`, PMUS typed pairwise-disjoint `assetPriceTerms` ranges, explicitly
  verified governing events, and pre-existing-inventory covered RFQs still certify & execute cleanly).
- Guards against regression into pattern proxying (zero hardcoded PDF whitelists, zero English-
  substring legal classifiers, zero slug-tail digit heuristics, zero `endDate`-count time ladders).
- Verifies all 3 P0 mechanical live-data completeness fixes (Cloudflare 429 exponential backoff,
  uncached-first PDF caching, and persistent `combo_symbols` + `GET /v1/rfqs?symbol=...` resolution).
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sqlite3
from typing import Any

import httpx
import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.coverable_policy import (
    CalibrationKind,
    ConcreteOrderLeg,
    FundedPolicy,
    InventoryLot,
    PartialFillContingency,
    price_covered_rfq_two_sided,
    signed_parent_residual_bounds,
)
from semarb.latent.cardinality_clash import infer_legal_cardinality_k
from semarb.latent.controller import DecisionActionKind, UniversalBothSidesController
from semarb.latent.world_model import UniversalLatentWorldModel
from semarb.live.auth import CredentialBundle
from semarb.live.feeds import PMUSPrivateRFQStream
from semarb.live.universal_executor import ExecutionMode, UniversalExecutionEngine
from semarb.universe.ingestor import (
    UniversalMarketIngestor,
    _infer_pmus_event_structure,
    _parse_pmus_numeric_threshold,
    _verify_pmus_typed_disjoint_ranges,
)
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    PMUS_EMPIRICAL_FEES,
    LiveRFQLeg,
    LiveRFQObservation,
    PublicRFQTradePrint,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    is_event_cardinality_certified,
)
from semarb.universe.rulebooks import (
    PMUS_TERMS_PARSER_VERSION,
    PMUSProductTermsRegistry,
    parse_pmus_product_terms_text,
)
from semarb.universe.settlement_bindings import (
    SettlementBound,
    listing_fingerprint,
    load_settlement_bounds,
)
from semarb.universe.shadow_runner import UniversalShadowTapeStore


FIXTURE_PATH = Path(__file__).parent / "fixtures" / "real_tape_m1_snapshot.json"
LOCAL_TAPE_DB = Path("data/tapes/universal_shadow_24h.sqlite")


def _frac_opt(val: Any) -> Fraction | None:
    if val is None:
        return None
    f = float(val)
    if not (0.0 < f < 1.0):
        return None
    return Fraction(str(round(f, 6)))


def _ladder_from_row(m: dict[str, Any], *, default_qty: str = "25") -> OrderBookLadder | None:
    b = _frac_opt(m.get("bid"))
    a = _frac_opt(m.get("ask"))
    bq = Fraction(str(round(float(m.get("bid_qty") or 0.0), 4))) if m.get("bid_qty") else Fraction(default_qty)
    aq = Fraction(str(round(float(m.get("ask_qty") or 0.0), 4))) if m.get("ask_qty") else Fraction(default_qty)
    bids = (PriceLevel(b, bq),) if (b is not None and bq > 0) else ()
    asks = (PriceLevel(a, aq),) if (a is not None and aq > 0) else ()
    if not bids and not asks:
        return None
    return OrderBookLadder(bids=bids, asks=asks)


def _load_real_tape_fixture_snapshot(*, supply_synthetic_depth_if_zero: bool = True) -> UniversalSnapshot:
    raw = json.loads(FIXTURE_PATH.read_text(encoding="utf-8"))
    events: list[UniversalEvent] = []
    for ev_d in raw["events"]:
        venue = VenueKind.PMUS if ev_d["venue"] == "pmus" else VenueKind.KALSHI
        fees = PMUS_EMPIRICAL_FEES if venue is VenueKind.PMUS else KALSHI_EMPIRICAL_FEES
        step = Fraction(1, 100) if venue is VenueKind.PMUS else Fraction(1)
        mkts: list[UniversalMarket] = []
        for m_d in ev_d["markets"]:
            b = _frac_opt(m_d.get("bid"))
            a = _frac_opt(m_d.get("ask"))
            raw_bq = float(m_d.get("bid_qty") or 0.0)
            raw_aq = float(m_d.get("ask_qty") or 0.0)
            # Worst-case adversarial test: give unverified multi-winner events full L2 depth so
            # safety CANNOT hide behind `has_l2=False` — it MUST be enforced by governing certification!
            if supply_synthetic_depth_if_zero:
                ladder = _ladder_from_row(m_d, default_qty="50")
                bq = ladder.bids[0].quantity if (ladder and ladder.bids) else Fraction(0)
                aq = ladder.asks[0].quantity if (ladder and ladder.asks) else Fraction(0)
                has_l2 = ladder is not None
            else:
                bids = (PriceLevel(b, Fraction(str(round(raw_bq, 4)))),) if (b is not None and raw_bq > 0) else ()
                asks = (PriceLevel(a, Fraction(str(round(raw_aq, 4)))),) if (a is not None and raw_aq > 0) else ()
                ladder = OrderBookLadder(bids=bids, asks=asks) if (bids or asks) else None
                bq = bids[0].quantity if bids else Fraction(0)
                aq = asks[0].quantity if asks else Fraction(0)
                has_l2 = raw_bq > 0 or raw_aq > 0
            mkts.append(
                UniversalMarket(
                    venue=venue,
                    market_id=m_d["market_id"],
                    event_id=ev_d["event_id"],
                    category=ev_d["category"],
                    title=m_d["market_id"],
                    executable=True,
                    clearing_structure=m_d["clearing_structure"],
                    best_bid=b,
                    best_ask=a,
                    bid_qty=bq,
                    ask_qty=aq,
                    orderbook=ladder,
                    close_time_ms=m_d.get("close_time_ms"),
                    fee_schedule=fees,
                    contract_terms_url=m_d.get("terms_url") or "",
                    min_trade_qty=step,
                    metadata={"has_l2": has_l2},
                )
            )
        events.append(
            UniversalEvent(
                venue=venue,
                event_id=ev_d["event_id"],
                category=ev_d["category"],
                title=ev_d["title"],
                markets=tuple(mkts),
                # Deliberately preserve the PRE-M1 tape's stale `mutually_exclusive=True` / `PMUS_ME`
                # flags to prove compiler + controller + world_model are safe EVEN on legacy rows!
                mutually_exclusive=bool(ev_d["mutually_exclusive"]),
                collateral_return_type=str(ev_d["collateral_return_type"] or ""),
            )
        )

    rfqs: list[LiveRFQObservation] = []
    for r_d in raw["rfqs"]:
        legs = tuple(
            LiveRFQLeg(
                market_id=str(l["symbol"]),
                side=str(l.get("side") or "SIDE_BUY"),
                best_bid=Fraction("0.48"),
                best_ask=Fraction("0.50"),
                bid_qty=Fraction(100),
                ask_qty=Fraction(100),
            )
            for l in r_d["legs"]
        )
        rfqs.append(
            LiveRFQObservation(
                rfq_id=r_d["rfq_id"],
                combo_symbol=r_d["combo_symbol"],
                cash_order_qty_usd=Fraction(str(r_d["cash_order_qty"])) if r_d.get("cash_order_qty") is not None else None,
                order_qty_contracts=Fraction(str(r_d["order_qty_contracts"])) if r_d.get("order_qty_contracts") is not None else None,
                legs=legs,
                status="RFQ_STATUS_OPEN",
                tick_size=Fraction(1, 10_000),
                existing_quote_count=0,
                best_existing_quote=None,
                created_at_ms=raw["captured_at_ms"] - 10_000,
                observed_at_ms=raw["captured_at_ms"],
                quote_visibility=str(r_d.get("quote_visibility") or "private_to_requester"),
            )
        )

    trades = tuple(
        PublicRFQTradePrint(
            trade_id=t["trade_id"],
            combo_symbol=t["combo_symbol"],
            price=Fraction(str(t["price"])),
            qty_decimal=Fraction(str(t["qty_decimal"])),
            aggressor_side=str(t["aggressor_side"]),
            executed_at_ms=int(t["executed_at_ms"]),
            matched_legs=tuple((str(l["symbol"]), str(l.get("side") or "SIDE_BUY")) for l in t.get("matched_legs") or []),
        )
        for t in raw["rfq_trades"]
    )
    return UniversalSnapshot(
        snapshot_id=f"ci_real_tape:{raw['source_snapshot_id']}",
        captured_at_ms=int(raw["captured_at_ms"]),
        events=tuple(events),
        rfqs=tuple(rfqs),
        rfq_trades=trades,
    )


def test_real_tape_zero_fake_arbs_across_me_cluster_subbasket_world_model_and_executor() -> None:
    """Real recorded Oscar/Globe `TAC.pdf` nominees (`sum_bid = 4.98..10.45`), cumulative `nomcount`,
    multi-winner `TPOYC.pdf` (`sum_bid = 2.66`), and unverified `TEC.pdf` MUST produce ZERO fake
    `ACT_STRUCTURAL_ARB`s, ZERO `SETTLEMENT_FLOOR_CERTIFIED` policies, ZERO false `CardinalityBound`s,
    and ZERO executed paper lots — EVEN when fed with full L2 depth and stale pre-M1 `mutually_exclusive=True`!
    """
    snap = _load_real_tape_fixture_snapshot(supply_synthetic_depth_if_zero=True)
    unverified_pmus_ids = {
        "oscars-nom-2027-01-31-bestpic",
        "oscars-nom-bstdir-2027-01-21",
        "globes-nom-picdra-2026-12-07",
        "oscars-nomcount-odysse-2027-01-21",
        "2026",
        "nhl-westconf-2027-05-19-w",
    }

    # 1) Canonical certification gate MUST reject every unverified PMUS event
    for ev in snap.events:
        if ev.event_id in unverified_pmus_ids:
            cert, src = is_event_cardinality_certified(ev)
            assert cert is False, f"{ev.event_id} must NOT be certified ({src})"
            spec = infer_legal_cardinality_k(ev)
            assert spec is not None
            assert spec.cardinality_source == "unverified_mutually_exclusive"
            # Open-world: upper bound must be `len(quoted)`, NEVER fabricated `k + 1 = 2`!
            assert max(spec.admissible_k_bounds) == len(spec.markets)

    # 2) EntailmentCoverGraph MUST emit ZERO CardinalityBounds for unverified PMUS events
    wm = UniversalLatentWorldModel()
    graph = wm.build_universe_entailment_graph(snap)
    for cb in graph.cardinality_bounds:
        assert cb.event_id not in unverified_pmus_ids, f"False CardinalityBound on {cb.event_id}!"

    # 3) Full Controller (`me_cluster` + `variable_qty_subbasket_lp` + coupled sequence allocator)
    ctrl = UniversalBothSidesController()
    summary = ctrl.run_cycle(snap, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69})

    for d in summary.decisions:
        is_target_unverified = any(eid in d.decision_id for eid in unverified_pmus_ids)
        if is_target_unverified:
            assert d.action_kind is not DecisionActionKind.ACT_STRUCTURAL_ARB, (
                f"FAKE ARB LEAK on {d.decision_id} ({d.strategy_family}): {d.action_kind} floor={d.certified_net_surplus_upfront_usd}"
            )
            if d.funded_policy is not None:
                assert d.funded_policy.calibration_kind is not CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED
                assert d.funded_policy.executable_ready is False
            assert d.action_kind is DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
            assert (d.recommended_signal_query or "").startswith("verify_governing_cardinality:")

    # 4) Full Stage 3 Executor MUST execute ZERO paper lots on any unverified PMUS event!
    eng = UniversalExecutionEngine(
        creds=None,
        execution_mode=ExecutionMode.PAPER_ONLY,
        starting_pmus_cash_usd=155.45,
        starting_kalshi_cash_usd=22.69,
    )
    receipts = eng.process_controller_cycle(summary, dry_run=True)
    for rec in receipts:
        for eid in unverified_pmus_ids:
            assert eid not in rec.decision_id, f"Executor fired on unverified {eid}: {rec}"
    assert eng.scoreboard.open_locked_floor_pnl_usd == pytest.approx(0.0, abs=1e-6)


def test_real_tape_positive_completeness_verified_kalshi_mecnet_typed_ranges_and_covered_rfq() -> None:
    """Positive completeness gate (anti-no-op check): verified Kalshi `MECNET`, PMUS typed disjoint
    `assetPriceTerms` ranges, explicitly verified events, and owned-inventory covered real RFQs
    MUST still certify as `ACT_STRUCTURAL_ARB` / `QUOTE_LIVE_RFQ` and execute cleanly!
    """
    # 1) Real Kalshi `MECNET` event with genuinely profitable bid overround -> certifies on BOTH subbasket & me_cluster!
    k_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.KALSHI,
            market_id=f"KXMLSWEST-26-T{i}",
            event_id="KXMLSWEST-26",
            category="Sports",
            title=f"Team {i}",
            executable=True,
            clearing_structure="mutually_exclusive",
            best_bid=Fraction("0.34"),
            best_ask=Fraction("0.36"),
            bid_qty=Fraction(20),
            ask_qty=Fraction(20),
            orderbook=OrderBookLadder(
                bids=(PriceLevel(Fraction("0.34"), Fraction(20)),),
                asks=(PriceLevel(Fraction("0.36"), Fraction(20)),),
            ),
            fee_schedule=KALSHI_EMPIRICAL_FEES,
            min_trade_qty=Fraction(1),
            metadata={"has_l2": True},
        )
        for i in range(4)
    )
    ev_kalshi = UniversalEvent(
        venue=VenueKind.KALSHI,
        event_id="KXMLSWEST-26",
        category="Sports",
        title="MLS Western Conference Champion",
        markets=k_mkts,
        mutually_exclusive=True,
        collateral_return_type="MECNET",
    )

    # 2) PMUS typed pairwise strictly disjoint `assetPriceTerms` ranges -> mathematically certified `PMUS_ME`!
    raw_disjoint_ranges = [
        {
            "slug": "cpc-btc-range-below-50k",
            "assetPriceTerms": {
                "marketType": "ASSET_PRICE_MARKET_TYPE_RANGE",
                "indexSymbol": "BRTI",
                "asset": {"symbol": "btc"},
                "windowEnd": "2026-12-05T22:00:00Z",
                "rangeLower": None,
                "rangeUpper": {"value": "49999.99"},
                "rangeKind": "ASSET_PRICE_RANGE_KIND_BELOW",
            },
        },
        {
            "slug": "cpc-btc-range-50k-60k",
            "assetPriceTerms": {
                "marketType": "ASSET_PRICE_MARKET_TYPE_RANGE",
                "indexSymbol": "BRTI",
                "asset": {"symbol": "btc"},
                "windowEnd": "2026-12-05T22:00:00Z",
                "rangeLower": {"value": "50000.00"},
                "rangeUpper": {"value": "59999.99"},
                "rangeKind": "ASSET_PRICE_RANGE_KIND_INTERIOR",
            },
        },
        {
            "slug": "cpc-btc-range-above-60k",
            "assetPriceTerms": {
                "marketType": "ASSET_PRICE_MARKET_TYPE_RANGE",
                "indexSymbol": "BRTI",
                "asset": {"symbol": "btc"},
                "windowEnd": "2026-12-05T22:00:00Z",
                "rangeLower": {"value": "60000.00"},
                "rangeUpper": None,
                "rangeKind": "ASSET_PRICE_RANGE_KIND_ABOVE",
            },
        },
    ]
    assert _verify_pmus_typed_disjoint_ranges(raw_disjoint_ranges) is True
    is_me_r, crt_r = _infer_pmus_event_structure({}, raw_disjoint_ranges)
    assert is_me_r is True and crt_r == "PMUS_ME"

    pm_range_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS,
            market_id=rm["slug"],
            event_id="btc-range-verified",
            category="crypto",
            title=rm["slug"],
            executable=True,
            clearing_structure="mutually_exclusive",
            best_bid=Fraction("0.42"),
            best_ask=Fraction("0.44"),
            bid_qty=Fraction(30),
            ask_qty=Fraction(30),
            orderbook=OrderBookLadder(
                bids=(PriceLevel(Fraction("0.42"), Fraction(30)),),
                asks=(PriceLevel(Fraction("0.44"), Fraction(30)),),
            ),
            fee_schedule=PMUS_EMPIRICAL_FEES,
            min_trade_qty=Fraction(1, 100),
            metadata={"has_l2": True},
        )
        for rm in raw_disjoint_ranges
    )
    ev_pm_range = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="btc-range-verified",
        category="crypto",
        title="BTC Typed Disjoint Ranges",
        markets=pm_range_mkts,
        mutually_exclusive=True,
        collateral_return_type="PMUS_ME",
        metadata={"typed_disjoint_ranges_verified": True, "cardinality_verified": True, "cardinality_k": 1},
    )

    # 3) Real RFQ from frozen fixture backed by pre-existing owned single-leg inventory!
    fixture_snap = _load_real_tape_fixture_snapshot(supply_synthetic_depth_if_zero=True)
    real_rfq = fixture_snap.rfqs[0]
    cover_leg = real_rfq.legs[0]
    owned = [
        InventoryLot(
            venue=VenueKind.PMUS,
            instrument_id=cover_leg.market_id,
            net_qty=Fraction(50) if cover_leg.side == "SIDE_BUY" else Fraction(-50),
            avg_entry_price=Fraction("0.35"),
            lot_id="lot-real-rfq-cover",
            acquired_at_ms=fixture_snap.captured_at_ms - 600_000,
        )
    ]

    snap_pos = UniversalSnapshot(
        snapshot_id="ci_positive_completeness",
        captured_at_ms=fixture_snap.captured_at_ms,
        events=(ev_kalshi, ev_pm_range),
        rfqs=(real_rfq,),
    )
    ctrl = UniversalBothSidesController()
    summary = ctrl.run_cycle(
        snap_pos,
        owned_inventory=owned,
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
    )

    assert summary.subbasket_arb_hits == 2
    sub_arbs = {d.decision_id for d in summary.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB and d.strategy_family == "variable_qty_subbasket_lp"}
    assert "subbasket:kalshi:KXMLSWEST-26" in sub_arbs
    assert "subbasket:pmus:btc-range-verified" in sub_arbs
    me_arbs = {d.decision_id for d in summary.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB and d.strategy_family == "me_cluster"}
    assert "me:kalshi:KXMLSWEST-26" in me_arbs
    assert "me:pmus:btc-range-verified" in me_arbs
    checked = next(d for d in summary.decisions if d.decision_id == "me:kalshi:KXMLSWEST-26")
    assert checked.verified_bracket is not None
    assert checked.verified_bracket.snapshot_id == snap_pos.snapshot_id
    assert checked.verified_bracket.bracket.lower_bound > 0
    assert len(checked.verified_bracket.instruments) == 4
    telemetry = checked.verified_bracket
    assert telemetry.proposal_seconds > 0 and telemetry.verification_seconds > 0
    assert (telemetry.exact_refinement_seconds > 0) == telemetry.exact_refinement
    assert telemetry.total_seconds >= (
        telemetry.proposal_seconds + telemetry.exact_refinement_seconds + telemetry.verification_seconds
    )
    warm = ctrl.run_cycle(snap_pos, owned_inventory=owned, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69})
    cached = next(d.verified_bracket for d in warm.decisions if d.decision_id == checked.decision_id)
    assert cached is not None and cached.cache_lookup_seconds is not None
    assert cached.snapshot_id == telemetry.snapshot_id and cached.total_seconds == telemetry.total_seconds
    assert checked.funded_policy.diagnostics["position_source"] == "verified_bracket"
    assert sum(leg.buying_power_usd for leg in checked.funded_policy.order_legs) <= Fraction("22.69")
    assert checked.funded_policy.partial_fill_plan.prefix_acquired_payouts_by_world
    with_engine = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY)
    try:
        ordering = with_engine._cold_start_execution_order(checked.funded_policy)
        assert sorted(ordering.leg_indices) == list(range(len(checked.funded_policy.order_legs)))
        assert ordering.worst_incomplete_loss_usd >= 0
    finally:
        with_engine.close()
    rfq_quotes = [d for d in summary.decisions if d.action_kind is DecisionActionKind.QUOTE_LIVE_RFQ]
    assert len(rfq_quotes) == 1
    assert rfq_quotes[0].funded_policy is not None and rfq_quotes[0].funded_policy.executable_ready is True


def test_m1_zero_pattern_proxies_static_and_behavioral_gate() -> None:
    """Enforce zero hardcoded PDF whitelists, zero English-substring legal classification,
    zero slug-tail digit heuristics, zero `endDate`-count time ladders, and strict range disjointness.
    """
    # 1) Static guard: hardcoded PDF whitelist MUST NOT exist anywhere in `semarb/`
    ingestor_src = Path("semarb/universe/ingestor.py").read_text(encoding="utf-8")
    assert "_PMUS_MUTUALLY_EXCLUSIVE_TERMS_CODES" not in ingestor_src
    assert "slug.rsplit(" not in ingestor_src

    # 2) Zero English-substring legal classification in `rulebooks.py`
    for sample_txt in (
        "TITLE AWARD CONTRACTS (TAC)\nProduct Name: Will {participant} attain {result}?\nMutually exclusive. Only one single winner. Multiple participants dead heat tiebreak.",
        "TIME PERSON OF THE YEAR CONTRACTS (TPOYC)\nProduct Name: Person of the Year\nUnderlying\nThe official TIME Person of the Year.",
        "ELECTION WINNER CONTRACTS (EWC)\nProduct Name: Election Winner\nSettlement Criteria\nOnly one candidate wins.",
    ):
        _, secs, _ = parse_pmus_product_terms_text(sample_txt)
        for forbidden in (
            "cardinality_k",
            "is_mutually_exclusive_single_winner",
            "has_tie_clause",
            "has_tiebreak_rule",
            "is_parameterized_rank_template",
        ):
            assert forbidden not in secs

    # 3) Zero PDF whitelist classification in `_infer_pmus_event_structure`
    for pdf in ("TAC.pdf", "TPOYC.pdf", "EWC.pdf", "TEC.pdf", "AIMRC.pdf"):
        raw = [
            {"slug": f"m-{i}", "contractTermsUrl": f"https://www.polymarketexchange.com/files/product-terms/{pdf}"}
            for i in range(4)
        ]
        assert _infer_pmus_event_structure({}, raw) == (False, "")

    # 4) Zero `endDate`-count `PMUS_TIME_LADDER` proxy (`usseclose-2026-11-03` Ohio vs Mississippi!)
    raw_senate_close = [
        {"slug": "cmovcuss-usseclose-2026-11-03-oh", "endDate": "2027-01-01T00:00:00Z"},
        {"slug": "cmovcuss-usseclose-2026-11-03-ms", "endDate": "2027-01-18T00:00:00Z"},
    ]
    assert _infer_pmus_event_structure({}, raw_senate_close) == (False, "")

    # 5) Zero untyped `line` / mixed `sportsMarketType` proxy (`cs2-org-fruju-2026-09-24`!)
    raw_mixed_line = [
        {"slug": "asc-cs2-org-fruju-2026-09-24-hcap-neg-1pt5", "line": -1.5, "sportsMarketType": "esports_series_map_handicap"},
        {"slug": "asc-cs2-org-fruju-2026-09-24-m1rh-neg-3pt5", "line": -3.5, "sportsMarketType": "esports_map_rounds_handicap_1"},
    ]
    assert _infer_pmus_event_structure({}, raw_mixed_line) == (False, "")
    assert _parse_pmus_numeric_threshold(raw_mixed_line[0]) == (None, "")

    # 6) Overlapping or boundary-touching `assetPriceTerms` ranges MUST fail closed!
    overlapping = [
        {"slug": "r1", "assetPriceTerms": {"marketType": "ASSET_PRICE_MARKET_TYPE_RANGE", "indexSymbol": "BRTI", "asset": {"symbol": "btc"}, "windowEnd": "2026-12-05T22:00:00Z", "rangeLower": {"value": "100"}, "rangeUpper": {"value": "110"}}},
        {"slug": "r2", "assetPriceTerms": {"marketType": "ASSET_PRICE_MARKET_TYPE_RANGE", "indexSymbol": "BRTI", "asset": {"symbol": "btc"}, "windowEnd": "2026-12-05T22:00:00Z", "rangeLower": {"value": "110"}, "rangeUpper": {"value": "120"}}},
    ]
    assert _verify_pmus_typed_disjoint_ranges(overlapping) is False
    assert _infer_pmus_event_structure({}, overlapping) == (False, "")


def test_m1_data_completeness_429_backoff_uncached_first_pdfs_and_combo_symbol_resolution(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    """Verify the 100x uncapped live data floor cleanly offline:
    1. Cloudflare 429 exponential backoff + `retry_after` parsing completes `/v1/rfqs` pagination.
    2. Uncached-first PDF loading reads 100% of disk-cached PDFs and fetches uncached URLs (uncapped default).
    3. Closed-interval paginated `/v1/rfqs/trades` captures 100% of unique trade IDs (`public_trade_window_complete=True`),
       advances the overlap anchor, and `attach_trade_terms` resolves BOTH `crossd-*` combos via `GET /v1/combos?symbol=`
       AND straight binary trades via `GET /v1/market/slug/{sym}` with ZERO cap, backfilling SQLite `rfq_trades`.
    4. `PMUSPrivateRFQStream._ingest_message` handles `rfqCreated`, `rfqClosed`, `rfqTrade`, and `quoteAccepted`.
    """
    sleeps: list[float] = []
    monkeypatch.setattr("semarb.universe.ingestor.time.sleep", lambda s: sleeps.append(float(s)))

    rfq_page2_calls = {"n": 0}
    pdf_http_fetches: list[str] = []

    def handler(request: httpx.Request) -> httpx.Response:
        url = str(request.url)
        if "/v1/rfqs/trades" in url:
            if "cursor=tp2" in url:
                return httpx.Response(
                    200,
                    json={
                        "trades": [
                            {
                                "tradeId": "tr-straight-2",
                                "symbol": "straight-yesno-slug",
                                "price": "0.52",
                                "qtyDecimal": "8.0",
                                "aggressorSide": "SIDE_BUY",
                                "executedTime": "2026-12-05T02:11:00Z",
                            }
                        ]
                    },
                )
            return httpx.Response(
                200,
                json={
                    "trades": [
                        {
                            "tradeId": "tr-unseen-1",
                            "symbol": "crossd-closed-xyz",
                            "price": "0.31",
                            "qtyDecimal": "12.5",
                            "aggressorSide": "SIDE_BUY",
                            "executedTime": "2026-12-05T02:10:00Z",
                        }
                    ],
                    "cursor": "tp2",
                },
            )
        if "/v1/combos" in url:
            if "symbol=crossd-closed-xyz" in url:
                return httpx.Response(
                    200,
                    json={
                        "combos": [
                            {
                                "id": "crossd-closed-xyz",
                                "legs": [
                                    {"symbol": "leg-alpha", "side": "SIDE_BUY"},
                                    {"symbol": "leg-beta", "side": "SIDE_SELL"},
                                ],
                            }
                        ]
                    },
                )
            return httpx.Response(200, json={"combos": []})
        if "/v1/market/slug/straight-yesno-slug" in url:
            return httpx.Response(
                200,
                json={
                    "market": {
                        "slug": "straight-yesno-slug",
                        "outcomes": '["Yes","No"]',
                        "active": True,
                        "closed": False,
                    }
                },
            )
        if "/v1/rfqs" in url:
            if "cursor=p2" in url:
                rfq_page2_calls["n"] += 1
                if rfq_page2_calls["n"] <= 2:
                    return httpx.Response(
                        429,
                        headers={"Retry-After": "1"},
                        json={"error": "rate limited", "retry_after": 1.2},
                    )
                return httpx.Response(
                    200,
                    json={
                        "rfqs": [
                            {
                                "id": "rfq-p2",
                                "symbol": "crossd-open-2",
                                "status": "RFQ_STATUS_OPEN",
                                "cashOrderQty": "15",
                                "comboLegs": [{"symbol": "leg-g", "side": "SIDE_BUY"}, {"symbol": "leg-h", "side": "SIDE_BUY"}],
                            }
                        ]
                    },
                )
            return httpx.Response(
                200,
                json={
                    "rfqs": [
                        {
                            "id": "rfq-p1",
                            "symbol": "crossd-open-1",
                            "status": "RFQ_STATUS_OPEN",
                            "cashOrderQty": "10",
                            "comboLegs": [{"symbol": "leg-a", "side": "SIDE_BUY"}, {"symbol": "leg-b", "side": "SIDE_BUY"}],
                        }
                    ],
                    "cursor": "p2",
                },
            )
        if url.endswith(".pdf"):
            pdf_http_fetches.append(url)
            return httpx.Response(200, content=b"NEW CONTRACT TERMS\nProduct Name: New Product\nUnderlying\nOfficial metric.")
        if "/events" in url:
            return httpx.Response(
                200,
                json={
                    "events": [
                        {
                            "slug": "ev-pdf-test",
                            "title": "PDF Rotation Test",
                            "category": "politics",
                            "markets": [
                                {"slug": "m1", "active": True, "closed": False, "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/A.pdf"},
                                {"slug": "m2", "active": True, "closed": False, "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/B.pdf"},
                                {"slug": "m3", "active": True, "closed": False, "contractTermsUrl": "https://www.polymarketexchange.com/files/product-terms/C.pdf"},
                            ],
                        }
                    ]
                },
            )
        return httpx.Response(404, json={"error": "not found"})

    class _DummyPMUSCreds:
        def sign_headers(self, method: str, path: str) -> dict[str, str]:
            return {"X-PM-Access-Key": "test", "X-PM-Timestamp": "1", "X-PM-Signature": "sig"}

    cache_dir = tmp_path / "pdfs"
    cache_dir.mkdir()
    for code in ("A", "B"):
        (cache_dir / f"pmus_{code}.json").write_text(
            json.dumps(
                {
                    "doc_id": f"pmus_{code}",
                    "parser_version": PMUS_TERMS_PARSER_VERSION,
                    "source_kind": "pmus_product_terms_pdf",
                    "uri": f"https://www.polymarketexchange.com/files/product-terms/{code}.pdf",
                    "title": f"Cached {code}",
                    "raw_text": f"Cached {code}",
                    "content_sha256": f"hash_{code}",
                    "structured_sections": {},
                    "source_agencies": [],
                    "retrieved_at_ms": 1000,
                }
            ),
            encoding="utf-8",
        )

    client = httpx.Client(transport=httpx.MockTransport(handler))
    creds = CredentialBundle(pmus=_DummyPMUSCreds(), kalshi=None, coinbase=None)  # type: ignore[arg-type]
    ing = UniversalMarketIngestor(creds=creds, rulebook_cache_dir=cache_dir, client=client, use_rfq_stream=False)
    ing._owns_client = True
    try:
        # 1) 429 exponential backoff completes pagination (`complete=True` after 2x 429 retries!)
        raw_rfqs, complete, pages = ing._fetch_pmus_raw_rfqs_paginated(paginate_all=True)
        assert complete is True
        assert pages == 2
        assert len(raw_rfqs) == 2
        assert rfq_page2_calls["n"] == 3
        assert any(s >= 1.2 for s in sleeps)

        # 2) Uncached-first PDF loading reads ALL 2 cached PDFs + fetches C.pdf with zero artificial cap!
        evs, rbs = ing.fetch_pmus_events(
            max_events=10,
            fetch_rulebook_pdfs=True,
            max_pdfs_per_pass=None,
            enrich_l2_books_max=0,
            use_ws_l2=False,
        )
        assert len(evs) == 1
        assert len(rbs) == 3
        assert pdf_http_fetches == ["https://www.polymarketexchange.com/files/product-terms/C.pdf"]

        # 3) Closed-interval paginated `/v1/rfqs/trades` + `attach_trade_terms` via `/v1/combos?symbol=` & straight fallback!
        raw_trades = ing.fetch_pmus_rfq_trades(limit=10, window_start_ms=1_796_436_000_000, window_end_ms=1_796_436_800_000)
        assert ing._trade_coverage["public_trade_window_complete"] is True
        assert ing._trade_coverage["public_trade_pages"] == 2
        assert len(raw_trades) == 2
        trades = ing.attach_trade_terms(raw_trades, raw_rfqs)
        by_tid = {t.trade_id: t for t in trades}
        assert by_tid["tr-unseen-1"].matched_legs == (("leg-alpha", "SIDE_BUY"), ("leg-beta", "SIDE_SELL"))
        assert by_tid["tr-straight-2"].matched_legs == (("straight-yesno-slug", "SIDE_BUY"),)

        db_path = tmp_path / "m1_tape.sqlite"
        store = UniversalShadowTapeStore(db_path)
        store.conn.execute(
            """
            INSERT INTO rfq_trades (snapshot_id, trade_id, combo_symbol, price, qty_decimal, aggressor_side, executed_at_ms, matched_legs_json)
            VALUES ('old_snap', 'tr-old-0', 'crossd-closed-xyz', 0.30, 5.0, 'SIDE_BUY', 1000, '[]')
            """
        )
        store.conn.commit()
        store.record_snapshot(
            UniversalSnapshot(snapshot_id="s_new", captured_at_ms=2000, events=(), rfq_trades=tuple(trades))
        )
        loaded_map = store.load_known_combo_legs()
        assert loaded_map["crossd-closed-xyz"] == (("leg-alpha", "SIDE_BUY"), ("leg-beta", "SIDE_SELL"))
        backfilled = store.conn.execute(
            "SELECT matched_legs_json FROM rfq_trades WHERE trade_id='tr-old-0'"
        ).fetchone()[0]
        assert "leg-alpha" in backfilled and "leg-beta" in backfilled
        store.close()

        # 4) Real-time Private WS RFQ stream ingestion (`rfqCreated`, `rfqClosed`, `rfqTrade`, `quoteAccepted`)
        stream = PMUSPrivateRFQStream(signer=_DummyPMUSCreds())  # type: ignore[arg-type]
        now_ws = 1_796_437_000_000
        stream._ingest_message(
            {
                "rfqEvent": {
                    "rfqCreated": {
                        "rfq": {
                            "id": "ws-rfq-1",
                            "symbol": "crossd-ws-1",
                            "status": "RFQ_STATUS_OPEN",
                            "cashOrderQty": "20",
                            "comboLegs": [
                                {"symbol": "ws-leg-a", "side": "SIDE_BUY"},
                                {"symbol": "ws-leg-b", "side": "SIDE_SELL"},
                            ],
                        }
                    }
                }
            },
            now_ws,
        )
        stream._ingest_message(
            {
                "rfqEvent": {
                    "rfqCreated": {
                        "rfq": {
                            "id": "ws-rfq-2",
                            "symbol": "crossd-ws-2",
                            "status": "RFQ_STATUS_OPEN",
                            "comboLegs": [
                                {"symbol": "ws-leg-c", "side": "SIDE_BUY"},
                                {"symbol": "ws-leg-d", "side": "SIDE_BUY"},
                            ],
                        }
                    }
                }
            },
            now_ws + 10,
        )
        stream._ingest_message(
            {"rfqEvent": {"rfqClosed": {"rfq": {"id": "ws-rfq-2", "symbol": "crossd-ws-2"}}}},
            now_ws + 20,
        )
        stream._ingest_message(
            {
                "rfqEvent": {
                    "rfqTrade": {
                        "trade": {
                            "tradeId": "ws-tr-1",
                            "symbol": "crossd-ws-1",
                            "price": "0.41",
                            "qtyDecimal": "5",
                            "aggressorSide": "SIDE_BUY",
                        }
                    }
                }
            },
            now_ws + 30,
        )
        stream._ingest_message(
            {"rfqEvent": {"quoteAccepted": {"rfqId": "ws-rfq-1", "quoteId": "q-1", "side": "SIDE_BUY"}}},
            now_ws + 40,
        )
        ws_open, ws_trades, ws_legs, ws_meta = stream.snapshot(drain_trades=True, max_open_age_ms=None)
        assert [r["id"] for r in ws_open] == ["ws-rfq-1"]
        assert [t["tradeId"] for t in ws_trades] == ["ws-tr-1"]
        assert ws_legs["crossd-ws-1"] == (("ws-leg-a", "SIDE_BUY"), ("ws-leg-b", "SIDE_SELL"))
        assert ws_meta["total_created"] == 2 and ws_meta["total_closed"] == 1 and ws_meta["total_trades"] == 1
        q_evts = stream.drain_quote_events()
        assert len(q_evts) == 1 and q_evts[0]["event_type"] == "quoteAccepted"
    finally:
        client.close()


def test_p0_shared_certification_bugs_admissible_k_family_and_at_least_lower_bound() -> None:
    """Permanently blocks BOTH Codex P0 shared-certification bugs (Lean-proved in `SequenceFinancing.lean`):
    1. `admissible_upper_bound_family_governed_by_max`: supplying `admissible_k_bounds=(1, 5)` on real
       Oscar/Globe books AND adding `event_id` to `verified_tie_rule_event_ids` MUST NEVER collapse
       worst-case payout from `5` to `1`! It emits `0` `ACT_STRUCTURAL_ARB` when bids don't clear `5`,
       and certifies cleanly ONLY if bids genuinely exceed `max(admissible_k_bounds) = 5`!
    2. `lower_bound_cannot_certify_short_basket`: supplying `cardinality_relation="at_least"` (even with
       `cardinality_verified=True` and `verified_tie_rule_event_ids`) MUST emit `0` `ACT_STRUCTURAL_ARB`,
       `0` upper `CardinalityBound`s, and `is_event_cardinality_certified == (False, "lower_bound_only_no_upper_bound")`!
    """
    from dataclasses import replace

    snap_raw = _load_real_tape_fixture_snapshot(supply_synthetic_depth_if_zero=True)
    # Grab a real multi-winner Oscar/Globe event whose bids sum to > 2.0 and < 5.0 (e.g., ~4.22..4.95)
    target_ev = None
    for ev in snap_raw.events:
        if ev.venue is VenueKind.PMUS and len(ev.markets) >= 6:
            bid_sum = sum(float(m.best_bid or 0) for m in ev.markets)
            if 2.2 < bid_sum < 4.95:
                target_ev = ev
                break
    assert target_ev is not None, "Fixture must contain a real PMUS event with 2.2 < sum_bid < 4.95"

    # Case A: `admissible_k_bounds = (1, 5)` + `verified_tie_rule_event_ids = {ev.event_id}`!
    ev_family = replace(
        target_ev,
        mutually_exclusive=True,
        metadata={
            **dict(target_ev.metadata),
            "cardinality_k": 1,
            "cardinality_relation": "at_most",
            "admissible_k_bounds": (1, 5),
            "cardinality_verified": True,
            "cardinality_bound_source": "verified_governing_terms",
        },
    )
    ctrl = UniversalBothSidesController()
    summ_a = ctrl.run_cycle(
        UniversalSnapshot("s-p0-family", snap_raw.captured_at_ms, events=(ev_family,)),
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
        verified_tie_rule_event_ids={ev_family.event_id},
    )
    arbs_a = [d for d in summ_a.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB]
    assert arbs_a == [], f"P0 regression: [1, 5] collapsed to k=1 under verified_tie_rule_event_ids: {arbs_a}"
    assert summ_a.subbasket_arb_hits == 0

    # Positive completeness for Case A: if bids genuinely beat `max(admissible_k_bounds) = 5` (e.g. 7 bids @ 0.85 = 5.95 > 5),
    # `losslessDisagreementCollapse` DOES certify & execute cleanly against `k_max = 5`!
    rich_mkts = tuple(
        replace(
            m,
            best_bid=Fraction("0.85"),
            best_ask=Fraction("0.88"),
            bid_qty=Fraction(20),
            ask_qty=Fraction(20),
            orderbook=OrderBookLadder(
                bids=(PriceLevel(Fraction("0.85"), Fraction(20)),),
                asks=(PriceLevel(Fraction("0.88"), Fraction(20)),),
            ),
        )
        for m in ev_family.markets[:7]
    )
    ev_family_rich = replace(ev_family, markets=rich_mkts)
    summ_a_rich = ctrl.run_cycle(
        UniversalSnapshot("s-p0-family-rich", snap_raw.captured_at_ms, events=(ev_family_rich,)),
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
        verified_tie_rule_event_ids={ev_family_rich.event_id},
    )
    arbs_a_rich = [d for d in summ_a_rich.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB]
    assert len(arbs_a_rich) >= 1, "Positive completeness: bids clearing max(admissible_k_bounds)=5 MUST certify!"

    # Case B: `cardinality_relation = "at_least"` (lower bound only!) + `verified_tie_rule_event_ids`!
    ev_lower = replace(
        ev_family_rich,
        event_id="ev-lower-bound-only",
        metadata={
            **dict(ev_family_rich.metadata),
            "cardinality_k": 1,
            "cardinality_relation": "at_least",
            "admissible_k_bounds": (1,),
            "cardinality_verified": True,
            "cardinality_bound_source": "verified_governing_terms",
        },
    )
    cert_ok, cert_reason = is_event_cardinality_certified(ev_lower)
    assert cert_ok is False and cert_reason == "lower_bound_only_no_upper_bound"

    spec_lower = infer_legal_cardinality_k(ev_lower, verified_event_ids={ev_lower.event_id})
    assert spec_lower is not None
    assert len(ev_lower.markets) in spec_lower.admissible_k_bounds

    wm = UniversalLatentWorldModel()
    g_lower = wm.build_universe_entailment_graph(UniversalSnapshot("s-lower", snap_raw.captured_at_ms, events=(ev_lower,)))
    assert list(g_lower.cardinality_bounds) == [], "Lower-bound-only event must NEVER emit an upper CardinalityBound!"

    summ_b = ctrl.run_cycle(
        UniversalSnapshot("s-p0-lower", snap_raw.captured_at_ms, events=(ev_lower,)),
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
        verified_tie_rule_event_ids={ev_lower.event_id},
    )
    arbs_b = [d for d in summ_b.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB]
    assert arbs_b == [], f"P0 regression: at_least lower bound certified short basket: {arbs_b}"
    assert summ_b.subbasket_arb_hits == 0


def test_listing_scoped_settlement_bounds_and_priced_unbound_payout_queries(tmp_path: Path) -> None:
    """Verifies cryptographically listing-scoped `SettlementBound` AND priced `_unbound_payout_queries`:
    1. Unbound multi-market PMUS event (`unbound_payout_group=True`) emits a priced `settlement_scope` inquiry
       carrying `break_even_total_payout`, `pnl_at_unit_total_payout`, and `pnl_if_all_pay`.
    2. SHA-256-verified `SettlementBound` certifies `at_most k` and executes when bids clear `k`.
    3. Mutating ANY listing description, adding a listing, or mutating the PDF SHA-256 invalidates the bound.
    4. Tampering with a cited source artifact raises `ValueError` in `load_settlement_bounds`.
    """
    import hashlib

    pdf_url = "https://www.polymarketexchange.com/files/product-terms/BOUND.pdf"
    pdf_hash = "abc123pdfhash"
    raw_mkts = [
        {"slug": "m-b-1", "description": "Resolves YES if A wins", "contractTermsUrl": pdf_url},
        {"slug": "m-b-2", "description": "Resolves YES if B wins", "contractTermsUrl": pdf_url},
        {"slug": "m-b-3", "description": "Resolves YES if C wins", "contractTermsUrl": pdf_url},
    ]

    # 1) Unbound multi-market PMUS event emits priced `settlement_scope` inquiry!
    mkts_objs = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS,
            market_id=m["slug"],
            event_id="ev-bound-test",
            category="culture",
            title=m["slug"],
            best_bid=Fraction("0.60"),
            best_ask=Fraction("0.64"),
            bid_qty=Fraction(20),
            ask_qty=Fraction(20),
            orderbook=OrderBookLadder(
                bids=(PriceLevel(Fraction("0.60"), Fraction(20)),),
                asks=(PriceLevel(Fraction("0.64"), Fraction(20)),),
            ),
            fee_schedule=PMUS_EMPIRICAL_FEES,
            contract_terms_url=pdf_url,
            min_trade_qty=Fraction(1, 100),
            metadata={"has_l2": True, "listing_description": m["description"]},
        )
        for m in raw_mkts
    )
    ev_unbound = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="ev-bound-test",
        category="culture",
        title="Unbound Award Group",
        markets=mkts_objs,
        mutually_exclusive=False,
        metadata={"unbound_payout_group": True},
    )
    ctrl = UniversalBothSidesController()
    summ_unb = ctrl.run_cycle(
        UniversalSnapshot("s-unb", 1_796_437_000_000, events=(ev_unbound,)),
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
    )
    assert [d for d in summ_unb.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB] == []
    scope_qs = [d for d in summ_unb.decisions if d.strategy_family == "settlement_scope"]
    assert len(scope_qs) == 1
    assert scope_qs[0].decision_id == "payout-scope:ev-bound-test"
    q_diag = scope_qs[0].diagnostics
    assert q_diag["break_even_total_payout"] > 1.5
    assert q_diag["pnl_at_unit_total_payout"] > 0.0
    assert q_diag["pnl_if_all_pay"] < 0.0

    # 2) Write a real SHA-256-verified settlement bindings JSON + cited evidence file and verify load + applies!
    src_file = tmp_path / "evidence.txt"
    src_file.write_bytes(b"Official rule: exactly one winner.")
    src_sha = hashlib.sha256(src_file.read_bytes()).hexdigest()
    bindings_file = tmp_path / "bindings.json"
    bindings_file.write_text(
        json.dumps(
            [
                {
                    "event": "ev-bound-test",
                    "maximum": 1,
                    "listings": [listing_fingerprint(m) for m in raw_mkts],
                    "rule_hashes": {pdf_url: pdf_hash},
                    "sources": [{"file": "evidence.txt", "sha256": src_sha}],
                }
            ]
        ),
        encoding="utf-8",
    )
    loaded = load_settlement_bounds(bindings_file)
    bnd = loaded["ev-bound-test"]
    assert isinstance(bnd, SettlementBound)
    assert bnd.applies(raw_mkts, {pdf_url: pdf_hash}) is True

    # 3) Mutation checks: description change, extra listing, OR PDF hash change MUST invalidate!
    mut_desc = [dict(raw_mkts[0], description="Resolves YES if A is nominated"), raw_mkts[1], raw_mkts[2]]
    assert bnd.applies(mut_desc, {pdf_url: pdf_hash}) is False
    assert bnd.applies(raw_mkts + [{"slug": "m-b-4", "description": "Extra", "contractTermsUrl": pdf_url}], {pdf_url: pdf_hash}) is False
    assert bnd.applies(raw_mkts, {pdf_url: "different_hash"}) is False

    # Bound applies -> certifies `at_most 1` and executes cleanly!
    ev_bound = UniversalEvent(
        venue=VenueKind.PMUS,
        event_id="ev-bound-test",
        category="culture",
        title="Bound Award Group",
        markets=mkts_objs,
        mutually_exclusive=True,
        metadata={
            "cardinality_k": 1,
            "cardinality_relation": "at_most",
            "admissible_k_bounds": (1,),
            "cardinality_verified": True,
            "cardinality_bound_source": bnd.provenance,
        },
    )
    summ_bnd = ctrl.run_cycle(
        UniversalSnapshot("s-bnd", 1_796_437_000_000, events=(ev_bound,)),
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
    )
    assert any(d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB for d in summ_bnd.decisions)

    # 4) Tampered source artifact raises ValueError!
    src_file.write_bytes(b"TAMPERED RULE")
    with pytest.raises(ValueError, match="Settlement source changed"):
        load_settlement_bounds(bindings_file)


def test_general_kleg_retained_payout_strip_reservation_and_slippage_bound() -> None:
    """Verifies general k-leg (`k = 3, 4`) `signed_parent_residual_bounds`, `retained_payout_strip`
    reservation across pricer/guard/allocator/checkpoint, AND `slippage_bound` + `cash_adjustment`."""
    from semarb.growth.coverable_policy import QuoteExploration

    probe = QuoteExploration(Fraction(8), Fraction(1))
    now_ms = 1_796_437_000_000
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.75"), lot_id="lotA", acquired_at_ms=100)
    books = {
        "leg-A": OrderBookLadder(bids=(PriceLevel(Fraction("0.74"), Fraction(50)),), asks=(PriceLevel(Fraction("0.76"), Fraction(50)),)),
        "leg-B": OrderBookLadder(bids=(PriceLevel(Fraction("0.30"), Fraction(50)),), asks=(PriceLevel(Fraction("0.32"), Fraction(50)),)),
        "leg-C": OrderBookLadder(bids=(PriceLevel(Fraction("0.40"), Fraction(50)),), asks=(PriceLevel(Fraction("0.42"), Fraction(50)),)),
        "leg-D": OrderBookLadder(bids=(PriceLevel(Fraction("0.45"), Fraction(50)),), asks=(PriceLevel(Fraction("0.47"), Fraction(50)),)),
    }
    target_3 = (("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY"), ("leg-C", "SIDE_BUY"))
    target_4 = (("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY"), ("leg-C", "SIDE_BUY"), ("leg-D", "SIDE_BUY"))

    # 1) General k=3 and k=4 `signed_parent_residual_bounds` (`lower = bid_A - min(ask_B, ask_C) = 0.74 - 0.32 = 0.42`)
    res3 = signed_parent_residual_bounds([lot_a], target_3, 10.0, books, owned_inventory=[lot_a])
    res4 = signed_parent_residual_bounds([lot_a], target_4, 10.0, books, owned_inventory=[lot_a])
    assert res3 is not None and abs(res3[0] - 0.42) < 1e-6 and abs(res3[2] - 10.0) < 1e-6
    assert res4 is not None and abs(res4[0] - 0.42) < 1e-6 and abs(res4[2] - 10.0) < 1e-6

    # 2) `price_covered_rfq_two_sided` computes `retained_payout_strip` automatically on 3-leg RFQ!
    rfq_3 = LiveRFQObservation(
        rfq_id="rfq-3leg",
        combo_symbol="crossd-3leg",
        cash_order_qty_usd=None,
        order_qty_contracts=Fraction(10),
        legs=tuple(
            LiveRFQLeg(m, s, books[m].bids[0].price, books[m].asks[0].price, Fraction(50), Fraction(50))
            for m, s in target_3
        ),
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=now_ms,
        observed_at_ms=now_ms,
    )
    plan_3 = price_covered_rfq_two_sided(
        rfq_3,
        owned_inventory=[lot_a],
        leg_l2_books=books,
        max_standalone_drawdown_usd=5.0,
        quote_exploration=probe,
    )
    assert plan_3 is not None and plan_3.policy is not None and plan_3.policy.executable_ready is True
    strip = plan_3.policy.diagnostics.get("retained_payout_strip")
    assert strip is not None
    assert tuple(strip[0]) == (("leg-A", "SIDE_BUY"),)
    assert abs(float(strip[1]) - 10.0) < 1e-6

    # 3) Reserving `retained_payout_strip` in `Rule53nComplianceGuard` blocks a second conflicting 3-leg quote
    #    that would eat the retained `A - ABC` residual (e.g., `10 × A(1-B)D`)!
    eng = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY, starting_pmus_cash_usd=155.45, quote_exploration=probe)
    eng.owned_inventory = [lot_a]
    rec = eng.execute_covered_rfq_plan(
        plan_3,
        constituent_leg_ids=plan_3.constituent_leg_ids,
        rfq_seen_at_ms=now_ms,
        dry_run=True,
        now_ms=now_ms,
    )
    assert rec.accepted is True
    active_obs = eng.compliance.active_committed_obligations()
    # Full 10 units of `A` are reserved via `retained_payout_strip` (`a P + (q-a) H = 10 A`)!
    assert any(ob.combo_legs == (("leg-A", "SIDE_BUY"),) and abs(ob.quantity_contracts - 10.0) < 1e-6 for ob in active_obs)

    rfq_comp = LiveRFQObservation(
        rfq_id="rfq-comp-conflict",
        combo_symbol="crossd-comp-conflict",
        cash_order_qty_usd=None,
        order_qty_contracts=Fraction(10),
        legs=(
            LiveRFQLeg("leg-A", "SIDE_BUY", Fraction("0.74"), Fraction("0.76"), Fraction(50), Fraction(50)),
            LiveRFQLeg("leg-B", "SIDE_SELL", Fraction("0.30"), Fraction("0.32"), Fraction(50), Fraction(50)),
        ),
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=now_ms + 10,
        observed_at_ms=now_ms + 10,
    )
    plan_comp = price_covered_rfq_two_sided(
        rfq_comp,
        owned_inventory=[lot_a],
        committed_obligations=active_obs,
        leg_l2_books=books,
    )
    assert plan_comp is not None and (plan_comp.policy is None or not plan_comp.policy.executable_ready)

    # 4) `slippage_bound` limit check & exact filled `cash_adjustment` on sub-basket execution!
    pol_slip = FundedPolicy.from_scenario_payoffs(
        policy_id="subbasket:slip-test",
        strategy_family="variable_qty_subbasket_lp",
        category="Economics",
        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
        existing_lots=(),
        order_legs=(
            ConcreteOrderLeg(
                venue=VenueKind.KALSHI,
                instrument_id="k-m1",
                side="sell_yes",
                quantity=Fraction(1),
                limit_price=Fraction("0.55"),
                post_only=False,
                planned_average_price=Fraction("0.60"),
                upfront_fee_usd=Fraction("0.02"),
                buying_power_usd=Fraction("0.42"),
            ),
            ConcreteOrderLeg(
                venue=VenueKind.KALSHI,
                instrument_id="k-m2",
                side="sell_yes",
                quantity=Fraction(1),
                limit_price=Fraction("0.55"),
                post_only=False,
                planned_average_price=Fraction("0.60"),
                upfront_fee_usd=Fraction("0.02"),
                buying_power_usd=Fraction("0.42"),
            ),
        ),
        partial_fill_plan=PartialFillContingency(
            mode="abort_and_flatten_unhedged",
            max_unhedged_loss_usd=0.42,
            description="abort on partial fill",
        ),
        scenario_net_pnls_usd=(0.05,),  # `slippage_bound = 2 * (0.60 - 0.55) = 0.10 >= 0.05` -> MUST block!
        reference_law=(1.0,),
        initial_wealth_usd=22.69,
        kl_radius=0.0,
    )
    eng_k = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY, starting_kalshi_cash_usd=22.69)
    rec_slip = eng_k.execute_subbasket_or_structural_policy(pol_slip, dry_run=True, now_ms=now_ms)
    assert rec_slip.accepted is False and "settlement_floor_exhausted_at_order_limits" in rec_slip.block_reason


def test_resting_paper_order_bp_reconciliation_pmus_vs_kalshi() -> None:
    """Permanently fixes Codex's `$24.9993 used vs $0 locked` resting-order accounting gap:
    1. On PMUS (`shared_bp`): resting passive quote enforces per-instrument BP cap, tracks
       `resting_order_notional_usd`, leaves `free_bp[PMUS]` unchanged AND reports `buying_power_used_usd == 0.0`!
       A second resting order on the SAME instrument that exceeds `free_bp` is rejected!
    2. On Kalshi (`non-shared BP`): resting passive quote deducts `free_bp[KALSHI]` AND reports
       `buying_power_used_usd == resting_order_notional_usd`!
    """
    now_ms = 1_796_437_000_000
    from semarb.growth.coverable_policy import QuoteExploration

    probe = QuoteExploration(Fraction(26), Fraction(1))
    eng = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY,
        quote_exploration=probe,
        starting_pmus_cash_usd=100.00,
        starting_kalshi_cash_usd=100.00,
    )
    # 1) PMUS shared-BP resting order ($25 notional on $100 free BP; max_single_trade_fraction=0.35 -> $35 cap)
    pol_pmus = FundedPolicy.from_scenario_payoffs(
        policy_id="passive_shared_bp:pm-m1",
        strategy_family="passive_shared_bp_quote",
        category="politics",
        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
        existing_lots=(),
        order_legs=(
            ConcreteOrderLeg(
                venue=VenueKind.PMUS,
                instrument_id="pm-m1",
                side="buy_yes",
                quantity=Fraction(50),
                limit_price=Fraction("0.50"),
                post_only=True,
                upfront_fee_usd=Fraction(0),
                buying_power_usd=Fraction(25),
            ),
        ),
        partial_fill_plan=PartialFillContingency(
            mode="single_leg_atomic",
            max_unhedged_loss_usd=25.0,
            description="single passive order",
        ),
        scenario_net_pnls_usd=(5.0, -5.0),
        reference_law=None,
        quote_exploration=probe,
        initial_wealth_usd=100.0,
        kl_radius=0.01,
    )
    rec_p1 = eng.execute_passive_shared_bp_policy(pol_pmus, dry_run=True, now_ms=now_ms)
    assert rec_p1.accepted is True
    assert rec_p1.buying_power_used_usd == 0.0
    assert abs(rec_p1.resting_order_notional_usd - 25.0) < 1e-6
    assert abs(eng.free_bp_by_venue[VenueKind.PMUS] - 100.0) < 1e-6

    # Cumulative resting orders on the SAME PMUS instrument exceeding `$100` (`4 * $25` OK, 5th = `$125 > $100`) MUST reject!
    for k_i in range(3):
        rk = eng.execute_passive_shared_bp_policy(pol_pmus, authorization_id=f"paper-test:{k_i}", dry_run=True, now_ms=now_ms + k_i + 1)
        assert rk.accepted is True and rk.buying_power_used_usd == 0.0
    rec_p_over = eng.execute_passive_shared_bp_policy(pol_pmus, dry_run=True, now_ms=now_ms + 5)
    assert rec_p_over.accepted is False and "pmus_per_instrument_resting_bp_exceeded" in rec_p_over.block_reason

    # 2) Kalshi non-shared resting order ($20 notional on $100 free BP) deducts free BP & matches `buying_power_used_usd`!
    pol_kalshi = FundedPolicy.from_scenario_payoffs(
        policy_id="passive_shared_bp:k-m1",
        strategy_family="passive_shared_bp_quote",
        category="Economics",
        calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
        existing_lots=(),
        order_legs=(
            ConcreteOrderLeg(
                venue=VenueKind.KALSHI,
                instrument_id="k-m1",
                side="buy_yes",
                quantity=Fraction(40),
                limit_price=Fraction("0.50"),
                post_only=True,
                upfront_fee_usd=Fraction(0),
                buying_power_usd=Fraction(20),
            ),
        ),
        partial_fill_plan=PartialFillContingency(
            mode="single_leg_atomic",
            max_unhedged_loss_usd=20.0,
            description="single passive order",
        ),
        scenario_net_pnls_usd=(4.0, -4.0),
        reference_law=None,
        quote_exploration=probe,
        initial_wealth_usd=100.0,
        kl_radius=0.01,
    )
    rec_k = eng.execute_passive_shared_bp_policy(pol_kalshi, dry_run=True, now_ms=now_ms + 10)
    assert rec_k.accepted is True
    assert abs(rec_k.buying_power_used_usd - 20.0) < 1e-6
    assert abs(rec_k.resting_order_notional_usd - 20.0) < 1e-6
    assert abs(eng.free_bp_by_venue[VenueKind.KALSHI] - 80.0) < 1e-6


@pytest.mark.skipif(not LOCAL_TAPE_DB.exists(), reason="Local 24h shadow tape SQLite not present in this checkout")
def test_full_local_shadow_tape_latest_snapshot_zero_fake_arbs() -> None:
    """When `data/tapes/universal_shadow_24h.sqlite` is present locally, verify ZERO fake arbs across
    ALL live recorded PMUS `mutually_exclusive=1` events (`sum_bid > 1.05`, incl. all 50+ Oscar/Globe/TPOYC events!).
    """
    con = sqlite3.connect(str(LOCAL_TAPE_DB))
    con.row_factory = sqlite3.Row
    cur = con.cursor()
    sid_row = cur.execute("SELECT snapshot_id, captured_at_ms FROM snapshots ORDER BY captured_at_ms DESC LIMIT 1").fetchone()
    assert sid_row is not None
    sid, cap_ms = sid_row["snapshot_id"], int(sid_row["captured_at_ms"])

    anom_eids = [
        r[0]
        for r in cur.execute(
            """
            SELECT e.event_id
            FROM events e JOIN markets m ON e.snapshot_id=m.snapshot_id AND e.event_id=m.event_id
            WHERE e.snapshot_id=? AND e.venue='pmus' AND e.mutually_exclusive=1
            GROUP BY e.event_id
            HAVING SUM(COALESCE(m.bid, 0.0)) > 1.05
            """,
            (sid,),
        ).fetchall()
    ]
    events: list[UniversalEvent] = []
    for eid in anom_eids:
        ev = cur.execute("SELECT * FROM events WHERE snapshot_id=? AND event_id=?", (sid, eid)).fetchone()
        mkts = cur.execute("SELECT * FROM markets WHERE snapshot_id=? AND event_id=?", (sid, eid)).fetchall()
        m_objs = []
        for m in mkts:
            b = _frac_opt(m["bid"])
            a = _frac_opt(m["ask"])
            bids = (PriceLevel(b, Fraction(25)),) if b is not None else ()
            asks = (PriceLevel(a, Fraction(25)),) if a is not None else ()
            ladder = OrderBookLadder(bids=bids, asks=asks) if (bids or asks) else None
            m_objs.append(
                UniversalMarket(
                    venue=VenueKind.PMUS,
                    market_id=m["market_id"],
                    event_id=eid,
                    category=ev["category"],
                    title=m["market_id"],
                    executable=True,
                    clearing_structure=m["clearing_structure"],
                    best_bid=b,
                    best_ask=a,
                    bid_qty=Fraction(25) if b is not None else Fraction(0),
                    ask_qty=Fraction(25) if a is not None else Fraction(0),
                    orderbook=ladder,
                    fee_schedule=PMUS_EMPIRICAL_FEES,
                    contract_terms_url=m["terms_url"] or "",
                    min_trade_qty=Fraction(1, 100),
                    metadata={"has_l2": ladder is not None},
                )
            )
        events.append(
            UniversalEvent(
                venue=VenueKind.PMUS,
                event_id=eid,
                category=ev["category"],
                title=ev["title"],
                markets=tuple(m_objs),
                mutually_exclusive=True,
                collateral_return_type=ev["collateral_return_type"] or "PMUS_ME",
            )
        )
    con.close()

    if not events:
        return

    snap = UniversalSnapshot(snapshot_id=f"local_full:{sid}", captured_at_ms=cap_ms, events=tuple(events))
    ctrl = UniversalBothSidesController()
    summary = ctrl.run_cycle(snap, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69})

    fake_arbs = [d for d in summary.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB]
    assert fake_arbs == [], f"Found fake arbs on real live tape: {[(d.decision_id, d.certified_net_surplus_upfront_usd) for d in fake_arbs]}"
    assert summary.subbasket_arb_hits == 0
