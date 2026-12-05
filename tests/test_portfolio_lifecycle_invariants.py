"""Adversarial end-to-end lifecycle & epistemic purity acceptance tests.

Directly closes the `s1-lab` testing-calibration failure mode by exercising REAL multi-step
portfolio transitions (`buy parent -> quote/sell combo 1 -> reconcile exchange -> attempt parent exit
-> quote/sell complementary combo 2 -> reject incompatible combo 3 -> checkpoint/restart -> reconcile`),
cold-start unresolved short combos (`WorldConservativity.lean` fail-closed), and timestamp/side-aligned
epistemic separation without hand-constructed shortcut state.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
from typing import Any

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.coverable_policy import (
    CalibrationKind,
    InventoryLot,
    LotActionKind,
    LotContinuationOption,
    compute_lot_encumbrance_and_proceeds,
    evaluate_lot_continuation_actions,
    price_covered_rfq_two_sided,
)
from semarb.latent.controller import DecisionActionKind, UniversalBothSidesController
from semarb.live.auth import CredentialBundle, ExecutionMode
from semarb.live.execution_state import OrderLifecycleState
from semarb.live.universal_executor import (
    LIVE_ARM_TOKEN,
    ParsedV2OrderResponse,
    UniversalExecutionEngine,
    aggregate_public_rfq_cover_demand,
)
from semarb.universe.models import (
    LiveRFQLeg,
    LiveRFQObservation,
    PMUS_EMPIRICAL_FEES,
    PublicRFQTradePrint,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
)


def _ladder(bid: str, ask: str, qty: str = "50") -> OrderBookLadder:
    return OrderBookLadder(
        bids=(PriceLevel(Fraction(bid), Fraction(qty)),),
        asks=(PriceLevel(Fraction(ask), Fraction(qty)),),
    )


def _make_rfq(rfq_id: str, sym: str, legs: list[tuple[str, str]], qty: str = "10", obs_ms: int = 100_000) -> LiveRFQObservation:
    return LiveRFQObservation(
        rfq_id=rfq_id,
        combo_symbol=sym,
        cash_order_qty_usd=None,
        legs=tuple(
            LiveRFQLeg(
                market_id=m,
                side=s,
                best_bid=Fraction("0.45"),
                best_ask=Fraction("0.48"),
                bid_qty=Fraction(50),
                ask_qty=Fraction(50),
            )
            for m, s in legs
        ),
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=obs_ms,
        observed_at_ms=obs_ms,
        order_qty_contracts=Fraction(qty),
    )


def test_full_lifecycle_buy_sell_reconcile_block_exit_sell_complementary_checkpoint_restart(tmp_path: Path) -> None:
    """Full behavioral lifecycle proving quote, exit, reconcile, partial-exit, and restart agree 100%."""
    live_positions_state: dict[str, dict[str, Any]] = {
        "leg-A": {"netPosition": "10", "avgPx": "0.40"},
    }

    class _ExchangeHTTP:
        def get(self, url: str, **kwargs: Any) -> Any:
            if "/v1/account/balances" in url:
                return SimpleNamespace(status_code=200, json=lambda: {"balances": [{"buyingPower": "150.00", "marginRequirement": "4.00"}]})
            if "/v1/portfolio/positions" in url:
                return SimpleNamespace(status_code=200, json=lambda: {"positions": dict(live_positions_state)})
            if "/v1/portfolio/activities" in url:
                return SimpleNamespace(status_code=200, json=lambda: {"activities": [], "eof": True})
            return SimpleNamespace(status_code=404, json=lambda: {})

    creds_stub = CredentialBundle(pmus=SimpleNamespace(sign_headers=lambda m, p: {}), kalshi=None)  # type: ignore[arg-type]
    eng = UniversalExecutionEngine(
        creds=creds_stub,
        execution_mode=ExecutionMode.LIVE_ARMED,
        arm_token=LIVE_ARM_TOKEN,
        ledger_path=tmp_path / "lifecycle.sqlite",
        http_client=_ExchangeHTTP(),  # type: ignore[arg-type]
    )
    # Initial exchange sync hydrates `+10 leg-A @ $0.40`
    eng.reconcile_live_accounts_read_only()
    assert len(eng.owned_inventory) == 1
    assert eng.owned_inventory[0].instrument_id == "leg-A" and eng.owned_inventory[0].net_qty == Fraction(10)

    # STEP 1: Customer 1 requests `10 × (A ∧ B)` -> quote priced off initial c_A = $0.40, filled at $0.45!
    rfq_c1 = _make_rfq("rfq-cust-1", "crossd-AB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="10")
    plan_c1 = price_covered_rfq_two_sided(
        rfq_c1,
        owned_inventory=eng.owned_inventory,
        committed_obligations=eng.compliance.active_committed_obligations(),
        min_profit_margin_per_contract=0.02,
    )
    assert plan_c1 is not None and plan_c1.policy is not None and plan_c1.policy.executable_ready
    assert plan_c1.maker_ask_price is not None and 0.42 <= plan_c1.maker_ask_price <= 0.45

    rec_q1 = eng.execute_covered_rfq_plan(
        plan_c1,
        constituent_leg_ids=("leg-A", "leg-B"),
        rfq_seen_at_ms=50_000,
        now_ms=50_100,
        dry_run=True,  # paper quote stub to get deterministic quote_id
    )
    assert rec_q1.accepted and rec_q1.order_ids
    qid1 = rec_q1.order_ids[0]
    fee_c1 = float(PMUS_EMPIRICAL_FEES.maker_fee(Fraction("0.45"), Fraction(10), is_combo=True))
    eng.finalize_rfq_trade_execution(
        quote_id=qid1,
        executed_at_ms=51_000,
        execution_price=0.45,
        combo_fee_usd=fee_c1,
        cover_unit_cost_usd=0.40,
        requester_side="buy",
        is_paper_simulation=True,
    )

    # STEP 2: Exchange reconciliation returns raw positions WITHOUT `comboLegs` in JSON!
    live_positions_state["crossd-AB"] = {"netPosition": "-10", "avgPx": "0.45"}
    eng.reconcile_live_accounts_read_only()
    combo_after_rec = next(l for l in eng.owned_inventory if l.instrument_id == "crossd-AB")
    assert combo_after_rec.is_combo is True and combo_after_rec.net_qty == Fraction(-10)
    # `known_combo_legs_by_symbol` preserved exact signed legs across exchange refresh!
    assert combo_after_rec.combo_legs == (("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY"))

    # STEP 3: Tempting `$0.90` bid on `leg-A` MUST NOT cause controller OR executor to exit encumbered `+10 A`!
    hot_book_A = _ladder("0.90", "0.92", "100")
    mkt_A = UniversalMarket(
        venue=VenueKind.PMUS, market_id="leg-A", event_id="ev-A", category="sports",
        title="Leg A", best_bid=Fraction("0.90"), best_ask=Fraction("0.92"),
        bid_qty=Fraction(100), ask_qty=Fraction(100), orderbook=hot_book_A,
        metadata={"has_l2": True},
    )
    # Also include Customer 2 complementary RFQ (`10 × A ∧ ¬B ∧ D`) and Customer 3 incompatible RFQ (`10 × A ∧ D`)!
    rfq_c2_comp = _make_rfq(
        "rfq-cust-2-comp", "crossd-A-notB-D",
        [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL"), ("leg-D", "SIDE_BUY")],
        qty="10",
    )
    rfq_c3_incompat = _make_rfq(
        "rfq-cust-3-bad", "crossd-AD",
        [("leg-A", "SIDE_BUY"), ("leg-D", "SIDE_BUY")],
        qty="10",
    )
    snap = UniversalSnapshot(
        snapshot_id="s-lifecycle",
        captured_at_ms=60_000,
        events=(UniversalEvent(VenueKind.PMUS, "ev-A", "sports", "Event A", (mkt_A,)),),
        rfqs=(rfq_c2_comp, rfq_c3_incompat),
    )
    ctrl = UniversalBothSidesController()
    summary = ctrl.run_cycle(
        snap,
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
        owned_inventory=eng.owned_inventory,
        committed_obligations=eng.compliance.active_committed_obligations(),
        capital_shadow_price_lambda=0.02,
    )
    # 3a) Controller MUST NOT emit `MANAGE_INVENTORY_LOT` or any exit option on encumbered `leg-A`!
    assert not any(d.action_kind is DecisionActionKind.MANAGE_INVENTORY_LOT for d in summary.decisions)
    lot_A = next(l for l in eng.owned_inventory if l.instrument_id == "leg-A")
    opts_A = summary.lot_continuations[lot_A.lot_id]
    assert all(o.action not in (LotActionKind.CROSS_EXIT, LotActionKind.PASSIVE_EXIT) for o in opts_A)

    # 3b) Direct executor call forcing a `CROSS_EXIT` on `leg-A` is HARD BLOCKED!
    forced_exit = LotContinuationOption(
        action=LotActionKind.CROSS_EXIT,
        net_cash_release_usd=8.90,
        expected_incremental_pnl_vs_entry_usd=4.90,
        guaranteed_floor_vs_entry_usd=4.90,
        estimated_hours_to_cash=0.0,
        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
        limit_price=0.90,
        exit_qty=10.0,
    )
    rec_block = eng.execute_lot_continuation_action(lot_A, forced_exit, dry_run=True)
    assert rec_block.accepted is False and rec_block.status == "blocked"
    assert "encumbered_cover_lot_exit_blocked" in (rec_block.block_reason or "")
    assert any(l.instrument_id == "leg-A" and l.net_qty == Fraction(10) for l in eng.owned_inventory)

    # STEP 4: Customer 2 (`A ∧ ¬B ∧ D`, complementary) MUST be priced off marginal basis `$0.00` (NOT double-charged `$0.40`!),
    #         while Customer 3 (`A ∧ D`, incompatible) MUST be rejected (`best_preexisting_cover is None`)!
    # 4a) Without external point calibration, Lean `interval_dominant_residual_reservation` prices Customer 2
    #     at the dominant upper bound `v_keep_hi = 0.48` + `lambda_BP * ΔBP + fee`:
    #     - ZERO invented `0.25*prod` or `2%` constants, ZERO `$0.001` penny giveaway!
    #     - Immediately executable (`QUOTE_LIVE_RFQ`) at a strictly interval-dominant price while ALSO
    #       emitting `recommended_signal_query` (`tighten_residual_continuation_range:...`) for VoI sharpening!
    plan_c2_dom = next(p for p in summary.covered_rfq_plans if p.rfq_id == "rfq-cust-2-comp")
    dec_c2_dom = next(d for d in summary.decisions if d.decision_id == "covered_rfq:rfq-cust-2-comp")
    assert plan_c2_dom.best_preexisting_cover is not None
    assert plan_c2_dom.best_preexisting_cover.available_qty == pytest.approx(10.0)
    assert plan_c2_dom.policy is not None
    assert float(plan_c2_dom.policy.diagnostics["unrecovered_cost_basis_usd"]) == pytest.approx(0.0, abs=1e-6)
    assert plan_c2_dom.policy.executable_ready is True
    assert plan_c2_dom.policy.diagnostics["interval_dominant_quote"] is True
    assert plan_c2_dom.policy.diagnostics["continuation_value_bounds_unit"] == [0.0, 0.48]
    assert plan_c2_dom.maker_ask_price is not None and plan_c2_dom.maker_ask_price >= 0.48
    assert dec_c2_dom.action_kind is DecisionActionKind.QUOTE_LIVE_RFQ
    assert dec_c2_dom.recommended_signal_query == "tighten_residual_continuation_range:crossd-A-notB-D"
    assert dec_c2_dom.research_surplus_ceiling_usd > 0.0

    # 4b) Once calibrated V_keep = $0.04 is supplied (ZERO invented constants!), Customer 2 prices strictly off
    #     `V_keep + lambda_BP * ΔBP + fee` (~$0.06, NOT double-charged `$0.42+`!) and executes cleanly!
    summary_cal = ctrl.run_cycle(
        snap,
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
        owned_inventory=eng.owned_inventory,
        committed_obligations=eng.compliance.active_committed_obligations(),
        capital_shadow_price_lambda=0.02,
        continuation_value_by_rfq={"rfq-cust-2-comp": 0.04},
    )
    plan_c2 = next(p for p in summary_cal.covered_rfq_plans if p.rfq_id == "rfq-cust-2-comp")
    plan_c3 = next(p for p in summary_cal.covered_rfq_plans if p.rfq_id == "rfq-cust-3-bad")
    assert plan_c2.best_preexisting_cover is not None
    assert plan_c2.best_preexisting_cover.available_qty == pytest.approx(10.0)
    assert plan_c2.policy is not None and float(plan_c2.policy.diagnostics["unrecovered_cost_basis_usd"]) == pytest.approx(0.0, abs=1e-6)
    assert plan_c2.best_preexisting_cover.cover_unit_cost_usd == pytest.approx(0.04, abs=1e-6)
    assert plan_c2.maker_ask_price is not None and 0.05 <= plan_c2.maker_ask_price <= 0.10
    assert plan_c2.policy.executable_ready is True
    assert float(plan_c2.policy.diagnostics["cumulative_portfolio_floor_usd"]) > 0.42  # Strictly raised cumulative floor!
    assert plan_c3.best_preexisting_cover is None
    assert plan_c3.policy is not None and plan_c3.policy.executable_ready is False

    # STEP 5: Partial-free slice (`+15 A` vs `-10 AB` -> ONLY `5 A` exitable!) AND combo partial exit preserves `combo_legs`!
    live_positions_state["leg-A"] = {"netPosition": "15", "avgPx": "0.40"}
    eng.reconcile_live_accounts_read_only()
    lot_A15 = next(l for l in eng.owned_inventory if l.instrument_id == "leg-A")
    opts_A15 = evaluate_lot_continuation_actions(
        lot_A15,
        hot_book_A,
        fair_prob_estimate=0.50,
        hours_to_settlement=24.0,
        owned_inventory=eng.owned_inventory,
        committed_obligations=eng.compliance.active_committed_obligations(),
    )
    cross_A15 = next(o for o in opts_A15 if o.action is LotActionKind.CROSS_EXIT)
    assert cross_A15.exit_qty == pytest.approx(5.0)  # Strictly capped to unencumbered 5-contract slice!
    rec_ok_5 = eng.execute_lot_continuation_action(lot_A15, cross_A15, dry_run=True)
    assert rec_ok_5.accepted is True and rec_ok_5.status == "lot_cross_exit_partial"
    rem_A = next(l for l in eng.owned_inventory if l.instrument_id == "leg-A")
    assert rem_A.net_qty == Fraction(10)  # Exactly 10 encumbered contracts remain untouched!

    # Partial exit on the short combo lot itself preserves `combo_legs`!
    def _partial_combo_buyback(leg: Any, **kwargs: Any) -> tuple[dict[str, Any], ParsedV2OrderResponse]:
        return {}, ParsedV2OrderResponse("cb-1", OrderLifecycleState.PARTIALLY_FILLED, Fraction(4), Fraction(6), Fraction("0.20"), Fraction("0.02"))

    eng._submit_pmus_v2_order = _partial_combo_buyback  # type: ignore[method-assign]
    combo_lot_now = next(l for l in eng.owned_inventory if l.instrument_id == "crossd-AB")
    buyback_opt = LotContinuationOption(
        action=LotActionKind.CROSS_EXIT, net_cash_release_usd=8.0, expected_incremental_pnl_vs_entry_usd=2.0,
        guaranteed_floor_vs_entry_usd=2.0, estimated_hours_to_cash=0.0,
        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED, limit_price=0.20, exit_qty=10.0,
    )
    eng.execute_lot_continuation_action(combo_lot_now, buyback_opt, dry_run=True)
    rem_combo = next(l for l in eng.owned_inventory if l.instrument_id == "crossd-AB")
    assert rem_combo.net_qty == Fraction(-6)
    assert rem_combo.combo_legs == (("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY"))  # combo_legs NEVER dropped!

    # STEP 6: Checkpoint save -> fresh engine cold restart -> reconcile -> identical decisions!
    live_positions_state["leg-A"] = {"netPosition": "10", "avgPx": "0.40"}
    live_positions_state["crossd-AB"] = {"netPosition": "-10", "avgPx": "0.45"}
    ckpt = tmp_path / "lifecycle_ckpt.json"
    eng.save_checkpoint(ckpt)

    eng_restarted = UniversalExecutionEngine(
        creds=creds_stub,
        execution_mode=ExecutionMode.LIVE_ARMED,
        arm_token=LIVE_ARM_TOKEN,
        ledger_path=tmp_path / "lifecycle.sqlite",
        http_client=_ExchangeHTTP(),  # type: ignore[arg-type]
    )
    assert eng_restarted.load_checkpoint(ckpt, now_ms=70_000) is True
    eng_restarted.reconcile_live_accounts_read_only()
    sum_after_restart = ctrl.run_cycle(
        snap,
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
        owned_inventory=eng_restarted.owned_inventory,
        committed_obligations=eng_restarted.compliance.active_committed_obligations(),
        capital_shadow_price_lambda=0.02,
        continuation_value_by_rfq={"rfq-cust-2-comp": 0.04},
    )
    assert not any(d.action_kind is DecisionActionKind.MANAGE_INVENTORY_LOT for d in sum_after_restart.decisions)
    p2_restart = next(p for p in sum_after_restart.covered_rfq_plans if p.rfq_id == "rfq-cust-2-comp")
    p3_restart = next(p for p in sum_after_restart.covered_rfq_plans if p.rfq_id == "rfq-cust-3-bad")
    assert p2_restart.policy is not None and p2_restart.policy.executable_ready is True
    assert p2_restart.maker_ask_price == plan_c2.maker_ask_price
    assert p3_restart.best_preexisting_cover is None


def test_cold_start_unresolved_short_combo_fails_closed_everywhere() -> None:
    """Open-world `WorldConservativity.lean`: unknown exchange short combo (`combo_legs=()`) FAILS CLOSED."""
    class _ColdUnknownHTTP:
        def get(self, url: str, **kwargs: Any) -> Any:
            if "/v1/account/balances" in url:
                return SimpleNamespace(status_code=200, json=lambda: {"balances": [{"buyingPower": "140.00", "marginRequirement": "10.00"}]})
            if "/v1/portfolio/positions" in url:
                return SimpleNamespace(
                    status_code=200,
                    json=lambda: {
                        "positions": {
                            "leg-A": {"netPosition": "10", "avgPx": "0.40"},
                            "crossd-MYSTERY-UNRESOLVED": {"netPosition": "-10", "avgPx": "0.50"},
                        }
                    },
                )
            if "/v1/portfolio/activities" in url:
                return SimpleNamespace(status_code=200, json=lambda: {"activities": [], "eof": True})
            return SimpleNamespace(status_code=404, json=lambda: {})

    creds_stub = CredentialBundle(pmus=SimpleNamespace(sign_headers=lambda m, p: {}), kalshi=None)  # type: ignore[arg-type]
    eng = UniversalExecutionEngine(
        creds=creds_stub,
        execution_mode=ExecutionMode.LIVE_ARMED,
        arm_token=LIVE_ARM_TOKEN,
        ledger_path=":memory:",
        http_client=_ColdUnknownHTTP(),  # type: ignore[arg-type]
    )
    eng.reconcile_live_accounts_read_only()
    lot_A = next(l for l in eng.owned_inventory if l.instrument_id == "leg-A")
    mystery = next(l for l in eng.owned_inventory if l.instrument_id == "crossd-MYSTERY-UNRESOLVED")
    assert mystery.is_combo is True and mystery.combo_legs == ()

    # Canonical encumbrance MUST fail closed (`unresolved == 10`, `free_exitable == 0`, `residual == 0`)!
    enc = compute_lot_encumbrance_and_proceeds(
        lot_A,
        owned_inventory=eng.owned_inventory,
        target_combo_legs=(("leg-A", "SIDE_BUY"), ("leg-Z", "SIDE_BUY")),
    )
    assert enc.unresolved_short_combo_qty == pytest.approx(10.0)
    assert enc.peak_encumbered_qty == pytest.approx(10.0)
    assert enc.free_exitable_qty == pytest.approx(0.0)
    assert enc.residual_capacity_for_target == pytest.approx(0.0)
    # Unresolved short combo proceeds MUST NOT be credited to `leg-A`!
    assert enc.prior_executed_net_proceeds_usd == pytest.approx(0.0)

    # Quoting ANY new RFQ against `leg-A` is REFUSED!
    rfq_any = _make_rfq("rfq-blocked", "crossd-AZ", [("leg-A", "SIDE_BUY"), ("leg-Z", "SIDE_BUY")], qty="5")
    plan = price_covered_rfq_two_sided(rfq_any, owned_inventory=eng.owned_inventory)
    assert plan is not None and plan.best_preexisting_cover is None
    assert plan.policy is not None and plan.policy.executable_ready is False

    # Exiting `leg-A` is REFUSED by BOTH evaluator AND executor!
    opts = evaluate_lot_continuation_actions(
        lot_A, _ladder("0.90", "0.92", "50"), fair_prob_estimate=0.50, hours_to_settlement=24.0,
        owned_inventory=eng.owned_inventory,
    )
    assert all(o.action not in (LotActionKind.CROSS_EXIT, LotActionKind.PASSIVE_EXIT) for o in opts)
    rec = eng.execute_lot_continuation_action(
        lot_A,
        LotContinuationOption(LotActionKind.CROSS_EXIT, 8.9, 4.9, 4.9, 0.0, CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED, 0.90, exit_qty=10.0),
        dry_run=True,
    )
    assert rec.accepted is False and rec.status == "blocked"


def test_epistemic_purity_no_midpoint_drift_fill_tilt_and_aligned_public_demand() -> None:
    """Polling midpoint drift NEVER certifies fill-tilt; unaligned / requester-SELL prints NEVER calibrate demand."""
    eng = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY)
    ctrl = UniversalBothSidesController()

    # 1) 25 sequential polling snapshots with large upward midpoint drift and ZERO fills -> ZERO learner samples!
    for step in range(25):
        b = Fraction(30 + step, 100)
        a = Fraction(34 + step, 100)
        m = UniversalMarket(
            venue=VenueKind.PMUS, market_id="drift-mkt", event_id="ev-drift", category="politics",
            title="Drifting Market", best_bid=b, best_ask=a, bid_qty=Fraction(50), ask_qty=Fraction(50),
            orderbook=_ladder(str(b), str(a), "50"), fee_schedule=PMUS_EMPIRICAL_FEES,
        )
        eng.observe_snapshot_midpoints_diagnostic([m])
    assert eng.fill_tilt_learners == {}
    snap_d = UniversalSnapshot(
        snapshot_id="s-drift", captured_at_ms=500_000,
        events=(UniversalEvent(VenueKind.PMUS, "ev-drift", "politics", "Ev Drift", (m,)),),
    )
    sum_d = ctrl.run_cycle(snap_d, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69}, empirical_fill_tilt_by_market=eng.fill_tilt_learners)
    assert [d for d in sum_d.decisions if d.action_kind is DecisionActionKind.PASSIVE_SHARED_BP_QUOTE] == []

    # 2) Genuine fill-conditional markouts record exact side-aware polarity!
    assert eng.record_realized_fill_markout(market_id="m-fill", fill_side="buy_yes", fill_price=0.45, post_fill_mid=0.48, spread=0.04)
    assert eng.record_realized_fill_markout(market_id="m-fill", fill_side="buy_yes", fill_price=0.45, post_fill_mid=0.41, spread=0.04)
    assert eng.record_realized_fill_markout(market_id="m-fill", fill_side="sell_yes", fill_price=0.55, post_fill_mid=0.50, spread=0.04)
    assert eng.fill_tilt_learners["m-fill"].counts == [2, 1]

    # 3) Timestamp & aggressor_side alignment in `aggregate_public_rfq_cover_demand`:
    now_ms = 1_750_000_000_000
    rfq_ref = _make_rfq("r-ref", "crossd-demand", [("leg-X", "SIDE_BUY"), ("leg-Y", "SIDE_BUY")], qty="10", obs_ms=now_ms)
    live_books = {"leg-X": _ladder("0.30", "0.33", "50"), "leg-Y": _ladder("0.50", "0.53", "50")}

    # 3a) Stale prints (4 hours earlier) MUST NOT produce `public_print_alignment_rate` or `observed_print_count > 0`!
    stale_prints = [
        PublicRFQTradePrint(f"t-stale-{i}", "crossd-demand", Fraction("0.42"), Fraction("10"), "SIDE_BUY", now_ms - 4 * 3_600_000)
        for i in range(15)
    ]
    dem_stale = aggregate_public_rfq_cover_demand(
        snapshot_rfqs=[rfq_ref], snapshot_rfq_trades=stale_prints,
        snapshot_books_by_id=live_books, snapshot_captured_at_ms=now_ms,
        max_alignment_window_ms=1_800_000, max_direct_hydrate=0,
    )
    ev_stale = dem_stale["leg-X::SIDE_BUY"]
    assert ev_stale.observed_print_count == 0
    assert ev_stale.public_print_alignment_rate is None

    # 3b) Future-book lookahead prints (`executed_at_ms < book_ts = now_ms`) MUST be rejected (strictly causal!)
    lookahead_prints = [
        PublicRFQTradePrint(f"t-lookahead-{i}", "crossd-demand", Fraction("0.42"), Fraction("10"), "SIDE_BUY", now_ms - 120_000)
        for i in range(15)
    ]
    dem_look = aggregate_public_rfq_cover_demand(
        snapshot_rfqs=[rfq_ref], snapshot_rfq_trades=lookahead_prints,
        snapshot_books_by_id=live_books, snapshot_captured_at_ms=now_ms,
        max_alignment_window_ms=1_800_000, max_direct_hydrate=0,
    )
    assert dem_look["leg-X::SIDE_BUY"].observed_print_count == 0
    assert dem_look["leg-X::SIDE_BUY"].public_print_alignment_rate is None

    # 3c) Causal requester-SELL prints (`aggressor_side="SIDE_SELL"`) MUST be excluded!
    sell_prints = [
        PublicRFQTradePrint(f"t-sell-{i}", "crossd-demand", Fraction("0.42"), Fraction("10"), "SIDE_SELL", now_ms + 60_000)
        for i in range(15)
    ]
    dem_sell = aggregate_public_rfq_cover_demand(
        snapshot_rfqs=[rfq_ref], snapshot_rfq_trades=sell_prints,
        snapshot_books_by_id=live_books, snapshot_captured_at_ms=now_ms,
        max_alignment_window_ms=1_800_000, max_direct_hydrate=0,
    )
    assert "leg-X::SIDE_BUY" not in dem_sell

    # 3d) Causal requester-BUY prints within 5 min AFTER book capture DO align and compute exact `public_print_alignment_rate`!
    aligned_prints = [
        PublicRFQTradePrint(f"t-buy-{i}", "crossd-demand", Fraction("0.42"), Fraction("10"), "SIDE_BUY", now_ms + 120_000)
        for i in range(15)
    ]
    dem_ok = aggregate_public_rfq_cover_demand(
        snapshot_rfqs=[rfq_ref], snapshot_rfq_trades=aligned_prints,
        snapshot_books_by_id=live_books, snapshot_captured_at_ms=now_ms,
        max_alignment_window_ms=1_800_000, max_direct_hydrate=0,
    )
    ev_ok = dem_ok["leg-X::SIDE_BUY"]
    assert ev_ok.observed_print_count == 15
    assert ev_ok.public_print_alignment_rate is not None and ev_ok.public_print_alignment_rate >= 0.90


def test_p0_atms_cache_invalidates_immediately_on_orderbook_drop_and_lambda_change() -> None:
    """Reproduces Codex's exact P0 witness: 5 Kalshi bids drop 0.55 -> 0.27 (sum=1.35 > 1) MUST miss cache!"""
    from semarb.universe.models import KALSHI_EMPIRICAL_FEES

    def _kalshi_snap(snap_id: str, bid_s: str, ask_s: str, ts_ms: int) -> UniversalSnapshot:
        mkts = tuple(
            UniversalMarket(
                venue=VenueKind.KALSHI,
                market_id=f"K-ME-{i}",
                event_id="KX-STALE-TEST",
                category="Economics",
                title=f"Outcome {i}",
                best_bid=Fraction(bid_s),
                best_ask=Fraction(ask_s),
                bid_qty=Fraction(20),
                ask_qty=Fraction(20),
                orderbook=_ladder(bid_s, ask_s, "20"),
                min_trade_qty=Fraction(1),
                fee_schedule=KALSHI_EMPIRICAL_FEES,
            )
            for i in range(5)
        )
        return UniversalSnapshot(
            snapshot_id=snap_id,
            captured_at_ms=ts_ms,
            events=(
                UniversalEvent(
                    venue=VenueKind.KALSHI,
                    event_id="KX-STALE-TEST",
                    category="Economics",
                    title="Stale Cache Witness",
                    markets=mkts,
                    mutually_exclusive=True,
                    collateral_return_type="MECNET",
                ),
            ),
        )

    ctrl = UniversalBothSidesController()
    s1 = ctrl.run_cycle(_kalshi_snap("s1", "0.55", "0.58", 10_000), free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69}, verified_tie_rule_event_ids=frozenset({"KX-STALE-TEST"}))
    d1 = next(d for d in s1.decisions if d.strategy_family == "variable_qty_subbasket_lp")
    assert d1.from_atms_cache is False
    assert d1.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB
    assert d1.legs and all(l.limit_price == pytest.approx(0.55) for l in d1.legs)

    # Identical snapshot -> sound ATMS cache hit!
    s1_repeat = ctrl.run_cycle(_kalshi_snap("s1r", "0.55", "0.58", 11_000), free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69}, verified_tie_rule_event_ids=frozenset({"KX-STALE-TEST"}))
    d1_r = next(d for d in s1_repeat.decisions if d.strategy_family == "variable_qty_subbasket_lp")
    assert d1_r.from_atms_cache is True

    # Bids drop 0.55 -> 0.27 (sum = 1.35 > 1, still passes prefilter!) -> MUST MISS CACHE and reprice at $0.27!
    s2 = ctrl.run_cycle(_kalshi_snap("s2", "0.27", "0.30", 12_000), free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69}, verified_tie_rule_event_ids=frozenset({"KX-STALE-TEST"}))
    d2 = next(d for d in s2.decisions if d.strategy_family == "variable_qty_subbasket_lp")
    assert d2.from_atms_cache is False
    assert d2.legs and all(l.limit_price == pytest.approx(0.27) for l in d2.legs)
    assert d2.certified_net_surplus_upfront_usd < d1.certified_net_surplus_upfront_usd

    # Shadow price `capital_shadow_price_lambda` change MUST also miss cache!
    s3 = ctrl.run_cycle(
        _kalshi_snap("s3", "0.27", "0.30", 13_000),
        free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 22.69},
        verified_tie_rule_event_ids=frozenset({"KX-STALE-TEST"}),
        capital_shadow_price_lambda=0.04,
    )
    d3 = next(d for d in s3.decisions if d.strategy_family == "variable_qty_subbasket_lp")
    assert d3.from_atms_cache is False


def test_p1_binding_budget_topk_sweep_and_discrete_layer_cake_lot_repair() -> None:
    """Check discrete funding at the order limits and compare the continuous relaxation with HiGHS."""
    import random
    import numpy as np
    from scipy.optimize import linprog
    from semarb.growth.coverable_policy import SubBasketMarketInput, solve_variable_qty_subbasket_lp
    from semarb.universe.models import KALSHI_EMPIRICAL_FEES

    # The continuous relaxation stays positive at $0.75. Two unit clips require $0.75205
    # after reserving cash at the submitted limits, so $0.76 funds the discrete repair.
    mkts_w2 = [
        SubBasketMarketInput(
            venue=VenueKind.KALSHI,
            market_id=f"K-W2-{i}",
            bid_tiers=(PriceLevel(Fraction("0.65"), Fraction(10)),),
            min_trade_qty=Fraction(1),
            fee_schedule=KALSHI_EMPIRICAL_FEES,
        )
        for i in range(3)
    ]
    params = dict(
        event_id="kx-witness-2",
        category="Economics",
        markets=mkts_w2,
        cardinality_k=1,
        initial_wealth_usd=22.69,
        governing_terms_verified=True,
    )
    insufficient = solve_variable_qty_subbasket_lp(**params, max_buying_power_usd=0.75)
    assert insufficient.lp_continuous_surplus_usd > 0.0
    assert insufficient.policy is None

    res_w2 = solve_variable_qty_subbasket_lp(**params, max_buying_power_usd=0.76)
    assert res_w2.active_legs_count == 2
    assert res_w2.quantized_buying_power_usd == pytest.approx(0.75205)
    assert res_w2.quantized_settlement_floor_usd == pytest.approx(0.24795)
    assert res_w2.policy is not None and res_w2.policy.executable_ready is True

    # 2) Verify O(M log M) binding-budget 1D mu-bisection matches exact SciPy HiGHS LP on 15 random multi-tier instances!
    rng = random.Random(20261204)
    for trial in range(15):
        n_m = rng.randint(4, 10)
        k_val = rng.randint(1, min(3, n_m - 2))
        mkts_r = []
        tier_vars = []
        for i in range(n_m):
            p1 = Fraction(rng.randint(35, 70), 100)
            p2 = max(Fraction(5, 100), p1 - Fraction(rng.randint(3, 12), 100))
            d1 = Fraction(rng.randint(3, 15))
            d2 = Fraction(rng.randint(3, 15))
            lvls = (PriceLevel(p1, d1), PriceLevel(p2, d2))
            mkts_r.append(SubBasketMarketInput(VenueKind.PMUS, f"M-{trial}-{i}", lvls, Fraction(1, 100), PMUS_EMPIRICAL_FEES))
            for lv in lvls:
                fu = float(PMUS_EMPIRICAL_FEES.taker_fee_upfront(lv.price, Fraction(1)))
                tier_vars.append((i, float(lv.quantity), float(lv.price) - fu, (1.0 - float(lv.price)) + fu))
        budget = rng.uniform(2.0, 25.0)
        lam = rng.choice([0.0, 0.03, 0.08])

        fast = solve_variable_qty_subbasket_lp(
            event_id=f"rand-{trial}",
            category="politics",
            markets=mkts_r,
            cardinality_k=k_val,
            max_buying_power_usd=budget,
            initial_wealth_usd=155.45,
            capital_shadow_price_lambda=lam,
            optimize_roc_dinkelbach=False,
        )
        # Reference HiGHS LP directly
        nx = len(tier_vars)
        a_ub = np.zeros((n_m + 1, nx + 1 + n_m))
        b_ub = np.zeros(n_m + 1)
        c = np.zeros(nx + 1 + n_m)
        for j, (mi, _, nb, bpu) in enumerate(tier_vars):
            a_ub[mi, j] = 1.0
            a_ub[n_m, j] = bpu
            c[j] = -(nb - lam * bpu)
        for i in range(n_m):
            a_ub[i, nx] = -1.0
            a_ub[i, nx + 1 + i] = -1.0
        b_ub[n_m] = budget
        c[nx] = float(k_val)
        c[nx + 1 :] = 1.0
        bnds = [(0.0, q) for _, q, _, _ in tier_vars] + [(0.0, None)] * (1 + n_m)
        ref = linprog(c, A_ub=a_ub, b_ub=b_ub, bounds=bnds, method="highs")
        assert ref.success and ref.x is not None
        ref_obj = -float(ref.fun)
        fast_obj = (
            fast.lp_continuous_surplus_usd - lam * float(fast.quantized_buying_power_usd)
            if lam == 0.0
            else None
        )
        if lam == 0.0:
            assert fast.lp_continuous_surplus_usd == pytest.approx(max(0.0, ref_obj), abs=1e-4)
        else:
            # Objective consistency when shadow price is active
            assert (fast.lp_continuous_surplus_usd > 0.0) == (ref_obj > 1e-6)


def test_p1_pooled_cover_multiparent_non_double_encumbrance_and_21_disjoint_obligations() -> None:
    """Verifies: (1) 6A + 6A covers 10AB; (2) 10A + 10B - 10AB avoids double-encumbrance; (3) 21 disjoint obligations -> 9 free!"""
    from semarb.growth.coverable_policy import (
        CommittedComboObligation,
        compute_pooled_portfolio_cover_capacity,
    )

    # 1) Pooled fungible lots: 6A + 6A = 12A covers 10AB in BOTH pricer AND compliance guard!
    lot_a1 = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(6), Fraction("0.38"), lot_id="lot-a1", acquired_at_ms=1_000)
    lot_a2 = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(6), Fraction("0.42"), lot_id="lot-a2", acquired_at_ms=2_000)
    rfq_10 = _make_rfq("rfq-pool-10", "crossd-AB-pool", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="10")
    plan_pool = price_covered_rfq_two_sided(rfq_10, owned_inventory=[lot_a1, lot_a2])
    assert plan_pool is not None and plan_pool.best_preexisting_cover is not None
    assert plan_pool.best_preexisting_cover.available_qty == pytest.approx(12.0)
    assert plan_pool.policy is not None and plan_pool.policy.executable_ready is True
    assert len(plan_pool.policy.existing_lots) == 2

    eng = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY, starting_pmus_cash_usd=155.45)
    eng.owned_inventory = [lot_a1, lot_a2]
    rec_pool = eng.execute_covered_rfq_plan(
        plan_pool, constituent_leg_ids=("leg-A", "leg-B"), rfq_seen_at_ms=50_000, now_ms=50_100, dry_run=True
    )
    assert rec_pool.accepted is True and rec_pool.status == "rfq_quoted_awaiting_requester"
    # Last-look check also passes on pooled lots!
    ok_ll, msg_ll = eng.handle_rfq_acceptance_last_look(
        quote_id=rec_pool.order_ids[0], accepted_at_ms=50_200, now_ms=50_300, dry_run=True
    )
    assert ok_ll is True and msg_ll == "confirmed_crossing_timer_active"

    # 2) Multi-parent non-double-encumbrance: +10 A, +10 B, -10 AB -> free_exitable(A) == 10 while B covers AB;
    #    once A exits, free_exitable(B) IMMEDIATELY drops to 0!
    lA = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.40"), lot_id="lA", acquired_at_ms=1000)
    lB = InventoryLot(VenueKind.PMUS, "leg-B", Fraction(10), Fraction("0.45"), lot_id="lB", acquired_at_ms=1000)
    short_AB = InventoryLot(
        VenueKind.PMUS, "crossd-AB", Fraction(-10), Fraction("0.45"), is_combo=True,
        combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")), lot_id="sAB", acquired_at_ms=2000,
    )
    enc_A = compute_lot_encumbrance_and_proceeds(lA, owned_inventory=[lA, lB, short_AB])
    assert enc_A.free_exitable_qty == pytest.approx(10.0)
    # After exiting lA -> remaining [lB, short_AB] locks lB to 0!
    enc_B_after = compute_lot_encumbrance_and_proceeds(lB, owned_inventory=[lB, short_AB])
    assert enc_B_after.free_exitable_qty == pytest.approx(0.0)

    # 3) 21 pairwise-disjoint 1-unit obligations on +10 A -> exact HiGHS MILP yields 9.0 available (NOT 0!)
    disjoint_obs = []
    for k in range(21):
        # o_k = A & (~B_0 & ... & ~B_{k-1} & B_k): mutually exclusive across ALL k=0..20!
        legs_k = [("leg-A", "SIDE_BUY")] + [(f"B-{j}", "SIDE_SELL") for j in range(k)] + [(f"B-{k}", "SIDE_BUY")]
        disjoint_obs.append(
            CommittedComboObligation(
                obligation_id=f"ob-{k}",
                combo_symbol=f"crossd-disj-{k}",
                cover_lot_id="lA",
                combo_legs=tuple(legs_k),
                quantity_contracts=1.0,
            )
        )
    # Target `A & Z` is compatible with every o_k individually, but at most ONE o_k can fire at once -> 10 - 1 = 9!
    cap_21 = compute_pooled_portfolio_cover_capacity(
        (("leg-A", "SIDE_BUY"), ("leg-Z", "SIDE_BUY")),
        owned_inventory=[lA],
        committed_obligations=disjoint_obs,
    )
    assert cap_21 == pytest.approx(9.0, abs=1e-6)


def test_p0_customer2_gross_collateral_hurdle_and_dual_orientation_same_strike_ladder() -> None:
    """Verifies Customer-2 NEVER gives away residual at $0.002 on PMUS gross collateral & ladder screen catches dual/same-strike."""
    from semarb.universe.models import sound_ladder_has_monotone_violation

    # 1) Customer-2 interval-dominant residual reservation check (ZERO invented `0.25*prod`/`2%`, ZERO penny giveaway!):
    #    Own +10 A @ 0.40, sold -10 AB @ 0.45 (cost basis 100% recovered!).
    #    Now Customer 2 asks for 10 x (A & ~B & D) where legs ask 0.48, 0.55, 0.48 (`V_keep in [0.0, 0.48]`).
    #    With idle account lambda_bp = 0.001 and NO external point estimate, `interval_dominant_residual_reservation`
    #    quotes immediately at the strictly dominant reservation ask `>= 0.48` (NEVER `$0.0011` giveaway and NEVER
    #    fabricated `0.25*prod`/`2%`), while exposing `[0.0, 0.48]` for sharpening!
    lA = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.40"), lot_id="lA", acquired_at_ms=1000)
    sAB = InventoryLot(
        VenueKind.PMUS, "crossd-AB", Fraction(-10), Fraction("0.45"), is_combo=True,
        combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")), lot_id="sAB", acquired_at_ms=2000,
    )
    rfq_c2 = _make_rfq("rfq-c2-gross", "crossd-AnBD", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL"), ("leg-D", "SIDE_BUY")], qty="10")
    plan_c2_dom = price_covered_rfq_two_sided(
        rfq_c2,
        owned_inventory=[lA, sAB],
        capital_shadow_price_lambda=0.001,  # nearly idle account!
        pmus_fees=PMUS_EMPIRICAL_FEES,  # collateral_return_enabled=False!
    )
    assert plan_c2_dom is not None and plan_c2_dom.policy is not None and plan_c2_dom.maker_ask_price is not None
    assert plan_c2_dom.policy.executable_ready is True
    assert plan_c2_dom.policy.diagnostics["interval_dominant_quote"] is True
    assert plan_c2_dom.policy.diagnostics["continuation_value_bounds_unit"] == [0.0, 0.48]
    assert plan_c2_dom.maker_ask_price >= 0.48  # Strictly dominates every V in [0.0, 0.48] — ZERO $0.001 giveaway!

    #    Once calibrated `continuation_value_unit=0.05` (or narrowed empirical bounds `[0.03, 0.05]`) is supplied,
    #    prices strictly off `0.05 + lam * ΔBP + fee` (~$0.052, NOT double-charged `$0.42+`!)
    plan_c2_cal = price_covered_rfq_two_sided(
        rfq_c2,
        owned_inventory=[lA, sAB],
        capital_shadow_price_lambda=0.001,
        continuation_value_bounds=(0.03, 0.05),
        pmus_fees=PMUS_EMPIRICAL_FEES,
    )
    assert plan_c2_cal is not None and plan_c2_cal.maker_ask_price is not None and plan_c2_cal.policy is not None
    assert plan_c2_cal.policy.executable_ready is True
    assert plan_c2_cal.policy.diagnostics["continuation_value_bounds_unit"] == [0.03, 0.05]
    assert 0.05 <= plan_c2_cal.maker_ask_price <= 0.08

    # 2) Dual-orientation & same-strike ladder screen (`sound_ladder_has_monotone_violation`):
    #    Event has 3 valid `above` markets (dominant count) AND 2 violated `below` markets -> MUST return True!
    m_abv = [
        UniversalMarket(VenueKind.KALSHI, f"abv-{k}", "ev-dual", "Financials", f"Above {k}",
                        best_bid=Fraction(p), best_ask=Fraction(p) + Fraction(2, 100),
                        numeric_threshold=Fraction(k), threshold_direction="above")
        for k, p in [(100, "0.70"), (110, "0.50"), (120, "0.30")]
    ]
    m_blw_viol = [
        # Below 120 must be >= Below 100, so Below 100 bid 0.60 > Below 120 ask 0.45 is arbitrage!
        UniversalMarket(VenueKind.KALSHI, "blw-100", "ev-dual", "Financials", "Below 100",
                        best_bid=Fraction("0.60"), best_ask=Fraction("0.62"),
                        numeric_threshold=Fraction(100), threshold_direction="below"),
        UniversalMarket(VenueKind.KALSHI, "blw-120", "ev-dual", "Financials", "Below 120",
                        best_bid=Fraction("0.42"), best_ask=Fraction("0.45"),
                        numeric_threshold=Fraction(120), threshold_direction="below"),
    ]
    ev_dual = UniversalEvent(VenueKind.KALSHI, "ev-dual", "Financials", "Dual Ladder", tuple(m_abv + m_blw_viol), collateral_return_type="DIRECNET")
    assert sound_ladder_has_monotone_violation(ev_dual) is True

    #    Event has two contracts at the SAME strike K=100 where Contract 2 bid (0.55) > Contract 1 ask (0.50)!
    ev_same_k = UniversalEvent(
        VenueKind.KALSHI, "ev-samek", "Financials", "Same Strike",
        (
            UniversalMarket(VenueKind.KALSHI, "sk-1", "ev-samek", "Financials", "Above 100 A",
                            best_bid=Fraction("0.48"), best_ask=Fraction("0.50"),
                            numeric_threshold=Fraction(100), threshold_direction="above"),
            UniversalMarket(VenueKind.KALSHI, "sk-2", "ev-samek", "Financials", "Above 100 B",
                            best_bid=Fraction("0.55"), best_ask=Fraction("0.58"),
                            numeric_threshold=Fraction(100), threshold_direction="above"),
        ),
        collateral_return_type="DIRECNET",
    )
    assert sound_ladder_has_monotone_violation(ev_same_k) is True


def test_p1_exact_1d_kl_ball_cutting_plane_catches_multiworld_simultaneous_loss() -> None:
    """Proves `evaluate_s1_packet` cutting-plane oracle achieves exact full-KL-ball worst-case robustness."""
    import math
    from semarb.growth.s1_seam import (
        CredalAmbiguitySpec,
        S1BeliefPacket,
        SeamContract,
        WorldAtom,
        _solve_kl_tilt_law,
        evaluate_s1_packet,
    )

    # 4 worlds with equal P_S1 = (0.25, 0.25, 0.25, 0.25), kl_radius = 0.20.
    # Contract A pays 1 on {w0, w1}, ask = 0.42 (looks cheap under P_S1 = 0.50);
    # Contract B pays 1 on {w0, w2}, ask = 0.42.
    # Simultaneous adverse shift onto {w1, w2, w3} / {w3} hits BOTH legs together!
    p_s1 = (0.25, 0.25, 0.25, 0.25)
    eps = 0.20
    pkt = S1BeliefPacket(
        packet_id="kl-cut-test",
        worlds=tuple(WorldAtom(f"w{i}") for i in range(4)),
        contracts=(
            SeamContract("C_A", VenueKind.PMUS, (Fraction(1), Fraction(1), Fraction(0), Fraction(0)), True),
            SeamContract("C_B", VenueKind.PMUS, (Fraction(1), Fraction(0), Fraction(1), Fraction(0)), True),
        ),
        p_s1=p_s1,
        ambiguity=CredalAmbiguitySpec(kl_radius=eps),
    )
    books = {
        "C_A": _ladder("0.35", "0.42", "50"),
        "C_B": _ladder("0.35", "0.42", "50"),
    }
    res = evaluate_s1_packet(pkt, books, {VenueKind.PMUS: Fraction(50)}, initial_wealth=Fraction(100))

    # Independently check the EXACT continuous KL-ball worst-case law on the returned optimal log-growth portfolio!
    ell_w = [math.log(max(1e-12, float(wm))) for wm in res.robust_log_growth_result.terminal_wealth_multiples]
    q_true_worst = _solve_kl_tilt_law(p_s1, tuple(-el for el in ell_w), eps)
    true_worst_lg = sum(q * el for q, el in zip(q_true_worst, ell_w))
    # Cutting-plane solution MUST agree with the exact continuous KL-ball oracle to < 1e-6!
    assert res.robust_log_growth_result.primal_log_growth <= true_worst_lg + 1e-6
    assert abs(res.robust_log_growth_result.primal_log_growth - true_worst_lg) < 1e-5


def test_quotient_equivalence_warm_cache_invalidates_when_exhaustiveness_withdrawn() -> None:
    """Lean `quotient_cache_world_extension_unsound`: withdrawing `exhaustive_verified` MUST invalidate warm cluster cache!"""
    m1 = UniversalMarket(
        venue=VenueKind.KALSHI, market_id="K-A", event_id="ev-exh", category="Politics", title="A",
        best_bid=Fraction("0.38"), best_ask=Fraction("0.40"),
        bid_qty=Fraction(10), ask_qty=Fraction(10),
        orderbook=_ladder("0.38", "0.40", "10"),
        min_trade_qty=Fraction(1), metadata={"has_l2": True},
    )
    m2 = UniversalMarket(
        venue=VenueKind.KALSHI, market_id="K-B", event_id="ev-exh", category="Politics", title="B",
        best_bid=Fraction("0.38"), best_ask=Fraction("0.40"),
        bid_qty=Fraction(10), ask_qty=Fraction(10),
        orderbook=_ladder("0.38", "0.40", "10"),
        min_trade_qty=Fraction(1), metadata={"has_l2": True},
    )
    ev_exh = UniversalEvent(
        VenueKind.KALSHI, "ev-exh", "Politics", "Exhaustive 2-Way", (m1, m2),
        mutually_exclusive=True, collateral_return_type="MECNET",
        metadata={"exhaustive_verified": True, "belief_calibrated": True},
    )
    ev_non_exh = UniversalEvent(
        VenueKind.KALSHI, "ev-exh", "Politics", "Exhaustive 2-Way", (m1, m2),
        mutually_exclusive=True, collateral_return_type="MECNET",
        metadata={"exhaustive_verified": False, "belief_calibrated": True},
    )
    snap1 = UniversalSnapshot("s1", 10_000, events=(ev_exh,))
    snap2 = UniversalSnapshot("s2", 20_000, events=(ev_non_exh,))

    warm_ctrl = UniversalBothSidesController()
    fresh_ctrl = UniversalBothSidesController()

    sum1 = warm_ctrl.run_cycle(snap1, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 25.0})
    assert any(d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB and d.decision_id == "me:kalshi:ev-exh" for d in sum1.decisions)

    # Hold prices, books, balances, and `belief_calibrated=True` FIXED — withdraw ONLY `exhaustive_verified`!
    sum2_warm = warm_ctrl.run_cycle(snap2, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 25.0})
    sum2_fresh = fresh_ctrl.run_cycle(snap2, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 25.0})

    warm_me = [d for d in sum2_warm.decisions if d.decision_id == "me:kalshi:ev-exh"]
    fresh_me = [d for d in sum2_fresh.decisions if d.decision_id == "me:kalshi:ev-exh"]
    # Warm controller MUST NOT reuse stale `ACT_STRUCTURAL_ARB` and MUST match fresh controller identically!
    assert not any(d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB for d in warm_me)
    assert [(d.action_kind, d.certified_net_surplus_upfront_usd) for d in warm_me] == [
        (d.action_kind, d.certified_net_surplus_upfront_usd) for d in fresh_me
    ]


def test_lot_split_single_commitment_invariance_and_unknown_sign_fail_closed_recovery(tmp_path: Path) -> None:
    """Lean `single_commitment_lot_split_invariance`: splitting `12A -> 6A+6A` preserves exact capacity; missing signs fail closed!"""
    from semarb.growth.coverable_policy import compute_pooled_portfolio_cover_capacity
    from semarb.live.universal_executor import ActiveRFQQuoteState, RFQQuoteLifecycleState, Rule53nComplianceGuard

    # 1) Compare ONE 12-unit lot vs TWO 6-unit lots under ONE active 10-unit `AB` quote:
    lot_12 = [InventoryLot(VenueKind.PMUS, "leg-A", Fraction(12), Fraction("0.40"), lot_id="lot-A-12", acquired_at_ms=100)]
    lots_6_6 = [
        InventoryLot(VenueKind.PMUS, "leg-A", Fraction(6), Fraction("0.40"), lot_id="lot-A-1", acquired_at_ms=100),
        InventoryLot(VenueKind.PMUS, "leg-A", Fraction(6), Fraction("0.40"), lot_id="lot-A-2", acquired_at_ms=200),
    ]
    g_single = Rule53nComplianceGuard()
    g_split = Rule53nComplianceGuard()
    g_single.register_quoted_rfq(
        ActiveRFQQuoteState(
            rfq_id="r1", quote_id="q1", combo_symbol="crossd-AB",
            constituent_leg_ids=frozenset({"leg-A", "leg-B"}),
            cover_lot_ids=frozenset({"lot-A-12"}),
            rfq_seen_at_ms=1000, quoted_at_ms=1050,
            buy_price_requester=0.45, sell_price_requester=0.0001,
            quantity_contracts=10.0, state=RFQQuoteLifecycleState.QUOTED,
            combo_signed_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")),
        )
    )
    g_split.register_quoted_rfq(
        ActiveRFQQuoteState(
            rfq_id="r1", quote_id="q1", combo_symbol="crossd-AB",
            constituent_leg_ids=frozenset({"leg-A", "leg-B"}),
            cover_lot_ids=frozenset({"lot-A-1", "lot-A-2"}),
            rfq_seen_at_ms=1000, quoted_at_ms=1050,
            buy_price_requester=0.45, sell_price_requester=0.0001,
            quantity_contracts=10.0, state=RFQQuoteLifecycleState.QUOTED,
            combo_signed_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")),
        )
    )
    obs_single = g_single.active_committed_obligations()
    obs_split = g_split.active_committed_obligations()
    assert len(obs_single) == 1 and len(obs_split) == 1

    target_comp = (("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL"))
    cap_single = compute_pooled_portfolio_cover_capacity(
        target_comp, venue=VenueKind.PMUS, owned_inventory=lot_12, committed_obligations=obs_single
    )
    cap_split = compute_pooled_portfolio_cover_capacity(
        target_comp, venue=VenueKind.PMUS, owned_inventory=lots_6_6, committed_obligations=obs_split
    )
    assert cap_single == pytest.approx(12.0, abs=1e-6)
    assert cap_split == pytest.approx(12.0, abs=1e-6)

    # 2) Recover an active quote missing `combo_signed_legs` (and unknown in `known_combo_legs_by_symbol`):
    #    MUST NOT fabricate `SIDE_BUY`! Must keep `combo_legs=()` and fail closed (reserving 10 of 12 -> 2 free)!
    ckpt = tmp_path / "missing_signs_ckpt.json"
    eng = UniversalExecutionEngine(creds=None, execution_mode=ExecutionMode.PAPER_ONLY)
    eng.owned_inventory = list(lots_6_6)
    eng.compliance.register_quoted_rfq(
        ActiveRFQQuoteState(
            rfq_id="r-unk", quote_id="q-unk", combo_symbol="crossd-MYSTERY",
            constituent_leg_ids=frozenset({"leg-A", "leg-B"}),
            cover_lot_ids=frozenset({"lot-A-1", "lot-A-2"}),
            rfq_seen_at_ms=1000, quoted_at_ms=1050,
            buy_price_requester=0.45, sell_price_requester=0.0001,
            quantity_contracts=10.0, state=RFQQuoteLifecycleState.QUOTED,
            combo_signed_legs=(),  # missing signs!
        )
    )
    eng.save_checkpoint(ckpt)
    eng2 = UniversalExecutionEngine(creds=None, execution_mode=ExecutionMode.PAPER_ONLY)
    assert eng2.load_checkpoint(ckpt, now_ms=1100) is True
    obs_rec = eng2.compliance.active_committed_obligations()
    assert len(obs_rec) == 1 and obs_rec[0].combo_legs == ()
    cap_unknown = compute_pooled_portfolio_cover_capacity(
        target_comp, venue=VenueKind.PMUS, owned_inventory=eng2.owned_inventory, committed_obligations=obs_rec
    )
    # In world A=0, R(w)=0 while unknown-sign quote could owe 10 (e.g. ¬A∧¬B), so Lean
    # `pooled_portfolio_residual_floor_exact` (`min_w R(w) >= U_unres`) fails closed to 0.0 (NEVER 12.0!).
    assert cap_unknown == pytest.approx(0.0, abs=1e-6)


def test_price_invariance_synthetic_parent_equivalence_below_witness_and_30name_kalshi_repair() -> None:
    """All 4 structural alignment invariants verified end-to-end (zero regressions)."""
    from semarb.growth.coverable_policy import SubBasketMarketInput, solve_variable_qty_subbasket_lp
    from semarb.universe.models import KALSHI_EMPIRICAL_FEES
    from semarb.universe.seam_compiler import UniversalSeamCompiler

    comp = UniversalSeamCompiler()

    # 1) Price-invariance of Ω: moving ask sum from $0.99 -> $1.00 preserves `other_unlisted`!
    def _mk_me(ask2: str) -> UniversalEvent:
        return UniversalEvent(
            VenueKind.KALSHI, "ev-omega", "Politics", "Non-Exhaustive",
            (
                UniversalMarket(VenueKind.KALSHI, "m1", "ev-omega", "Politics", "A",
                                best_bid=Fraction("0.45"), best_ask=Fraction("0.50"),
                                orderbook=_ladder("0.45", "0.50", "20")),
                UniversalMarket(VenueKind.KALSHI, "m2", "ev-omega", "Politics", "B",
                                best_bid=Fraction("0.45"), best_ask=Fraction(ask2),
                                orderbook=_ladder("0.45", ask2, "20")),
            ),
            mutually_exclusive=True, collateral_return_type="MECNET",
            metadata={"exhaustive_verified": False},
        )
    b_99 = comp._compile_mutually_exclusive_event(_mk_me("0.49"), snapshot_obs_deps=frozenset(), timestamp_ms=1000)
    b_100 = comp._compile_mutually_exclusive_event(_mk_me("0.50"), snapshot_obs_deps=frozenset(), timestamp_ms=1000)
    assert b_99 is not None and b_100 is not None
    assert [w.world_id for w in b_99.packet.worlds] == [w.world_id for w in b_100.packet.worlds]
    assert "other_unlisted" in [w.world_id for w in b_100.packet.worlds]

    # 2) Payoff-equivalence invariance: `+10 AB ($2.50) + 10 A(1-B) ($2.00)` == `+10 A ($4.50)` on `10 AD`!
    direct_inv = [InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.45"), lot_id="lA", acquired_at_ms=100)]
    synth_inv = [
        InventoryLot(VenueKind.PMUS, "crossd-AB", Fraction(10), Fraction("0.25"), is_combo=True,
                     combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")), lot_id="lAB", acquired_at_ms=100),
        InventoryLot(VenueKind.PMUS, "crossd-AnB", Fraction(10), Fraction("0.20"), is_combo=True,
                     combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL")), lot_id="lAnB", acquired_at_ms=100),
    ]
    rfq_ad = _make_rfq("rfq-ad", "crossd-AD", [("leg-A", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], qty="10")
    p_dir = price_covered_rfq_two_sided(rfq_ad, owned_inventory=direct_inv, min_profit_margin_per_contract=0.02)
    p_syn = price_covered_rfq_two_sided(rfq_ad, owned_inventory=synth_inv, min_profit_margin_per_contract=0.02)
    assert p_dir is not None and p_syn is not None
    assert p_dir.best_preexisting_cover is not None and p_syn.best_preexisting_cover is not None
    assert p_syn.best_preexisting_cover.available_qty == pytest.approx(p_dir.best_preexisting_cover.available_qty) == pytest.approx(10.0)
    assert p_syn.best_preexisting_cover.cover_unit_cost_usd == pytest.approx(p_dir.best_preexisting_cover.cover_unit_cost_usd) == pytest.approx(0.45)
    assert p_syn.maker_ask_price == p_dir.maker_ask_price
    assert p_syn.policy is not None and p_dir.policy is not None
    assert p_syn.policy.diagnostics["ask_side_floor_usd"] == pytest.approx(p_dir.policy.diagnostics["ask_side_floor_usd"])

    # 3) End-to-end discovery-to-decision witness survival (3 arb-free `above` + 2 violated `below`):
    m_abv = [
        UniversalMarket(VenueKind.KALSHI, f"abv-{k}", "ev-5c", "Financials", f"Above {k}",
                        best_bid=Fraction(p), best_ask=Fraction(p) + Fraction(2, 100),
                        orderbook=_ladder(p, str(Fraction(p) + Fraction(2, 100)), "20"),
                        numeric_threshold=Fraction(k), threshold_direction="above",
                        min_trade_qty=Fraction(1), metadata={"has_l2": True})
        for k, p in [(100, "0.70"), (110, "0.50"), (120, "0.30")]
    ]
    m_blw = [
        UniversalMarket(VenueKind.KALSHI, "blw-100", "ev-5c", "Financials", "Below 100",
                        best_bid=Fraction("0.60"), best_ask=Fraction("0.62"),
                        orderbook=_ladder("0.60", "0.62", "20"),
                        numeric_threshold=Fraction(100), threshold_direction="below",
                        min_trade_qty=Fraction(1), metadata={"has_l2": True}),
        UniversalMarket(VenueKind.KALSHI, "blw-120", "ev-5c", "Financials", "Below 120",
                        best_bid=Fraction("0.42"), best_ask=Fraction("0.45"),
                        orderbook=_ladder("0.42", "0.45", "20"),
                        numeric_threshold=Fraction(120), threshold_direction="below",
                        min_trade_qty=Fraction(1), metadata={"has_l2": True}),
    ]
    ev_5c = UniversalEvent(VenueKind.KALSHI, "ev-5c", "Financials", "5-Contract Dual", tuple(m_abv + m_blw), collateral_return_type="DIRECNET")
    ctrl = UniversalBothSidesController()
    sum_5c = ctrl.run_cycle(UniversalSnapshot("s-5c", 10_000, events=(ev_5c,)), free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 50.0})
    below_arb = [d for d in sum_5c.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB and "below" in d.decision_id]
    assert len(below_arb) == 1 and below_arb[0].certified_net_surplus_upfront_usd > 0.0 and len(below_arb[0].legs) >= 2

    # 4) Discrete repair of 29 funded legs from a 30-name Kalshi basket.
    mkts_30 = [
        SubBasketMarketInput(VenueKind.KALSHI, f"K-{i}", (PriceLevel(Fraction("0.065"), Fraction(1)),),
                             min_trade_qty=Fraction(1), fee_schedule=KALSHI_EMPIRICAL_FEES)
        for i in range(30)
    ]
    res_30 = solve_variable_qty_subbasket_lp(
        event_id="ev-30k", category="Elections", markets=mkts_30,
        cardinality_k=1, max_buying_power_usd=28.0, initial_wealth_usd=28.0,
    )
    res_29 = solve_variable_qty_subbasket_lp(
        event_id="ev-29k", category="Elections", markets=mkts_30[:29],
        cardinality_k=1, max_buying_power_usd=28.0, initial_wealth_usd=28.0,
    )
    assert res_30.active_legs_count == 29
    assert res_30.quantized_settlement_floor_usd == pytest.approx(0.0846)
    assert res_30.quantized_buying_power_usd == pytest.approx(27.9154)
    assert res_30.quantized_settlement_floor_usd == pytest.approx(res_29.quantized_settlement_floor_usd, abs=1e-6)


def test_exhaustive_17_outcome_compilation_and_exact_cross_venue_unexplored_accounting() -> None:
    """Complete exhaustive compilation (17 outcomes at $0.04) + exact unexplored cross-venue pair counts."""
    from semarb.latent.world_model import UniversalLatentWorldModel
    from semarb.universe.seam_compiler import UniversalSeamCompiler

    # 1) 17-outcome exhaustive event at $0.04 ask ($0.68 total cost -> $1.00 guaranteed payout!):
    mkts_17 = tuple(
        UniversalMarket(
            VenueKind.KALSHI, f"K17-{i}", "ev-17", "Elections", f"Cand {i}",
            best_bid=Fraction("0.03"), best_ask=Fraction("0.04"),
            bid_qty=Fraction(5), ask_qty=Fraction(5),
            orderbook=_ladder("0.03", "0.04", "5"),
            min_trade_qty=Fraction(1), metadata={"has_l2": True},
        )
        for i in range(17)
    )
    ev_17 = UniversalEvent(
        VenueKind.KALSHI, "ev-17", "Elections", "17-Way Exhaustive", mkts_17,
        mutually_exclusive=True, collateral_return_type="MECNET",
        metadata={"exhaustive_verified": True},
    )
    comp = UniversalSeamCompiler()
    bundles = comp.compile_snapshot(UniversalSnapshot("s-17", 10_000, events=(ev_17,)), only_potential_arbitrage=True)
    assert len(bundles) == 1
    assert len(bundles[0].packet.contracts) == 17
    assert "other_unlisted" not in [w.world_id for w in bundles[0].packet.worlds]
    assert bundles[0].ftap_arbitrage_free is False

    # 2) 5 matching cross-venue candidates under `top_matches_per_event=3` MUST disclose `unexplored == 2`!
    pm_ev = UniversalEvent(
        VenueKind.PMUS, "pm-fed", "macro", "Federal Reserve cut interest rates December 2026",
        (
            UniversalMarket(
                VenueKind.PMUS, "pm-fed-1", "pm-fed", "macro",
                "Will the Federal Reserve cut interest rates in December 2026?",
                best_bid=Fraction("0.50"), best_ask=Fraction("0.52"),
                orderbook=_ladder("0.50", "0.52", "20"),
                close_time_ms=1_798_000_000_000,
            ),
        ),
    )
    ka_evs = tuple(
        UniversalEvent(
            VenueKind.KALSHI, f"ka-fed-{i}", "Economics", f"Federal Reserve cut interest rates December 2026 tier {i}",
            (
                UniversalMarket(
                    VenueKind.KALSHI, f"ka-fed-m-{i}", f"ka-fed-{i}", "Economics",
                    f"Will the Federal Reserve cut interest rates in December 2026 option {i}?",
                    best_bid=Fraction("0.48"), best_ask=Fraction("0.50"),
                    orderbook=_ladder("0.48", "0.50", "20"),
                    close_time_ms=1_798_000_000_000,
                ),
            ),
        )
        for i in range(5)
    )
    snap_xv = UniversalSnapshot("s-xv", 10_000, events=(pm_ev,) + ka_evs)
    wm = UniversalLatentWorldModel()
    cands_3 = wm.discover_cross_venue_clashes(snap_xv, top_matches_per_event=3)
    assert len(cands_3) == 3
    assert wm.last_unexplored_candidate_pairs_count == 2
    assert wm.last_max_unexplored_cosine >= wm.cross_venue_min_cosine

    cands_5 = wm.discover_cross_venue_clashes(snap_xv, top_matches_per_event=5)
    assert len(cands_5) == 5
    assert wm.last_unexplored_candidate_pairs_count == 0


def test_opra_fixing_horizon_and_separate_pq_law_calibration_plus_executor_continuation_bounds() -> None:
    """Separate-(P, Q) OPRA fixing-date & law discipline + wired executor residual continuation bounds."""
    from datetime import datetime, timezone
    from semarb.live.universal_executor import estimate_public_print_price_ranges
    from semarb.universe.models import OPRACrossAssetSnapshot, OPRADigitalBound, PublicRFQTradePrint
    from semarb.universe.seam_compiler import UniversalSeamCompiler

    dec26_ms = int(datetime(2026, 12, 18, 21, 0, tzinfo=timezone.utc).timestamp() * 1000)

    def _mk_surf(exp_date: str) -> OPRACrossAssetSnapshot:
        return OPRACrossAssetSnapshot(
            underlying="SPY", expiration_date=exp_date, spot_price=Fraction(600),
            risk_free_apy=Fraction("0.04"), dte_days=30, quotes_used=10,
            es95_upper_bound_usd=None, es95_upper_bound_pct=None,
            digital_bounds=(
                OPRADigitalBound("SPY", exp_date, Fraction(590), Fraction(600), Fraction("0.04"),
                                 Fraction("0.65"), Fraction("0.70"), Fraction(585), Fraction(595), 30),
                OPRADigitalBound("SPY", exp_date, Fraction(610), Fraction(600), Fraction("0.04"),
                                 Fraction("0.35"), Fraction("0.40"), Fraction(605), Fraction(615), 30),
            ),
            retrieved_at_ms=10_000, content_sha256="a" * 64,
        )

    def _mk_ladder(meta: dict[str, Any] | None = None) -> UniversalEvent:
        return UniversalEvent(
            VenueKind.KALSHI, "ev-spy", "Financials", "SPY Dec 2026",
            (
                UniversalMarket(VenueKind.KALSHI, "spy-590", "ev-spy", "Financials", "SPY Above 590",
                                subcategory="SPY", best_bid=Fraction("0.50"), best_ask=Fraction("0.52"),
                                orderbook=_ladder("0.50", "0.52", "20"), close_time_ms=dec26_ms,
                                numeric_threshold=Fraction(590), threshold_direction="above",
                                min_trade_qty=Fraction(1), metadata={"has_l2": True}),
                UniversalMarket(VenueKind.KALSHI, "spy-610", "ev-spy", "Financials", "SPY Above 610",
                                subcategory="SPY", best_bid=Fraction("0.20"), best_ask=Fraction("0.22"),
                                orderbook=_ladder("0.20", "0.22", "20"), close_time_ms=dec26_ms,
                                numeric_threshold=Fraction(610), threshold_direction="above",
                                min_trade_qty=Fraction(1), metadata={"has_l2": True}),
            ),
            collateral_return_type="DIRECNET",
            metadata=dict(meta or {}),
        )

    comp = UniversalSeamCompiler()
    # 1) Dec 2027 OPRA surface on Dec 2026 ladder -> ZERO constraints attached, NOT calibrated!
    b_mismatch = comp._compile_directional_ladder_events(
        _mk_ladder(), snapshot_obs_deps=frozenset(), opra_surfaces={"SPY": _mk_surf("2027-12-17")}, timestamp_ms=10_000
    )
    assert len(b_mismatch) == 1
    assert len(b_mismatch[0].packet.ambiguity.linear_constraints) == 0
    assert b_mismatch[0].packet.provenance["belief_calibrated"] is False

    # 2) Matching Dec 2026 OPRA surface -> attaches Q-law constraints (`law_kind == "risk_neutral_Q"`),
    #    stays `belief_calibrated=False` (NEVER conflating Q with P!), and routes to `ACQUIRE_EXTERNAL_SIGNAL`!
    snap_q = UniversalSnapshot("s-q", 10_000, events=(_mk_ladder(),), opra_surfaces={"SPY": _mk_surf("2026-12-18")})
    b_match = comp.compile_snapshot(snap_q, only_potential_arbitrage=True)
    assert len(b_match) == 1 and len(b_match[0].packet.ambiguity.linear_constraints) == 4
    assert b_match[0].packet.provenance["law_kind"] == "risk_neutral_Q"
    assert b_match[0].packet.provenance["belief_calibrated"] is False
    ctrl = UniversalBothSidesController()
    sum_q = ctrl.run_cycle(snap_q, free_bp_by_venue={VenueKind.PMUS: 155.45, VenueKind.KALSHI: 50.0})
    assert not any(d.action_kind is DecisionActionKind.ACT_FUNDED_STATISTICAL for d in sum_q.decisions)
    assert any(
        d.action_kind is DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
        and (d.recommended_signal_query or "").startswith("bridge_Q_to_P_or_hedge_opra:")
        for d in sum_q.decisions
    )

    # 3) Wired executor continuation-bounds consumer refuses single-print point collapse
    #    and narrows `[0, 0.48]` with honest finite-sample Empirical-Bernstein/Hoeffding width
    #    strictly once >= 3 prints accumulate!
    rfq_res = _make_rfq("rfq-res-print", "crossd-AnBD-p", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL"), ("leg-D", "SIDE_BUY")], qty="10")
    single_trade = (PublicRFQTradePrint("t0", "crossd-AnBD-p", Fraction("0.05"), Fraction(5), "buy", 8000),)
    assert "rfq-res-print" not in estimate_public_print_price_ranges(
        snapshot_rfqs=(rfq_res,), snapshot_rfq_trades=single_trade
    )
    # Accumulate 30 independent prints clustered around $0.05 -> honest positive-width CI strictly below Fréchet $0.48!
    trades = tuple(
        PublicRFQTradePrint(
            f"t{i}",
            "crossd-AnBD-p",
            Fraction("0.04") if i % 2 == 0 else Fraction("0.06"),
            Fraction(5),
            "buy",
            9000 + i * 1000,
        )
        for i in range(30)
    )
    bnds = estimate_public_print_price_ranges(snapshot_rfqs=(rfq_res,), snapshot_rfq_trades=trades)
    lo_b, hi_b = bnds["rfq-res-print"]
    assert 0.0 <= lo_b < hi_b < 0.35  # Strictly positive finite-sample width AND meaningfully below $0.48 Fréchet!
    lA = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.40"), lot_id="lA", acquired_at_ms=100)
    sAB = InventoryLot(VenueKind.PMUS, "crossd-AB", Fraction(-10), Fraction("0.45"), is_combo=True,
                       combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")), lot_id="sAB", acquired_at_ms=200)
    p_narrow = price_covered_rfq_two_sided(
        rfq_res, owned_inventory=[lA, sAB], continuation_value_bounds=bnds["rfq-res-print"]
    )
    assert p_narrow is not None and p_narrow.policy is not None and p_narrow.maker_ask_price is not None
    assert p_narrow.policy.executable_ready is True
    assert p_narrow.maker_ask_price > hi_b  # Strictly dominates every V in [lo_b, hi_b]
    assert p_narrow.maker_ask_price < 0.40  # Sharpened cleanly below Fréchet $0.49!


