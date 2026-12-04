"""Comprehensive verification suite for Pillar 7 (`coverable_policy.py`) & Stage 3 (`universal_executor.py`).

Tests every Lean-verified theorem realization, exact verified PMUS `/v2/orders` & `/v1/rfqs/quotes`
API payloads, hard CFTC Rule 5.3(n)(ii)-(vii) information-barrier state machine, deduplicated
cash-reconciled `MonetaryScoreboard`, Pillar 6 `ActionConditionalEProcess` auto-halt, and WebApp export.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path

import pytest

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.coverable_policy import (
    CalibrationKind,
    ConcreteOrderLeg,
    FundedPolicy,
    InventoryLot,
    LotActionKind,
    PartialFillContingency,
    SubBasketMarketInput,
    build_price_driven_disagreement_query,
    evaluate_lot_continuation_actions,
    price_covered_rfq_two_sided,
    solve_variable_qty_subbasket_lp,
)
from semarb.live.auth import ExecutionMode
from semarb.live.execution_state import OrderLifecycleState
from semarb.live.universal_executor import (
    MonetaryScoreboard,
    RFQQuoteLifecycleState,
    Rule53nComplianceGuard,
    Rule53nComplianceViolation,
    UniversalExecutionEngine,
    build_pmus_rfq_quote_payload,
    build_pmus_v2_order_payload,
    parse_pmus_v2_order_response,
)
from semarb.live.webapp import build_dashboard_payload
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    LiveRFQLeg,
    LiveRFQObservation,
    PMUS_EMPIRICAL_FEES,
)


def _bid_ladder(*levels: tuple[str, str]) -> OrderBookLadder:
    return OrderBookLadder(
        bids=tuple(PriceLevel(price=Fraction(p), quantity=Fraction(q)) for p, q in levels),
        asks=(),
    )


def _full_ladder(bid: str, ask: str, qty: str = "100") -> OrderBookLadder:
    return OrderBookLadder(
        bids=(PriceLevel(price=Fraction(bid), quantity=Fraction(qty)),),
        asks=(PriceLevel(price=Fraction(ask), quantity=Fraction(qty)),),
    )


# --------------------------------------------------------------------------- #
# 1. Pillar 7 Math Realization Tests
# --------------------------------------------------------------------------- #


def test_funded_policy_single_policy_invariants_and_zero_qty_block() -> None:
    """Single-Policy Reconstruction: floor <= EV, log-growth <= log(1 + EV/W_0), qty > 0 enforced."""
    with pytest.raises(ValueError, match="quantity > 0"):
        ConcreteOrderLeg(
            venue=VenueKind.PMUS,
            instrument_id="m1",
            side="buy_yes",
            quantity=Fraction(0),
            limit_price=Fraction("0.50"),
            post_only=False,
        )

    leg_half = ConcreteOrderLeg(
        venue=VenueKind.PMUS,
        instrument_id="coin-flip",
        side="buy_yes",
        quantity=Fraction(50),
        limit_price=Fraction("0.50"),
        post_only=False,
        buying_power_usd=Fraction(50),
    )
    # Lean witness: double on win (+50), lose half on loss (-25) at f = 0.5 -> EV = +12.5, log-growth > 0!
    pol_half = FundedPolicy.from_scenario_payoffs(
        policy_id="kelly-half",
        strategy_family="kelly_check",
        category="macro",
        calibration_kind=CalibrationKind.EMPIRICAL_CALIBRATED,
        existing_lots=(),
        order_legs=(leg_half,),
        partial_fill_plan=PartialFillContingency("single_leg", 25.0, "single leg"),
        scenario_net_pnls_usd=(50.0, -25.0),
        reference_law=(0.5, 0.5),
        initial_wealth_usd=100.0,
        kl_radius=0.0,
    )
    assert pol_half.settlement_floor_usd == pytest.approx(-25.0)
    assert pol_half.expected_pnl_usd == pytest.approx(12.5)
    assert pol_half.settlement_floor_usd <= pol_half.expected_pnl_usd
    assert pol_half.robust_log_growth > 0.0
    assert pol_half.executable_ready is True

    # Full size (f = 1.0): +100 on win, -50 on loss -> higher EV (+25) yet ZERO log growth (0.5*log(2) + 0.5*log(0.5) = 0)!
    leg_full = ConcreteOrderLeg(
        venue=VenueKind.PMUS,
        instrument_id="coin-flip",
        side="buy_yes",
        quantity=Fraction(100),
        limit_price=Fraction("0.50"),
        post_only=False,
        buying_power_usd=Fraction(100),
    )
    pol_full = FundedPolicy.from_scenario_payoffs(
        policy_id="linear-full",
        strategy_family="kelly_check",
        category="macro",
        calibration_kind=CalibrationKind.EMPIRICAL_CALIBRATED,
        existing_lots=(),
        order_legs=(leg_full,),
        partial_fill_plan=PartialFillContingency("single_leg", 50.0, "single leg"),
        scenario_net_pnls_usd=(100.0, -50.0),
        reference_law=(0.5, 0.5),
        initial_wealth_usd=100.0,
        kl_radius=0.0,
    )
    assert pol_full.expected_pnl_usd > pol_half.expected_pnl_usd
    assert pol_full.robust_log_growth == pytest.approx(0.0, abs=1e-6)
    assert pol_half.robust_log_growth > pol_full.robust_log_growth


def test_variable_qty_subbasket_lp_beats_equal_size_and_walks_fractional_depth() -> None:
    """Proves exact Top-k/CVaR LP finds capital-optimal sub-basket, walks 0.01 fractional tiers,
    and strictly enforces governing-terms tie-clause verification!
    """
    # 20-team Top-4 market modeled on LaLiga structure:
    # Leading 7 bids sum to $4.35; trailing 13 bids add $0.38 total (avg ~$0.029 each)
    # With budget $3.00, LP picks ONLY the high-ROC leading sub-basket!
    top7_prices = ["0.95", "0.90", "0.85", "0.60", "0.45", "0.35", "0.25"]
    tail13_prices = ["0.03"] * 13
    # Include fractional L2 depths (0.15, 0.24, 0.15, 0.11) on first 4 legs!
    depths = ["0.15", "0.24", "0.15", "0.11", "10.00", "10.00", "10.00"] + ["10.00"] * 13
    zero_fees = PMUS_EMPIRICAL_FEES.__class__(
        venue=VenueKind.PMUS,
        taker_coeff_upfront=Fraction(0),
        taker_coeff_net=Fraction(0),
        maker_coeff=Fraction(0),
        combo_maker_coeff=Fraction(0),
    )

    mkts_frac = [
        SubBasketMarketInput(
            venue=VenueKind.PMUS,
            market_id=f"team-{i}",
            bid_tiers=(PriceLevel(price=Fraction(p), quantity=Fraction(d)),),
            min_trade_qty=Fraction(1, 100),
            fee_schedule=zero_fees,
        )
        for i, (p, d) in enumerate(zip(top7_prices + tail13_prices, depths))
    ]

    # 1) Unverified governing tie rules -> positive floor found, yet execution strictly BLOCKED!
    res_unver = solve_variable_qty_subbasket_lp(
        event_id="lal-top4",
        category="sports",
        markets=mkts_frac,
        cardinality_k=4,
        max_buying_power_usd=50.0,
        initial_wealth_usd=155.45,
        governing_terms_verified=False,
    )
    assert res_unver.policy is not None
    assert res_unver.quantized_settlement_floor_usd > 0.0
    assert res_unver.policy.executable_ready is False
    assert res_unver.policy.block_reason == "governing_terms_tie_clause_unverified"
    # Proves fractional 0.01 quantities walked (not thrown away as `< 1` dust!)
    assert any(float(leg.quantity) < 1.0 for leg in res_unver.policy.order_legs)

    # 2) Verified governing terms with DEEP UNIFORM BOOKS AND LARGE BUDGET ($155.45 >> $15.27 total event depth!)
    #    Dinkelbach fractional ROC maximization STILL selects the EXACT 7-leg sub-basket
    #    earning $0.35 / $2.65 = 13.21% ROC (strictly dominating 20-leg uniform $0.73 / $15.27 = 4.78% ROC!)
    #    AND Pillar 2 O(n) partial-fill risk captures up to k=4 simultaneous winning short legs (NOT 1-leg proxy!)
    mkts_deep = [
        SubBasketMarketInput(
            venue=VenueKind.PMUS,
            market_id=f"team-{i}",
            bid_tiers=(PriceLevel(price=Fraction(p), quantity=Fraction(1)),),
            min_trade_qty=Fraction(1, 100),
            fee_schedule=zero_fees,
        )
        for i, p in enumerate(top7_prices + tail13_prices)
    ]
    res_scarce = solve_variable_qty_subbasket_lp(
        event_id="lal-top4-full-budget-dinkelbach-roc",
        category="sports",
        markets=mkts_deep,
        cardinality_k=4,
        max_buying_power_usd=155.45,  # Much larger than $15.27 full-screen BP -> proves Dinkelbach ROC picks 7-leg sub-basket!
        initial_wealth_usd=155.45,
        governing_terms_verified=True,
        optimize_roc_dinkelbach=True,
    )
    assert res_scarce.policy is not None
    assert res_scarce.policy.executable_ready is True
    assert res_scarce.active_legs_count == 7
    assert res_scarce.quantized_settlement_floor_usd == pytest.approx(0.35, abs=1e-4)
    assert res_scarce.quantized_return_on_capital == pytest.approx(0.35 / 2.65, abs=1e-3)
    assert res_scarce.quantized_return_on_capital > 0.73 / 15.27  # 13.2% >> 4.8%!
    # Verify Pillar 2 exact O(n) partial-fill risk sums the k=4 worst winning legs (> max single leg BP = 0.75!)
    assert res_scarce.policy.partial_fill_plan.max_unhedged_loss_usd > 1.50
    # Single-policy zero-fabrication check: expected_pnl == exact guaranteed floor!
    assert res_scarce.policy.expected_pnl_usd == pytest.approx(res_scarce.policy.settlement_floor_usd, abs=1e-6)


def test_coverable_liability_rfq_pricer_all_leg_counts_and_rule_53n_gate() -> None:
    """Tests 2-leg AND 7-leg RFQs, owned single-leg & owned sub-combo covers, exact $1.97/100 economics,
    and hard Rule 5.3(n)(vii) block when no preexisting inventory cover exists.
    """
    # Build a 7-leg customer RFQ (previous 4-leg cap skipped this completely!)
    rfq7 = LiveRFQObservation(
        rfq_id="rfq-7leg-001",
        combo_symbol="crossd-7leg-macro-politics",
        cash_order_qty_usd=Fraction("65.30"),
        legs=tuple(
            LiveRFQLeg(
                market_id=f"leg-{i}",
                side="SIDE_BUY",
                best_bid=Fraction("0.59") if i == 6 else Fraction("0.75"),
                best_ask=Fraction("0.61") if i == 6 else Fraction("0.80"),
                bid_qty=Fraction(200),
                ask_qty=Fraction(200),
            )
            for i in range(7)
        ),
        status="RFQ_STATE_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=1_500_000,
        observed_at_ms=1_500_100,
        quote_visibility="private_to_requester",
    )
    books = {f"leg-{i}": _full_ladder("0.59" if i == 6 else "0.75", "0.61" if i == 6 else "0.80", "200") for i in range(7)}

    # 1) WITHOUT pre-existing owned inventory -> prices cheapest single leg (leg-6 @ $0.61 + upfront fee),
    #    yet STRICTLY BLOCKS execution under Rule 5.3(n)(vii)!
    plan_no_inv = price_covered_rfq_two_sided(rfq7, owned_inventory=(), leg_l2_books=books)
    assert plan_no_inv is not None
    assert plan_no_inv.leg_count == 7
    assert plan_no_inv.best_preexisting_cover is None
    assert plan_no_inv.best_independent_market_cover is not None
    assert plan_no_inv.best_independent_market_cover.cover_legs == (("leg-6", "SIDE_BUY"),)
    assert plan_no_inv.policy is not None
    assert plan_no_inv.policy.executable_ready is False
    assert plan_no_inv.policy.block_reason == "no_preexisting_inventory_cover_rule_5_3_n_vii"

    # 2) WITH pre-existing owned single leg-6 acquired earlier @ $0.6265 (cost incl. original fee, matching $61 + $1.65/100!)
    #    Targeting $0.0197/contract margin -> quote ask ~$0.6530 -> exact first-sale floor >= $1.97 per 100 contracts!
    #    AND BOTH sides of the mandatory Rule 5.3(n)(ii) two-sided quote modeled in FundedPolicy!
    owned_leg6 = InventoryLot(
        venue=VenueKind.PMUS,
        instrument_id="leg-6",
        net_qty=Fraction(200),
        avg_entry_price=Fraction("0.6265"),
        is_combo=False,
        lot_id="lot-leg6-preowned",
        acquired_at_ms=1_000_000,
    )
    plan_owned = price_covered_rfq_two_sided(
        rfq7,
        owned_inventory=(owned_leg6,),
        leg_l2_books=books,
        min_profit_margin_per_contract=0.0197,
    )
    assert plan_owned is not None
    assert plan_owned.best_preexisting_cover is not None
    assert plan_owned.policy is not None
    assert plan_owned.policy.executable_ready is True
    assert plan_owned.policy.calibration_kind is CalibrationKind.COVERED_ASK_BOUNDED_BID
    assert plan_owned.first_sale_floor_per_100_usd is not None
    assert plan_owned.first_sale_floor_per_100_usd >= 1.97
    assert plan_owned.maker_ask_price == pytest.approx(0.6530, abs=0.001)
    assert plan_owned.maker_bid_price is not None
    assert plan_owned.maker_bid_price < plan_owned.maker_ask_price  # Unambiguous maker_bid < maker_ask!
    assert plan_owned.bid_side_worst_case_pnl_usd is not None
    assert plan_owned.bid_side_worst_case_pnl_usd >= -0.25  # Bounded drawdown on companion bid side!
    assert "leg-6(SIDE_BUY)" in plan_owned.residual_payoff_formula

    # 2b) Missing BOTH orderQty and cashOrderQty MUST NOT fabricate req_qty=10.0!
    rfq_no_size = LiveRFQObservation(
        rfq_id="rfq-missing-qty",
        combo_symbol="crossd-nosize",
        cash_order_qty_usd=None,
        order_qty_contracts=None,
        legs=rfq7.legs[:2],
        status="RFQ_STATE_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=1_500_000,
        observed_at_ms=1_500_100,
    )
    plan_nosz = price_covered_rfq_two_sided(rfq_no_size, owned_inventory=(owned_leg6,), leg_l2_books=books)
    assert plan_nosz is not None and plan_nosz.policy is None and plan_nosz.requested_qty_contracts is None

    # 2c) Share-sized `order_qty_contracts` (`orderQty`) parsed directly!
    rfq_share_sized = LiveRFQObservation(
        rfq_id="rfq-share-qty",
        combo_symbol="crossd-share-sized",
        cash_order_qty_usd=None,
        order_qty_contracts=Fraction(50),
        legs=rfq7.legs,
        status="RFQ_STATE_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=1_500_000,
        observed_at_ms=1_500_100,
    )
    plan_sh = price_covered_rfq_two_sided(rfq_share_sized, owned_inventory=(owned_leg6,), leg_l2_books=books, min_profit_margin_per_contract=0.0197)
    assert plan_sh is not None and plan_sh.requested_qty_contracts == 50.0 and plan_sh.policy is not None and plan_sh.policy.executable_ready

    # 3) WITH pre-existing owned 2-leg SUB-COMBO (`leg-0 * leg-1` @ $0.45) covering the 7-leg combo!
    owned_subcombo = InventoryLot(
        venue=VenueKind.PMUS,
        instrument_id="crossd-sub-01",
        net_qty=Fraction(200),
        avg_entry_price=Fraction("0.45"),
        is_combo=True,
        combo_legs=(("leg-0", "SIDE_BUY"), ("leg-1", "SIDE_BUY")),
        lot_id="lot-subcombo-01",
        acquired_at_ms=1_000_000,
    )
    plan_sub = price_covered_rfq_two_sided(
        rfq7,
        owned_inventory=(owned_leg6, owned_subcombo),
        leg_l2_books=books,
        min_profit_margin_per_contract=0.02,
    )
    assert plan_sub is not None
    assert plan_sub.best_preexisting_cover is not None
    # Automatically selects the CHEAPER owned sub-combo ($0.45 < $0.6265)!
    assert plan_sub.best_preexisting_cover.cover_unit_cost_usd == pytest.approx(0.45)
    assert plan_sub.maker_ask_price is not None and plan_sub.maker_ask_price < 0.50


def test_lot_continuation_and_price_driven_disagreement_query() -> None:
    """Lot continuation dominates hold-to-settlement; break-even query exact on net credit d."""
    lot = InventoryLot(
        venue=VenueKind.PMUS,
        instrument_id="mkt-a",
        net_qty=Fraction(10),
        avg_entry_price=Fraction("0.40"),
        lot_id="lot-a",
        acquired_at_ms=1_000,
    )
    bk = _full_ladder("0.70", "0.74", "50")
    opts = evaluate_lot_continuation_actions(lot, bk, fair_prob_estimate=0.55, hours_to_settlement=48.0)
    assert opts[0].action is LotActionKind.CROSS_EXIT
    assert opts[0].guaranteed_floor_vs_entry_usd > 2.50  # Locks ~$2.85 immediate cash vs $1.50 risky hold EV!
    assert opts[0].estimated_hours_to_cash == 0.0
    # Uncalibrated passive exit MUST NOT invent a fake 4h recovery time!
    passive_opt = next(o for o in opts if o.action is LotActionKind.PASSIVE_EXIT)
    assert passive_opt.estimated_hours_to_cash == 48.0

    # Price-driven break-even disagreement query
    q_pos = build_price_driven_disagreement_query(
        buy_venue=VenueKind.PMUS,
        buy_instrument_id="pm-x",
        buy_ask=Fraction("0.40"),
        sell_venue=VenueKind.KALSHI,
        sell_instrument_id="ka-x",
        sell_bid=Fraction("0.48"),
        buy_fee_sched=PMUS_EMPIRICAL_FEES,
        sell_fee_sched=KALSHI_EMPIRICAL_FEES,
    )
    assert q_pos is not None
    assert q_pos.gross_credit_usd == pytest.approx(0.08)
    assert q_pos.net_entry_credit_d_usd == pytest.approx(0.08 - q_pos.upfront_fees_usd, abs=1e-6)
    assert "E[(Y_sold - Y_bought)_+ | filled]" in q_pos.question_for_s1

    # Negative/thin spread after fees returns None (zero wasted research queries!)
    assert (
        build_price_driven_disagreement_query(
            buy_venue=VenueKind.PMUS,
            buy_instrument_id="pm-x",
            buy_ask=Fraction("0.45"),
            sell_venue=VenueKind.KALSHI,
            sell_instrument_id="ka-x",
            sell_bid=Fraction("0.46"),
            buy_fee_sched=PMUS_EMPIRICAL_FEES,
            sell_fee_sched=KALSHI_EMPIRICAL_FEES,
        )
        is None
    )


# --------------------------------------------------------------------------- #
# 2. Stage 3 Exact Verified Payloads, Rule 5.3(n) Lock & Cash Scoreboard Tests
# --------------------------------------------------------------------------- #


def test_exact_pmus_v2_and_rfq_payload_schemas_and_response_parser() -> None:
    """Verifies exact OpenAPI schemas for PMUS `POST /v2/orders` and `POST /v1/rfqs/quotes`."""
    p_v2 = build_pmus_v2_order_payload(
        market_slug="lal-2027-05-30-top4-bar",
        side="sell_yes",
        limit_price=Fraction("0.98"),
        quantity=Fraction("0.249"),
        min_trade_qty=Fraction(1, 100),
        time_in_force="ioc",
        post_only=False,
    )
    assert p_v2 == {
        "marketSlug": "lal-2027-05-30-top4-bar",
        "side": "ASK",
        "price": {"value": "0.98", "currency": "USD"},
        "quantity": "0.24",  # Floored cleanly to 0.01 step!
        "time_in_force": "TIME_IN_FORCE_IMMEDIATE_OR_CANCEL",
        "post_only": False,
    }

    # Verify RFQ quote polarity: `buyPrice` = our ask to requester BUY, `sellPrice` = our bid to requester SELL!
    p_rfq = build_pmus_rfq_quote_payload(
        rfq_id="rfq-123",
        our_ask_for_requester_buy=Fraction("0.653"),
        our_bid_for_requester_sell=Fraction("0.01"),
        rest_remainder=False,
        post_only=True,
    )
    assert p_rfq == {
        "rfqId": "rfq-123",
        "buyPrice": "0.653",
        "sellPrice": "0.01",
        "restRemainder": False,
        "postOnly": True,
    }
    assert float(p_rfq["buyPrice"]) > float(p_rfq["sellPrice"])

    # Verify inverted polarity raises ValueError!
    with pytest.raises(ValueError, match="Invalid two-sided RFQ prices"):
        build_pmus_rfq_quote_payload(
            rfq_id="rfq-123",
            our_ask_for_requester_buy=Fraction("0.05"),
            our_bid_for_requester_sell=Fraction("0.65"),
        )

    # Verify synchronous `/v2/orders` execution & 503 ORDER_OUTCOME_UNKNOWN parsing!
    ok_fill = parse_pmus_v2_order_response(
        200,
        {"id": "ord-1", "executions": [{"type": "EXECUTION_TYPE_FILL", "lastShares": "0.24", "lastPx": "0.98", "fee": "0.00"}]},
        requested_qty=Fraction("0.24"),
    )
    assert ok_fill.lifecycle_state is OrderLifecycleState.FILLED
    assert ok_fill.filled_qty == Fraction("0.24")

    unk = parse_pmus_v2_order_response(503, {"id": "ord-unk"}, requested_qty=Fraction("0.24"))
    assert unk.lifecycle_state is OrderLifecycleState.UNKNOWN
    assert unk.error_reason == "ORDER_OUTCOME_UNKNOWN"


def test_rule_53n_hard_information_barrier_blocks_prehedging_and_releases_after_execution() -> None:
    """Tests full CFTC PMUS Rule 5.3(n)(ii)-(vii) lifecycle inside `UniversalExecutionEngine`."""
    eng = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY)
    assert eng.is_live_armed is False

    # Pre-existing owned inventory lot acquired BEFORE RFQ arrived!
    # $65.30 / $0.61 = 107.05 contracts requested -> own 120 shares so pre_lot covers cleanly!
    pre_lot = InventoryLot(
        venue=VenueKind.PMUS,
        instrument_id="leg-cover",
        net_qty=Fraction(120),
        avg_entry_price=Fraction("0.6265"),
        lot_id="pre-lot-1",
        acquired_at_ms=10_000,
    )
    eng.owned_inventory.append(pre_lot)

    rfq = LiveRFQObservation(
        rfq_id="rfq-live-53n",
        combo_symbol="crossd-53n-test",
        cash_order_qty_usd=Fraction("65.30"),
        legs=(
            LiveRFQLeg(market_id="leg-cover", side="SIDE_BUY", best_bid=Fraction("0.59"), best_ask=Fraction("0.61"), bid_qty=Fraction(200), ask_qty=Fraction(200)),
            LiveRFQLeg(market_id="leg-other", side="SIDE_BUY", best_bid=Fraction("0.70"), best_ask=Fraction("0.72"), bid_qty=Fraction(200), ask_qty=Fraction(200)),
        ),
        status="RFQ_STATE_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=20_000,
        observed_at_ms=20_100,
    )
    plan = price_covered_rfq_two_sided(
        rfq,
        owned_inventory=eng.owned_inventory,
        leg_l2_books={
            "leg-cover": _full_ladder("0.59", "0.61", "200"),
            "leg-other": _full_ladder("0.70", "0.72", "200"),
        },
        min_profit_margin_per_contract=0.0197,
    )
    assert plan is not None and plan.policy is not None and plan.policy.executable_ready

    # 1) Reject disguised pre-hedging where cover lot was acquired AFTER RFQ arrived (`acquired_at_ms >= rfq_seen_at_ms`)!
    with pytest.raises(Rule53nComplianceViolation, match="5.3\\(n\\)\\(vii\\)"):
        eng.execute_covered_rfq_plan(
            plan,
            constituent_leg_ids=("leg-cover", "leg-other"),
            rfq_seen_at_ms=5_000,  # BEFORE pre_lot.acquired_at_ms=10_000!
            now_ms=12_000,
            dry_run=True,
        )

    # 2) Valid pre-existing cover (`acquired_at_ms=10_000 < rfq_seen_at_ms=20_000`) -> quote accepted cleanly in PAPER mode!
    rec = eng.execute_covered_rfq_plan(
        plan,
        constituent_leg_ids=("leg-cover", "leg-other"),
        rfq_seen_at_ms=20_000,
        now_ms=20_500,
        dry_run=True,
    )
    assert rec.accepted is True and rec.dry_run is True
    quote_id = rec.order_ids[0]
    assert eng.compliance.quotes[quote_id].state is RFQQuoteLifecycleState.QUOTED

    # 2b) Cover-lot DOUBLE-ENCUMBRANCE block: a second simultaneous RFQ trying to pledge the SAME pre-lot-1 raises!
    rfq_dup = LiveRFQObservation(
        rfq_id="rfq-live-53n-second",
        combo_symbol="crossd-53n-test-2",
        cash_order_qty_usd=Fraction("65.30"),
        legs=rfq.legs,
        status="RFQ_STATE_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=20_600,
        observed_at_ms=20_700,
    )
    plan_dup = price_covered_rfq_two_sided(
        rfq_dup,
        owned_inventory=eng.owned_inventory,
        leg_l2_books={
            "leg-cover": _full_ladder("0.59", "0.61", "200"),
            "leg-other": _full_ladder("0.70", "0.72", "200"),
        },
        min_profit_margin_per_contract=0.0197,
    )
    assert plan_dup is not None
    with pytest.raises(Rule53nComplianceViolation, match="double-encumbrance blocked"):
        eng.execute_covered_rfq_plan(
            plan_dup,
            constituent_leg_ids=("leg-cover", "leg-other"),
            rfq_seen_at_ms=20_700,
            now_ms=20_800,
            dry_run=True,
        )

    # 3) HARD INFORMATION BARRIER: trying to create, modify, OR cancel an order on EITHER constituent leg while QUOTED raises!
    for act in ("create", "modify", "cancel"):
        with pytest.raises(Rule53nComplianceViolation, match="HARD BLOCK"):
            eng.compliance.check_order_action_allowed(action=act, instrument_id="leg-other")
        with pytest.raises(Rule53nComplianceViolation, match="HARD BLOCK"):
            eng.compliance.check_order_action_allowed(action=act, instrument_id="leg-cover")

    # 4) Requester accepts -> last-look confirmation checks cover lot integrity & enters 15s crossing timer!
    conf_ok, conf_status = eng.handle_rfq_acceptance_last_look(
        quote_id=quote_id,
        accepted_at_ms=25_000,
        now_ms=26_000,
        dry_run=True,
    )
    assert conf_ok is True
    assert conf_status == "confirmed_crossing_timer_active"
    assert eng.compliance.quotes[quote_id].state is RFQQuoteLifecycleState.CONFIRMED_CROSSING_TIMER

    # Still blocked during crossing timer!
    with pytest.raises(Rule53nComplianceViolation, match="HARD BLOCK"):
        eng.compliance.check_order_action_allowed(action="create", instrument_id="leg-other")

    # 5) Trade prints -> finalize execution releases barrier, decrements BP, and books OPEN LOCKED position (exact $0 drift!)
    bp_before = eng.free_bp_by_venue[VenueKind.PMUS]
    short_lot = eng.finalize_rfq_trade_execution(
        quote_id=quote_id,
        executed_at_ms=42_000,
        execution_price=0.6530,
        combo_fee_usd=0.68,
        cover_unit_cost_usd=0.6265,
        requester_side="buy",
        is_paper_simulation=True,
    )
    assert short_lot.is_combo is True and short_lot.net_qty < 0
    assert eng.free_bp_by_venue[VenueKind.PMUS] < bp_before  # Gross collateral actually locked!
    assert eng.compliance.quotes[quote_id].state is RFQQuoteLifecycleState.EXECUTED
    # Now post-execution portfolio management on constituent legs is 100% permitted!
    eng.compliance.check_order_action_allowed(action="create", instrument_id="leg-other")
    # Open locked floor recorded separately from realized cash until settlement!
    assert eng.scoreboard.open_locked_positions_count == 1
    assert eng.scoreboard.open_locked_floor_pnl_usd > 1.90
    assert eng.scoreboard.completed_trades_count == 0
    # Reconcile while open -> EXACT $0.00 unattributed cash drift!
    obs_cash = eng.free_bp_by_venue[VenueKind.PMUS] + eng.free_bp_by_venue[VenueKind.KALSHI]
    rec_open = eng.scoreboard.reconcile_cash(
        observed_exchange_cash_usd=obs_cash,
        locked_open_buying_power_usd=eng.scoreboard.open_locked_bp_usd,
    )
    assert rec_open.unattributed_cash_drift_usd == pytest.approx(0.0, abs=1e-4)
    # Settle position 12 hours later -> moves cleanly into realized cash with 12.0h recovery time!
    eng.scoreboard.settle_open_position(
        position_id=f"short_combo:{quote_id}",
        realized_net_pnl_usd=2.10,
        settled_at_ms=42_000 + 12 * 3_600_000,
    )
    assert eng.scoreboard.open_locked_positions_count == 0
    assert eng.scoreboard.completed_trades_count == 1
    assert eng.scoreboard.completed_position_realized_pnl_usd == pytest.approx(2.10)
    assert eng.scoreboard.summary_dict()["mean_hours_to_cash_recovery"] == pytest.approx(12.0)


def test_stage3_partial_fill_loss_accounting_pm_intl_block_and_monetary_scoreboard(tmp_path: Path) -> None:
    """Tests PM_INTL_SIGNAL hard block, partial-fill loss accounting, snapshot deduplication,
    1-to-1 cash reconciliation with `ACTIVITY_TYPE_TAKER_FEE_REBATE`, e-process auto-halt, and WebApp state!
    """
    eng = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY,
        starting_pmus_cash_usd=133.9499,
        starting_kalshi_cash_usd=22.6900,
    )

    # 1) PM_INTL_SIGNAL unconditionally raises PermissionError right at leg construction (unrepresentable!)
    with pytest.raises(PermissionError, match="PM_INTL_SIGNAL"):
        ConcreteOrderLeg(
            venue=VenueKind.PM_INTL_SIGNAL,
            instrument_id="intl-x",
            side="buy_yes",
            quantity=Fraction(1),
            limit_price=Fraction("0.50"),
            post_only=False,
            buying_power_usd=Fraction("0.50"),
        )

    # 2) Snapshot deduplication: observing the SAME bid 10 times credits capacity ONCE; genuine replenishment adds delta only!
    sb = eng.scoreboard
    c1 = sb.record_executable_level_observation(
        venue=VenueKind.PMUS, instrument_id="mkt-1", side="sell_yes", price=0.60, available_qty=10.0
    )
    assert c1 == pytest.approx(4.0)  # 10 * (1 - 0.60)
    for _ in range(9):
        assert (
            sb.record_executable_level_observation(
                venue=VenueKind.PMUS, instrument_id="mkt-1", side="sell_yes", price=0.60, available_qty=10.0
            )
            == 0.0
        )
    # Quantity shrinks to 6 then replenishes back to 10 -> credits ONLY the 4 newly replenished contracts ($1.60)!
    assert sb.record_executable_level_observation(venue=VenueKind.PMUS, instrument_id="mkt-1", side="sell_yes", price=0.60, available_qty=6.0) == 0.0
    c_rep = sb.record_executable_level_observation(venue=VenueKind.PMUS, instrument_id="mkt-1", side="sell_yes", price=0.60, available_qty=10.0)
    assert c_rep == pytest.approx(1.60)
    assert sb.summary_dict()["distinct_executable_dollars_total"] == pytest.approx(5.60)

    # 3) Exact 1-to-1 cash reconciliation with VERBATIM PMUS `ACTIVITY_TYPE_TAKER_FEE_REBATE` (+$21.50, tx E493SE70001N)!
    rebate_acts = [
        {
            "type": "ACTIVITY_TYPE_TAKER_FEE_REBATE",
            "accountBalanceChange": {
                "transactionId": "E493SE70001N",
                "status": "ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED",
                "amount": {"value": "21.5", "currency": "USD"},
            },
        },
        {
            "type": "ACTIVITY_TYPE_TAKER_FEE_REBATE",
            "accountBalanceChange": {
                "transactionId": "E493SE70001N",
                "amount": {"value": "21.5", "currency": "USD"},
            },
        },  # duplicate ignored!
    ]
    assert sb.reconcile_exchange_rebate_activities(rebate_acts) == pytest.approx(21.50)
    rec = sb.reconcile_cash(observed_exchange_cash_usd=155.4499 + 22.6900, locked_open_buying_power_usd=0.0)
    assert rec.unattributed_cash_drift_usd == pytest.approx(0.0, abs=1e-4)
    assert rec.rebates_credited_usd == pytest.approx(21.50)
    # Rebate MUST NOT inflate strategy trading P&L!
    assert sb.completed_position_realized_pnl_usd == 0.0

    # 4) Simulated partial-fill miss on a 2-leg sub-basket explicitly logs incomplete-trade loss!
    legs2 = (
        ConcreteOrderLeg(VenueKind.PMUS, "l1", "sell_yes", Fraction(5), Fraction("0.60"), False, upfront_fee_usd=Fraction("0.08"), buying_power_usd=Fraction("2.08")),
        ConcreteOrderLeg(VenueKind.PMUS, "l2", "sell_yes", Fraction(5), Fraction("0.60"), False, upfront_fee_usd=Fraction("0.08"), buying_power_usd=Fraction("2.08")),
    )
    pol2 = FundedPolicy.from_scenario_payoffs(
        policy_id="sub-miss-test",
        strategy_family="variable_qty_subbasket_lp",
        category="politics",
        calibration_kind=CalibrationKind.SETTLEMENT_FLOOR_CERTIFIED,
        existing_lots=(),
        order_legs=legs2,
        partial_fill_plan=PartialFillContingency("abort_and_flatten_unhedged", 2.08, "abort"),
        scenario_net_pnls_usd=(0.84,),
        reference_law=(1.0,),
        initial_wealth_usd=178.14,
    )
    r_miss = eng.execute_subbasket_or_structural_policy(pol2, dry_run=True, simulated_leg_fill_mask=(True, False))
    assert r_miss.accepted is False
    assert r_miss.status == "aborted_partial_fill"
    assert sb.incomplete_trades_count == 1
    assert sb.incomplete_partial_fill_loss_usd > 0.0

    # 5) Pillar 6 ActionConditionalEProcess auto-halts a repeatedly losing live strategy family!
    for i in range(12):
        sb.record_incomplete_partial_fill(
            policy_id=f"live-bad-{i}",
            strategy_family="drifting_strat",
            realized_loss_usd=0.50,
            upfront_fee_usd=0.05,
            buying_power_usd=1.0,
            hours_exposed=0.05,
            is_paper_simulation=False,
            reason="adverse_fill",
        )
    halted, halt_msg = sb.is_strategy_halted("drifting_strat")
    assert halted is True and halt_msg is not None and "ville_eprocess_halted" in halt_msg

    # 6) Export state JSON & verify WebApp `build_dashboard_payload` reads it cleanly!
    state_path = eng.export_state_json(tmp_path / "universal_executor_state.json")
    assert state_path.exists()
    payload = build_dashboard_payload(reports_dir=tmp_path, data_dir=tmp_path)
    assert payload["universal_executor_state"]["execution_mode"] == "paper_only"
    assert payload["universal_executor_state"]["is_live_armed"] is False
    assert payload["universal_executor_state"]["scoreboard"]["rebates_credited_usd"] == pytest.approx(21.50)


def test_closed_100x_flat_account_loop_shared_bp_orthogonal_to_covered_rfq() -> None:
    """End-to-end closed-loop test from a 100% FLAT account (zero Rule 5.3(n)(vii) violations!):
    1. Flat account with ZERO empirical calibration -> emits ZERO passive shared-BP quotes (zero fake priors!).
    2. With Pillar 5 AnytimeFillTiltLearner / public `/v1/rfqs/trades` cover demand -> emits lawful
       Marshall-Olkin orthogonal 0%-maker `PASSIVE_SHARED_BP_QUOTE` (<= 1 per event!) via `/v2/orders`.
    3. Fill lands as pre-existing `InventoryLot` -> `controller.run_cycle` immediately emits BOTH
       `QUOTE_LIVE_RFQ` (two-sided covered quote!) AND `MANAGE_INVENTORY_LOT` (when cross-exit dominates hold!).
    """
    from semarb.growth.endogenous_growth import AnytimeFillTiltLearner
    from semarb.latent.controller import DecisionActionKind, UniversalBothSidesController
    from semarb.universe.models import UniversalEvent, UniversalMarket, UniversalSnapshot

    m1 = UniversalMarket(
        venue=VenueKind.PMUS, market_id="pol-marlep", event_id="ev-fra", category="politics",
        title="Marine Le Pen Wins", best_bid=Fraction("0.40"), best_ask=Fraction("0.46"),
        orderbook=_full_ladder("0.40", "0.46", "200"), fee_schedule=PMUS_EMPIRICAL_FEES,
    )
    m2 = UniversalMarket(
        venue=VenueKind.PMUS, market_id="pol-davlis", event_id="ev-fra", category="politics",
        title="David Lisnard Wins (same event -> Marshall-Olkin deduplicated!)",
        best_bid=Fraction("0.15"), best_ask=Fraction("0.21"),
        orderbook=_full_ladder("0.15", "0.21", "200"), fee_schedule=PMUS_EMPIRICAL_FEES,
    )
    m3 = UniversalMarket(
        venue=VenueKind.PMUS, market_id="fin-openai", event_id="ev-ipo", category="finance",
        title="OpenAI IPO 2027 (orthogonal event!)", best_bid=Fraction("0.52"), best_ask=Fraction("0.58"),
        orderbook=_full_ladder("0.52", "0.58", "200"), fee_schedule=PMUS_EMPIRICAL_FEES,
    )
    snap = UniversalSnapshot(
        snapshot_id="loop-test",
        captured_at_ms=50_000,
        events=(
            UniversalEvent(VenueKind.PMUS, "ev-fra", "politics", "France 2027", (m1, m2), mutually_exclusive=True),
            UniversalEvent(VenueKind.PMUS, "ev-ipo", "finance", "OpenAI IPO", (m3,)),
        ),
    )
    ctrl = UniversalBothSidesController()

    # Step 1: Flat & uncalibrated -> ZERO passive quotes!
    s_uncal = ctrl.run_cycle(snap)
    assert [d for d in s_uncal.decisions if d.action_kind is DecisionActionKind.PASSIVE_SHARED_BP_QUOTE] == []

    # Step 2: Calibrated Pillar 5 AnytimeFillTiltLearner on m1 & m2 (same event!) + public RFQ trade cover value on m3!
    lr = AnytimeFillTiltLearner(num_scenarios=2, alpha=0.05)
    lr.observe_many([0] * 45 + [1] * 1)  # Strong empirical favorable fill-tilt!
    s_cal = ctrl.run_cycle(
        snap,
        empirical_fill_tilt_by_market={"pol-marlep": lr, "pol-davlis": lr},
        public_rfq_trade_cover_value_by_market={"fin-openai": 0.60},
    )
    shared = [d for d in s_cal.decisions if d.action_kind is DecisionActionKind.PASSIVE_SHARED_BP_QUOTE]
    # Marshall-Olkin orthogonality: picks AT MOST ONE from `ev-fra` + ONE from `ev-ipo` = exactly 2 quotes!
    assert len(shared) == 2
    assert {d.funded_policy.diagnostics["orthogonal_event_id"] for d in shared if d.funded_policy} == {"ev-fra", "ev-ipo"}

    # Execute lawful shared-BP quotes in Stage 3 (PAPER_ONLY) -> exact PMUS /v2/orders `post_only: True`!
    eng = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY)
    recs = eng.process_controller_cycle(s_cal, dry_run=True)
    assert len(recs) == 2
    assert all(r.status == "passive_shared_bp_resting" and r.submitted_payloads[0]["post_only"] is True for r in recs)

    # Step 3: Suppose `pol-marlep` filled earlier @ $0.20 (now bid is $0.40 -> cross-exit dominates hold!)
    lot_win = InventoryLot(
        venue=VenueKind.PMUS, instrument_id="pol-marlep", net_qty=Fraction(20),
        avg_entry_price=Fraction("0.20"), lot_id="lot-marlep-filled", acquired_at_ms=10_000,
    )
    s_lot = ctrl.run_cycle(snap, owned_inventory=(lot_win,))
    lot_decs = [d for d in s_lot.decisions if d.action_kind is DecisionActionKind.MANAGE_INVENTORY_LOT]
    assert len(lot_decs) == 1
    assert lot_decs[0].certified_net_surplus_upfront_usd > 3.50
    # Executing CROSS_EXIT removes closed lot cleanly from `owned_inventory` so it is never double-exited!
    eng.owned_inventory.append(lot_win)
    lot_opt = s_lot.lot_continuations["lot-marlep-filled"][0]
    exit_rec = eng.execute_lot_continuation_action(lot_win, lot_opt, dry_run=True)
    assert exit_rec.accepted is True and exit_rec.status == "lot_cross_exited"
    assert all(l.lot_id != "lot-marlep-filled" for l in eng.owned_inventory)


def test_execution_state_exact_enum_and_ledger_integrity(tmp_path: Path) -> None:
    """Preserves exact coverage of `semarb/live/execution_state.py` (PARTIALLY_FILLED != FILLED & SQLite WAL ledger)."""
    from semarb.live.execution_state import ExecutionTruthLedger, parse_exchange_order_state

    # Exact regression: `ORDER_STATE_PARTIALLY_FILLED` with leaves=4 MUST NOT be treated as terminal FILLED!
    pf = parse_exchange_order_state(
        VenueKind.PMUS,
        {"id": "pm-p1", "state": "ORDER_STATE_PARTIALLY_FILLED", "cumQuantity": "8", "leavesQuantity": "4"},
        Fraction(12),
    )
    assert pf.state is OrderLifecycleState.PARTIALLY_FILLED
    assert pf.is_terminal is False
    assert pf.filled_qty == Fraction(8)
    assert pf.leaves_qty == Fraction(4)

    # Exact SQLite WAL ledger persistence & idempotent trade application
    ledger = ExecutionTruthLedger(tmp_path / "truth.sqlite")
    try:
        ledger.upsert_order(
            report=pf,
            pillar="covered_rfq",
            instrument_id="mkt-1",
            side="buy_yes",
            limit_price=Fraction("0.50"),
        )
        pnl1 = ledger.apply_exchange_fill(
            venue=VenueKind.PMUS,
            instrument_id="mkt-1",
            exchange_trade_id="tr-1",
            order_id="pm-p1",
            bundle_id=None,
            pillar="covered_rfq",
            side="buy_yes",
            qty=Fraction(10),
            yes_price=Fraction("0.50"),
            fee_usd=Fraction("0.17"),
        )
        assert pnl1 == Fraction(-17, 100)  # Upfront entry fee booked immediately!
        # Close @ 0.70 -> realized +$1.83 net of fees!
        pnl2 = ledger.apply_exchange_fill(
            venue=VenueKind.PMUS,
            instrument_id="mkt-1",
            exchange_trade_id="tr-2",
            order_id="pm-p2",
            bundle_id=None,
            pillar="covered_rfq",
            side="sell_yes",
            qty=Fraction(10),
            yes_price=Fraction("0.70"),
            fee_usd=Fraction("0.17"),
        )
        assert pnl2 > Fraction(1)
        # Duplicate exchange_trade_id is strictly idempotent (returns prior PnL without double-counting ledger!)
        summary_before = ledger.pillar_reconciled_summary()
        pnl_dup = ledger.apply_exchange_fill(
            venue=VenueKind.PMUS,
            instrument_id="mkt-1",
            exchange_trade_id="tr-2",
            order_id="pm-p2",
            bundle_id=None,
            pillar="covered_rfq",
            side="sell_yes",
            qty=Fraction(10),
            yes_price=Fraction("0.70"),
            fee_usd=Fraction("0.17"),
        )
        assert pnl_dup == pnl2
        assert ledger.pillar_reconciled_summary() == summary_before
    finally:
        ledger.close()
