"""Adversarial Pillar 8 Acceptance & Invariant Tests:
Dynamic Sequence Valuation, Exact Signed Financing Transitions, Coupled Cross-Candidate
Capital Competition, Generalized Semantic Entailment + Arbitrary-k Cardinality Cover,
Ranked Sequence VoI, Honest Continuation Bounds, and Paper-Mode Bankroll Conservation.

Every test directly falsifies a real failure mode grounded in `lean/SemArb/SequenceFinancing.lean`.
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction
from unittest.mock import MagicMock

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.coverable_policy import (
    CalibrationKind,
    InventoryLot,
    LotActionKind,
    compute_lot_encumbrance_and_proceeds,
    compute_pooled_portfolio_cover_capacity,
    compute_post_action_cover_capacity_bounds,
    evaluate_lot_continuation_actions,
    price_covered_rfq_two_sided,
)
from semarb.growth.sequence_financing import (
    CardinalityBound,
    EndogenousCapitalRate,
    EntailmentCoverGraph,
    EntailmentEdge,
    SequenceCandidate,
    compute_entry_financing,
    compute_long_exit_financing,
    compute_rfq_sale_financing,
    compute_short_buyback_financing,
    derive_endogenous_renewal_rate,
    evaluate_sequence_action_interval,
    rank_information_actions_by_sequence_voi,
    solve_coupled_sequence_allocation,
)
from semarb.latent.controller import DecisionActionKind, UniversalBothSidesController
from semarb.latent.world_model import UniversalLatentWorldModel
from semarb.live.auth import ExecutionMode
from semarb.live.universal_executor import (
    UniversalExecutionEngine,
    estimate_public_print_price_ranges,
)
from semarb.universe.models import (
    KALSHI_EMPIRICAL_FEES,
    LiveRFQObservation,
    PMUS_EMPIRICAL_FEES,
    PublicRFQTradePrint,
    LiveRFQLeg,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
    VenueFeeSchedule,
)


def _mk_book(bid: str, ask: str, qty: str = "100") -> OrderBookLadder:
    return OrderBookLadder(
        bids=(PriceLevel(Fraction(bid), Fraction(qty)),),
        asks=(PriceLevel(Fraction(ask), Fraction(qty)),),
    )


def _mk_rfq(
    rfq_id: str,
    combo_symbol: str,
    legs: list[tuple[str, str]],
    *,
    qty: str = "10",
    leg_bid: str = "0.45",
    leg_ask: str = "0.48",
) -> LiveRFQObservation:
    return LiveRFQObservation(
        rfq_id=rfq_id,
        combo_symbol=combo_symbol,
        status="RFQ_STATUS_OPEN",
        cash_order_qty_usd=None,
        tick_size=Fraction("0.0001"),
        legs=tuple(
            LiveRFQLeg(
                market_id=m,
                side=s,
                best_bid=Fraction(leg_bid),
                best_ask=Fraction(leg_ask),
                bid_qty=Fraction(100),
                ask_qty=Fraction(100),
            )
            for m, s in legs
        ),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=1000,
        observed_at_ms=2000,
        order_qty_contracts=Fraction(qty),
    )


# --------------------------------------------------------------------------- #
# 1. Exact Signed Financing Transitions (Gross vs Netted RFQ, Long Exit, Short Buyback)
# --------------------------------------------------------------------------- #


def test_signed_financing_transitions_gross_rfq_consumes_bp_while_exit_and_buyback_release() -> None:
    """Realizes Lean `gross_rfq_sale_consumes_free_bp` & `short_combo_buyback_releases_collateral`."""
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.40"), lot_id="lA", acquired_at_ms=100)
    rfq = _mk_rfq("rfq-1", "crossd-AB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="10")
    plan = price_covered_rfq_two_sided(rfq, owned_inventory=[lot_a], hours_to_settlement=48.0)
    assert plan is not None and plan.policy is not None and plan.maker_ask_price is not None

    # Under PMUS gross collateral (`collateral_return_enabled=False`): selling `-10 AB` CONSUMES free BP!
    assert plan.policy.diagnostics["immediate_free_bp_delta_usd"] < 0.0
    assert plan.policy.diagnostics["locked_collateral_delta_usd"] > 0.0

    # `evaluate_lot_continuation_actions` MUST report NEGATIVE `net_cash_release_usd` for gross RFQ sale!
    bk_a = _mk_book("0.44", "0.46")
    opts = evaluate_lot_continuation_actions(
        lot_a,
        bk_a,
        fair_prob_estimate=0.50,
        hours_to_settlement=48.0,
        matching_covered_rfqs=(plan,),
        owned_inventory=[lot_a],
    )
    rfq_opt = next(o for o in opts if o.action is LotActionKind.COVER_CUSTOMER_RFQ)
    exit_opt = next(o for o in opts if o.action is LotActionKind.CROSS_EXIT)
    assert rfq_opt.net_cash_release_usd < -5.0  # Consumes ~-$5.80 of free BP until settlement!
    assert rfq_opt.financing is not None and rfq_opt.financing.immediate_cash_required_usd > 5.0
    assert exit_opt.net_cash_release_usd > 4.0  # Immediate positive cash release at t = 0!
    assert exit_opt.financing is not None and exit_opt.financing.immediate_cash_required_usd < -4.0

    # Under `collateral_return_enabled=True`: the exact same RFQ sale releases positive cash immediately!
    netted_sched = replace(PMUS_EMPIRICAL_FEES, collateral_return_enabled=True)
    fin_netted = compute_rfq_sale_financing(
        quantity=10.0,
        maker_ask_price=0.45,
        combo_maker_fee_usd=0.074,
        hours_to_settlement=48.0,
        pmus_fees=netted_sched,
    )
    assert fin_netted.immediate_free_bp_delta_usd > 4.4

    # Buying back a short combo (`-10 AB` at ask `$0.10`) releases `+$8.98+` of locked collateral immediately!
    short_combo = InventoryLot(
        VenueKind.PMUS,
        "crossd-AB",
        Fraction(-10),
        Fraction("0.45"),
        is_combo=True,
        combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")),
        lot_id="sAB",
        acquired_at_ms=200,
    )
    bb_opts = evaluate_lot_continuation_actions(
        short_combo,
        _mk_book("0.08", "0.10"),
        fair_prob_estimate=0.09,
        hours_to_settlement=72.0,
        owned_inventory=[lot_a, short_combo],
    )
    bb_exit = next(o for o in bb_opts if o.action is LotActionKind.CROSS_EXIT)
    assert bb_exit.net_cash_release_usd > 8.9
    assert bb_exit.financing is not None and bb_exit.financing.action_type == "short_buyback"


# --------------------------------------------------------------------------- #
# 2. Early Exit Reinvestment Dominance & Coupled Cash-Releasing Exit Unlock
# --------------------------------------------------------------------------- #


def test_early_exit_reinvestment_dominance_and_coupled_unlock_end_to_end() -> None:
    """Realizes Lean `early_exit_dominates_hold_iff_reinvestment` & `cash_releasing_exit_unlocks_coupled_gain`."""
    lot = InventoryLot(VenueKind.PMUS, "leg-exit", Fraction(10), Fraction("0.50"), lot_id="l_exit", acquired_at_ms=100)
    bk = _mk_book("0.58", "0.60")
    # At `ρ = 0`: HOLD (`fair=0.62`, expected `+$1.20`) beats CROSS_EXIT (`bid=0.58`, net `+$0.63`)
    low_rate = EndogenousCapitalRate(0.0, 0.0, 0.0, {VenueKind.PMUS: 0.0}, {VenueKind.PMUS: 0.0}, "zero")
    opts_lo = evaluate_lot_continuation_actions(
        lot, bk, fair_prob_estimate=0.62, hours_to_settlement=200.0,
        calibration_kind=CalibrationKind.EMPIRICAL_CALIBRATED, capital_rate=low_rate, owned_inventory=[lot],
    )
    assert opts_lo[0].action is LotActionKind.HOLD_TO_SETTLEMENT

    # At high endogenous `ρ = 0.001 / ($·hr)`: reinvestment `0.001 * $5.63 * 200h = +$1.126` > `+$0.57` gap -> CROSS_EXIT wins!
    hi_rate = EndogenousCapitalRate(0.001, 0.001, 0.001, {VenueKind.PMUS: 0.0}, {VenueKind.PMUS: 0.2}, "binding")
    opts_hi = evaluate_lot_continuation_actions(
        lot, bk, fair_prob_estimate=0.62, hours_to_settlement=200.0,
        calibration_kind=CalibrationKind.EMPIRICAL_CALIBRATED, capital_rate=hi_rate, owned_inventory=[lot],
    )
    assert opts_hi[0].action is LotActionKind.CROSS_EXIT
    hold_hi = next(o for o in opts_hi if o.action is LotActionKind.HOLD_TO_SETTLEMENT)
    assert opts_hi[0].sequence_value_usd > hold_hi.sequence_value_usd

    # End-to-end Controller + Stage 3 Executor coupled unlock:
    # Account starts with ONLY `$0.50` free PMUS cash + unencumbered `+10 leg-exit` (entry $0.50, bid $0.49, mid $0.50 ->
    # exiting alone loses ~-$0.27 vs holding!). Meanwhile a certified 3-leg sub-basket needs ~$3.00 BP and locks `+$1.20+`!
    now_ms = 1_700_000_000_000
    m_exit = UniversalMarket(
        venue=VenueKind.PMUS,
        market_id="leg-exit",
        event_id="ev-exit",
        category="macro",
        title="Exit Leg",
        best_bid=Fraction("0.49"),
        best_ask=Fraction("0.51"),
        bid_qty=Fraction(100),
        ask_qty=Fraction(100),
        orderbook=_mk_book("0.49", "0.51"),
        close_time_ms=now_ms + 72 * 3_600_000,
        metadata={"has_l2": True},
    )
    # 3-outcome single-winner event with bids 0.60, 0.60, 0.60 (sum = 1.80 > 1.0 -> certified short sub-basket!)
    sub_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS,
            market_id=f"sub-{i}",
            event_id="ev-sub-unlock",
            category="macro",
            title=f"Outcome {i}",
            best_bid=Fraction("0.60"),
            best_ask=Fraction("0.62"),
            bid_qty=Fraction(3),
            ask_qty=Fraction(3),
            orderbook=OrderBookLadder(
                bids=(PriceLevel(Fraction("0.60"), Fraction(3)),),
                asks=(PriceLevel(Fraction("0.62"), Fraction(3)),),
            ),
            close_time_ms=now_ms + 12 * 3_600_000,
            clearing_structure="mutually_exclusive",
            metadata={"has_l2": True},
        )
        for i in range(3)
    )
    snap = UniversalSnapshot(
        snapshot_id="s-coupled-unlock",
        captured_at_ms=now_ms,
        events=(
            UniversalEvent(VenueKind.PMUS, "ev-exit", "macro", "Exit Ev", markets=(m_exit,)),
            UniversalEvent(
                VenueKind.PMUS,
                "ev-sub-unlock",
                "macro",
                "Sub Unlock Ev",
                mutually_exclusive=True,
                markets=sub_mkts,
                metadata={"cardinality_k": 1, "has_explicit_tie_clause": False},
            ),
        ),
    )

    ctrl = UniversalBothSidesController()
    # Even with ONLY `$0.50` free PMUS BP, the sub-basket needs ~$3.75 BP; coupled allocator sells `leg-exit`
    # (+$4.73 cash release, -$0.27 vs hold) to fund the sub-basket (`+$1.90+` floor)!
    # Notice: give `pmus_budget_usd=6.0` for sub-basket sizing? Wait: sub-basket sizes to `venue_bp`;
    # here test direct coupled allocator & full Stage 3 execution with a `solve_coupled_sequence_allocation` check!
    exit_fin = compute_long_exit_financing(
        venue=VenueKind.PMUS, quantity=10.0, bid_price=0.49, taker_fee_usd=0.17, hours_to_settlement=72.0
    )
    entry_fin = compute_entry_financing(venue=VenueKind.PMUS, buying_power_required_usd=3.80, hours_to_settlement=12.0)
    c_exit = SequenceCandidate("lot_manage:l_exit", "lot_manage:l_exit", "lot_continuation", True, -0.27, -0.27, (exit_fin,))
    c_entry = SequenceCandidate("sub:ev", "sub:ev", "variable_qty_subbasket_lp", True, 1.90, 1.90, (entry_fin,))
    alloc = solve_coupled_sequence_allocation([c_exit, c_entry], free_bp_by_venue={VenueKind.PMUS: 0.50, VenueKind.KALSHI: 0.0})
    assert set(alloc.selected_candidate_ids) == {"lot_manage:l_exit", "sub:ev"}
    assert alloc.total_sequence_value_usd > 1.50
    assert alloc.lp_duality_gap_usd < 1e-6
    assert alloc.cash_released_by_selected_exits_usd > 4.50

    # And verify Stage 3 executes Phase 1 (cash-releasing exit) BEFORE Phase 2 (sub-basket)!
    summary = ctrl.run_cycle(
        snap,
        owned_inventory=[lot],
        free_bp_by_venue={VenueKind.PMUS: 4.50, VenueKind.KALSHI: 0.0},
        verified_tie_rule_event_ids=frozenset({"ev-sub-unlock"}),
    )
    # Now constrain executor to `$0.50` free PMUS cash + the owned `+10 leg-exit`, inject the coupled selection
    # selecting BOTH exit and sub-basket, and verify Phase 1 frees cash so Phase 2 succeeds!
    sub_dec = next(d for d in summary.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB)
    assert sub_dec.funded_policy is not None and sub_dec.funded_policy.incremental_buying_power_usd > 0.50
    summary_coupled = replace(
        summary,
        sequence_allocation=replace(
            summary.sequence_allocation,  # type: ignore[arg-type]
            selected_candidate_ids=("lot_manage:l_exit", sub_dec.decision_id),
        ),
    )
    eng = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY,
        starting_pmus_cash_usd=0.50,
        starting_kalshi_cash_usd=0.0,
    )
    eng.owned_inventory = [lot]
    # Account equity = $0.50 free cash + $5.00 owned lot (`10 @ $0.50`) = $5.50
    eng.risk.update_venue_equity(VenueKind.PMUS, Fraction("5.50"))
    receipts = eng.process_controller_cycle(summary_coupled, dry_run=True)
    assert len(receipts) == 2
    assert receipts[0].status == "lot_cross_exited" and receipts[0].accepted is True
    assert receipts[1].policy_id == sub_dec.funded_policy.policy_id and receipts[1].accepted is True
    assert eng.free_bp_by_venue[VenueKind.PMUS] > 0.0


# --------------------------------------------------------------------------- #
# 3. Endogenous Renewal Rate `ρ*` & Horizon-Weighted Lockup Pricing
# --------------------------------------------------------------------------- #


def test_coupled_policy_requires_the_resources_of_each_leg() -> None:
    pmus = compute_entry_financing(venue=VenueKind.PMUS, buying_power_required_usd=2.0, hours_to_settlement=1.0)
    options = compute_entry_financing(venue=VenueKind.OPRA_COB, buying_power_required_usd=3.0, hours_to_settlement=2.0)
    bundle = SequenceCandidate("bundle", "bundle", "joint_claim", True, 1.0, 1.0, (pmus, options))

    insufficient = {VenueKind.PMUS: 100.0, VenueKind.OPRA_COB: Fraction("2.99999999")}
    assert not solve_coupled_sequence_allocation((bundle,), free_bp_by_venue=insufficient).selected_candidate_ids

    funded = {VenueKind.PMUS: 2.0, VenueKind.OPRA_COB: 3.0}
    selected = solve_coupled_sequence_allocation((bundle,), free_bp_by_venue=funded)
    assert selected.selected_candidate_ids == ("bundle",)
    assert selected.net_cash_used_by_venue == funded
    assert bundle.dollar_hours_locked == 8.0


def test_competing_scopes_share_nested_executable_depth() -> None:
    from semarb.growth.coverable_policy import ConcreteOrderLeg

    venue = VenueKind.KALSHI
    book = OrderBookLadder(asks=(PriceLevel("0.4", 5), PriceLevel("0.5", 5)))

    def take(scope: str, limit: str, surplus: float) -> SequenceCandidate:
        leg = ConcreteOrderLeg(venue, "shared", "buy_yes", Fraction(5), Fraction(limit), False)
        financing = compute_entry_financing(venue=venue, buying_power_required_usd=3, hours_to_settlement=1)
        return SequenceCandidate(scope, scope, "joint_claim", True, surplus, surplus, (financing,), taking_legs=(leg,))

    choices = (take("first", "0.4", 3), take("duplicate", "0.4", 2), take("flexible", "0.5", 1))
    selected = solve_coupled_sequence_allocation(
        choices, free_bp_by_venue={venue: 100}, displayed_books={(venue, "shared"): book},
    )
    assert selected.selected_candidate_ids == ("first", "flexible")
    assert selected.lp_relaxation_upper_bound_usd == 4


def test_endogenous_renewal_rate_and_horizon_weighted_rfq_pricing() -> None:
    """Zero `0.05 * util_ratio`: slack cash stays at carry floor; binding cash pins exact Whittle rate & scales with `τ`."""
    c_fast = SequenceCandidate(
        "c_fast", "c_fast", "subbasket", True, 4.0, 4.0,
        (compute_entry_financing(venue=VenueKind.PMUS, buying_power_required_usd=40.0, hours_to_settlement=10.0),),
    )  # Whittle = 4 / 400 = 0.01 / ($·hr)
    c_med = SequenceCandidate(
        "c_med", "c_med", "subbasket", True, 2.0, 2.0,
        (compute_entry_financing(venue=VenueKind.PMUS, buying_power_required_usd=40.0, hours_to_settlement=20.0),),
    )  # Whittle = 2 / 800 = 0.0025 / ($·hr)
    c_slow = SequenceCandidate(
        "c_slow", "c_slow", "subbasket", True, 1.0, 1.0,
        (compute_entry_financing(venue=VenueKind.PMUS, buying_power_required_usd=40.0, hours_to_settlement=100.0),),
    )  # Whittle = 1 / 4000 = 0.00025 / ($·hr)

    # Slack cash ($150 > $120 demand) -> carry floor
    r_slack = derive_endogenous_renewal_rate([c_fast, c_med, c_slow], free_bp_by_venue={VenueKind.PMUS: 150.0, VenueKind.KALSHI: 0.0})
    assert r_slack.source == "slack_cash_carry_floor"
    assert r_slack.rho_clearing_per_dollar_hour == 0.0

    # Binding cash ($50 -> c_fast fits, c_med is marginal displaced!) -> exact Whittle rate `0.0025`!
    r_bind = derive_endogenous_renewal_rate([c_fast, c_med, c_slow], free_bp_by_venue={VenueKind.PMUS: 50.0, VenueKind.KALSHI: 0.0})
    assert r_bind.source == "endogenous_binding_candidate_whittle_rate"
    assert abs(r_bind.rho_clearing_per_dollar_hour - 0.0025) < 1e-9

    # Horizon weighting: 2-hour RFQ vs 200-hour RFQ under `r_bind` must price strictly differently!
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.40"), lot_id="lA", acquired_at_ms=100)
    rfq = _mk_rfq("rfq-h", "crossd-AB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="10")
    p_short = price_covered_rfq_two_sided(rfq, owned_inventory=[lot_a], capital_rate=r_bind, hours_to_settlement=2.0)
    p_long = price_covered_rfq_two_sided(rfq, owned_inventory=[lot_a], capital_rate=r_bind, hours_to_settlement=200.0)
    assert p_short is not None and p_long is not None
    assert p_short.maker_ask_price is not None and p_long.maker_ask_price is not None
    assert p_long.maker_ask_price > p_short.maker_ask_price + 0.20


# --------------------------------------------------------------------------- #
# 4. Competing RFQs on One Shared Lot (Incompatible vs. Complementary Disjoint)
# --------------------------------------------------------------------------- #


def test_competing_rfqs_incompatible_picks_higher_value_while_disjoint_selects_both() -> None:
    """Two incompatible RFQs on 10 A pick the winner via coupled MILP; complementary `AB` & `A(1-B)` BOTH execute!"""
    now_ms = 1_700_000_000_000
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.40"), lot_id="lA", acquired_at_ms=100)
    rfq_ab = _mk_rfq("rfq-AB", "crossd-AB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="6")
    rfq_ad = _mk_rfq("rfq-AD", "crossd-AD", [("leg-A", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], qty="10")
    rfq_ab_full = _mk_rfq("rfq-AB10", "crossd-AB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="10")
    rfq_anb = _mk_rfq("rfq-AnB", "crossd-AnB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL")], qty="10")

    # Incompatible pair (6 AB vs 10 AD) sharing 10 A (6 + 10 > 10!) -> `solve_coupled_sequence_allocation`
    # selects strictly the higher-surplus 10-lot `rfq-AD` and rejects the 6-lot `rfq-AB`!
    snap_incomp = UniversalSnapshot("s-incomp", now_ms, events=(), rfqs=(rfq_ab, rfq_ad))
    ctrl = UniversalBothSidesController()
    sum_incomp = ctrl.run_cycle(
        snap_incomp,
        owned_inventory=[lot_a],
        free_bp_by_venue={VenueKind.PMUS: 100.0, VenueKind.KALSHI: 0.0},
    )
    assert sum_incomp.sequence_allocation is not None
    sel_incomp = set(sum_incomp.sequence_allocation.selected_candidate_ids)
    assert len(sel_incomp) == 1
    assert "covered_rfq:rfq-AD" in sel_incomp
    assert sum_incomp.sequence_allocation.lp_duality_gap_usd < 1e-6

    # Complementary disjoint pair (`10 AB` and `10 A(1-B)`) sharing 10 A with ample BP -> BOTH selected simultaneously!
    snap_disj = UniversalSnapshot("s-disj", now_ms, events=(), rfqs=(rfq_ab_full, rfq_anb))
    sum_disj = ctrl.run_cycle(
        snap_disj,
        owned_inventory=[lot_a],
        free_bp_by_venue={VenueKind.PMUS: 100.0, VenueKind.KALSHI: 0.0},
    )
    assert sum_disj.sequence_allocation is not None
    sel_disj = set(sum_disj.sequence_allocation.selected_candidate_ids)
    assert sel_disj == {"covered_rfq:rfq-AB10", "covered_rfq:rfq-AnB"}


# --------------------------------------------------------------------------- #
# 5. Generalized Entailment Cover + General k-Winner CardinalityBound + Fail-Closed Proposals
# --------------------------------------------------------------------------- #


def test_generalized_entailment_cover_multihop_contrapositive_k2_cardinality_and_unlicensed_block() -> None:
    """Verifies multi-hop ladders, contrapositives, deadline ladders, general k=2 CardinalityBound,
    entailed parent exit protection, bounded shortfall `delta`, and fail-closed unlicensed proposals!"""
    now_ms = 1_700_000_000_000
    t_close = now_ms + 48 * 3_600_000

    # 5A. Auto-compiled monotone strike ladder (`BTC >= 100k` -> `BTC >= 110k` -> `BTC >= 120k`)
    btc_ev = UniversalEvent(
        VenueKind.PMUS,
        "ev-btc-ladder",
        "crypto",
        "BTC Price Ladder",
        markets=(
            UniversalMarket(VenueKind.PMUS, "btc-100k", "ev-btc-ladder", "crypto", "BTC >= 100k",
                            numeric_threshold=Fraction(100_000), threshold_direction="above", close_time_ms=t_close,
                            best_bid=Fraction("0.55"), best_ask=Fraction("0.57"), orderbook=_mk_book("0.55", "0.57")),
            UniversalMarket(VenueKind.PMUS, "btc-110k", "ev-btc-ladder", "crypto", "BTC >= 110k",
                            numeric_threshold=Fraction(110_000), threshold_direction="above", close_time_ms=t_close,
                            best_bid=Fraction("0.35"), best_ask=Fraction("0.37"), orderbook=_mk_book("0.35", "0.37")),
            UniversalMarket(VenueKind.PMUS, "btc-120k", "ev-btc-ladder", "crypto", "BTC >= 120k",
                            numeric_threshold=Fraction(120_000), threshold_direction="above", close_time_ms=t_close,
                            best_bid=Fraction("0.18"), best_ask=Fraction("0.20"), orderbook=_mk_book("0.18", "0.20")),
        ),
    )
    # 5B. Auto-compiled `PMUS_TIME_LADDER` ("by Dec 31" covers "by Jun 30")
    time_ev = UniversalEvent(
        VenueKind.PMUS,
        "ev-time-ladder",
        "macro",
        "Fed Cut By Date",
        collateral_return_type="PMUS_TIME_LADDER",
        markets=(
            UniversalMarket(VenueKind.PMUS, "cut-jun30", "ev-time-ladder", "macro", "By Jun 30", close_time_ms=now_ms + 30 * 86_400_000),
            UniversalMarket(VenueKind.PMUS, "cut-dec31", "ev-time-ladder", "macro", "By Dec 31", close_time_ms=now_ms + 180 * 86_400_000),
        ),
    )
    # 5C. Auto-compiled multi-winner `k = 2` CardinalityBound (`admissible_k_bounds = (2,)`, ZERO `k == 1` collapse!)
    # Uncertified PMUS metadata MUST emit 0 cardinality bounds; certified governing metadata MUST emit `k = 2`.
    top2_uncert = UniversalEvent(
        VenueKind.PMUS,
        "ev-top2-uncert",
        "sports",
        "Uncertified Top 2",
        markets=tuple(
            UniversalMarket(VenueKind.PMUS, f"top2u-m{i}", "ev-top2-uncert", "sports", f"Team {i}")
            for i in range(4)
        ),
        metadata={"admissible_k_bounds": (2,)},
    )
    top2_ev = UniversalEvent(
        VenueKind.PMUS,
        "ev-top2",
        "sports",
        "Finish Top 2",
        markets=tuple(
            UniversalMarket(VenueKind.PMUS, f"top2-m{i}", "ev-top2", "sports", f"Team {i}")
            for i in range(4)
        ),
        metadata={
            "admissible_k_bounds": (2,),
            "cardinality_k": 2,
            "cardinality_relation": "at_most",
            "cardinality_verified": True,
            "cardinality_bound_source": "verified_governing_terms",
        },
    )

    snap = UniversalSnapshot("s-ent", now_ms, events=(btc_ev, time_ev, top2_uncert, top2_ev))
    wm = UniversalLatentWorldModel()
    g = wm.build_universe_entailment_graph(snap)
    assert len(g.licensed_edges) >= 3
    assert len(g.cardinality_bounds) == 1 and g.cardinality_bounds[0].max_payout_sum_k == 2.0
    assert g.cardinality_bounds[0].event_id == "ev-top2"

    # Multi-hop exact entailment: `+10 (btc-100k)` covers `10 × (btc-120k ∧ D)` (2 hops)!
    lot_100 = InventoryLot(VenueKind.PMUS, "btc-100k", Fraction(10), Fraction("0.45"), lot_id="l100", acquired_at_ms=100)
    rfq_120_d = _mk_rfq("rfq-120D", "crossd-120D", [("btc-120k", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], qty="10")
    plan_120 = price_covered_rfq_two_sided(rfq_120_d, owned_inventory=[lot_100], entailment_graph=g)
    assert plan_120 is not None and plan_120.best_preexisting_cover is not None
    assert plan_120.policy is not None and plan_120.policy.executable_ready is True
    assert plan_120.policy.diagnostics["entailment_used"] is True
    assert plan_120.policy.diagnostics["entailment_shortfall_delta"] == 0.0

    # Contrapositive: `+10 NO(btc-120k)` covers `10 × (NO(btc-100k) ∧ D)`!
    lot_no_120 = InventoryLot(VenueKind.PMUS, "btc-120k", Fraction(-10), Fraction("0.20"), lot_id="lno120", acquired_at_ms=100)
    assert compute_pooled_portfolio_cover_capacity(
        [("btc-100k", "SIDE_SELL"), ("leg-D", "SIDE_BUY")],
        owned_inventory=[lot_no_120],
        entailment_graph=g,
    ) == 10.0

    # After selling `-10 (btc-110k ∧ B)` backed by `+10 (btc-100k)`:
    short_110_b = InventoryLot(
        VenueKind.PMUS, "crossd-110B", Fraction(-10), Fraction("0.48"),
        is_combo=True, combo_legs=(("btc-110k", "SIDE_BUY"), ("leg-B", "SIDE_BUY")),
        lot_id="s110B", acquired_at_ms=200,
    )
    inv_after = [lot_100, short_110_b]
    # 1) Exiting parent `+10 (btc-100k)` is HARD-BLOCKED (`free_exitable_qty == 0.0`) in pricer & executor!
    enc_100 = compute_lot_encumbrance_and_proceeds(lot_100, owned_inventory=inv_after, entailment_graph=g)
    assert enc_100.free_exitable_qty == 0.0
    eng = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY)
    eng.owned_inventory = list(inv_after)
    opts_raw = evaluate_lot_continuation_actions(lot_100, _mk_book("0.55", "0.57"), fair_prob_estimate=0.56, hours_to_settlement=24.0, owned_inventory=[lot_100])
    fake_cross = next(o for o in opts_raw if o.action is LotActionKind.CROSS_EXIT)
    rec_block = eng.execute_lot_continuation_action(lot_100, fake_cross, dry_run=True, entailment_graph=g)
    assert rec_block.accepted is False and "encumbered_cover_lot_exit_blocked" in (rec_block.block_reason or "")
    # 2) Double-promising to `btc-120k ∧ B` is HARD-BLOCKED (`0.0`)!
    assert compute_pooled_portfolio_cover_capacity([("btc-120k", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], owned_inventory=inv_after, entailment_graph=g) == 0.0
    # 3) Disjoint residual `btc-120k ∧ ¬B` stays 100% COVERED (`10.0`) across ALL fractional worlds!
    #    Whereas `btc-100k ∧ ¬(btc-110k)` vanishes at Boolean corners yet loses `-2.5` at fractional
    #    `(btc-100k=0.5, btc-110k=0.5, B=1.0)` -> post-action fractional verifier catches it (`q_cert == 0.0`, `q_hi == 10.0`)!
    assert compute_pooled_portfolio_cover_capacity([("btc-120k", "SIDE_BUY"), ("leg-B", "SIDE_SELL")], owned_inventory=inv_after, entailment_graph=g) == 10.0
    q_cert_frac, q_hi_frac = compute_post_action_cover_capacity_bounds(
        [("btc-100k", "SIDE_BUY"), ("btc-110k", "SIDE_SELL")],
        owned_inventory=inv_after,
        entailment_graph=g,
    )
    assert q_cert_frac == 0.0 and q_hi_frac == 10.0

    # Time ladder: owning `cut-dec31` covers `cut-jun30 ∧ D`!
    lot_dec = InventoryLot(VenueKind.PMUS, "cut-dec31", Fraction(10), Fraction("0.45"), lot_id="ldec", acquired_at_ms=100)
    assert compute_pooled_portfolio_cover_capacity([("cut-jun30", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], owned_inventory=[lot_dec], entailment_graph=g) == 10.0

    # General multi-winner `k = 2` CardinalityBound (`∑_{i=0..3} y_i <= 2`):
    # ONE `10 NO(top2-m0)` is NOT enough (`0.0`), while TWO `10 NO(top2-m0) + 10 NO(top2-m1)` COVER `10 (top2-m2 ∧ D)` (`10.0`)!
    no_m0 = InventoryLot(VenueKind.PMUS, "top2-m0", Fraction(-10), Fraction("0.80"), lot_id="nm0", acquired_at_ms=100)
    no_m1 = InventoryLot(VenueKind.PMUS, "top2-m1", Fraction(-10), Fraction("0.80"), lot_id="nm1", acquired_at_ms=100)
    assert compute_pooled_portfolio_cover_capacity([("top2-m2", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], owned_inventory=[no_m0], entailment_graph=g) == 0.0
    assert compute_pooled_portfolio_cover_capacity([("top2-m2", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], owned_inventory=[no_m0, no_m1], entailment_graph=g) == 10.0

    # Licensed bounded shortfall (`delta = 0.08`) raises required ask floor by exact `delta`!
    g_delta = EntailmentCoverGraph(
        edges=(
            EntailmentEdge(("parent-P", "SIDE_BUY"), ("child-C", "SIDE_BUY"), shortfall_bound_delta=0.08, licensed_by_governing_evidence=True, provenance="s1_bounded"),
            EntailmentEdge(("unver-U", "SIDE_BUY"), ("child-C", "SIDE_BUY"), shortfall_bound_delta=0.0, licensed_by_governing_evidence=False, provenance="latent_guess"),
        )
    )
    lot_p = InventoryLot(VenueKind.PMUS, "parent-P", Fraction(10), Fraction("0.40"), lot_id="lp", acquired_at_ms=100)
    lot_u = InventoryLot(VenueKind.PMUS, "unver-U", Fraction(10), Fraction("0.40"), lot_id="lu", acquired_at_ms=100)
    rfq_c = _mk_rfq("rfq-C", "crossd-CD", [("child-C", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], qty="10")
    plan_delta = price_covered_rfq_two_sided(
        rfq_c, owned_inventory=[lot_p], entailment_graph=g_delta, max_entailment_shortfall_delta=0.10
    )
    assert plan_delta is not None and plan_delta.policy is not None and plan_delta.maker_ask_price is not None
    assert plan_delta.policy.executable_ready is True
    assert abs(plan_delta.policy.diagnostics["entailment_shortfall_delta"] - 0.08) < 1e-9
    assert plan_delta.maker_ask_price > 0.40 + 0.08  # Must cover basis + shortfall + combo maker fee!

    # Unlicensed semantic proposal (`licensed_by_governing_evidence=False`) MUST NEVER certify cover!
    plan_unver = price_covered_rfq_two_sided(
        rfq_c, owned_inventory=[lot_u], entailment_graph=g_delta, max_entailment_shortfall_delta=0.50
    )
    assert plan_unver is not None and plan_unver.best_preexisting_cover is None
    assert plan_unver.policy is not None and plan_unver.policy.executable_ready is False


def test_fractional_entailment_mccormick_amgm_soundness_codex_witnesses() -> None:
    """Falsifies Boolean-corner unsoundness under `B <= A` (`fractional_entailment_quadratic_deficit_witness`):
    1. Codex's exact witness: `+1 C - 1 B(1 - A)` under `B <= A` vanishes at all 3 Boolean corners,
       yet pays `0.25` at `A = B = 0.5` -> Certified Continuous McCormick + AM-GM LP returns EXACT `0.75`!
    2. Parent quadratic witness: `+10 (A ∧ B) - 10 B` under `B <= A` vanishes at Boolean corners,
       yet loses `-2.50` at `A = B = 0.5` -> MUST NOT certify cover (`0.0`)!
    3. Compound fractional over-promise witness: `+10 A - 10 (B ∧ D) - 10 (A ∧ ¬B)` under `B <= A`
       vanishes at Boolean corners, yet loses `-2.50` at `(A=0.5, B=0.5, D=1)` -> MUST NOT certify cover!
    """
    g = EntailmentCoverGraph(
        edges=(
            EntailmentEdge(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY"), shortfall_bound_delta=0.0, licensed_by_governing_evidence=True),
        )
    )
    # 1) Codex witness: `+1 C` with open short `-1 (B ∧ ¬A)` -> exact fractional capacity for `C ∧ D` is `0.75`!
    lot_c = InventoryLot(VenueKind.PMUS, "leg-C", Fraction(1), Fraction("0.40"), lot_id="lC", acquired_at_ms=100)
    short_b_na = InventoryLot(
        VenueKind.PMUS, "crossd-BnA", Fraction(-1), Fraction("0.10"),
        is_combo=True, combo_legs=(("leg-B", "SIDE_BUY"), ("leg-A", "SIDE_SELL")),
        lot_id="sBnA", acquired_at_ms=200,
    )
    # Global check: `1 C - 1 B(1-A)` can go negative at `C=0, A=B=0.5` (-0.25 < 0), so global portfolio is uncovered;
    # WITH `+1 A` covering the `-1 B(1-A)` obligation (since `A - B(1-A) >= 0` everywhere on `0 <= B <= A <= 1`!),
    # test exact capacity of `+1 C + 1 A - 1 B(1-A)` for selling `C ∧ D` (where `C = 1, D = 1` leaves `A - B(1-A) >= 0` -> 1.0),
    # AND test exact `_min_portfolio_residual_under_condition` on `[lot_c, short_b_na]` conditioned on `C = 1` -> EXACT `0.75`!
    from semarb.growth.coverable_policy import _min_portfolio_residual_under_condition

    cap_c, _, _ = _min_portfolio_residual_under_condition(
        venue=VenueKind.PMUS,
        owned_inventory=[lot_c, short_b_na],
        committed_obligations=(),
        fixed_literals=[("leg-C", "SIDE_BUY")],
        entailment_graph=g,
    )
    assert abs(cap_c - 0.75) < 1e-6  # Exact `1 - 1/4 = 0.75`, NEVER unsound Boolean corner `1.00`!

    # 2) Parent quadratic witness: `+10 (A ∧ B)` does NOT cover `-10 B` at fractional `A = B = 0.5`!
    lot_ab = InventoryLot(
        VenueKind.PMUS, "crossd-AB", Fraction(10), Fraction("0.30"),
        is_combo=True, combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")),
        lot_id="lAB", acquired_at_ms=100,
    )
    short_b_comb = InventoryLot(
        VenueKind.PMUS, "crossd-BD", Fraction(-10), Fraction("0.40"),
        is_combo=True, combo_legs=(("leg-B", "SIDE_BUY"), ("leg-D", "SIDE_BUY")),
        lot_id="sBD", acquired_at_ms=200,
    )
    assert compute_pooled_portfolio_cover_capacity(
        [("leg-B", "SIDE_BUY"), ("leg-E", "SIDE_BUY")],
        owned_inventory=[lot_ab, short_b_comb],
        entailment_graph=g,
    ) == 0.0

    # 3) Compound fractional over-promise: `+10 A - 10 (B ∧ D) - 10 (A ∧ ¬B)` loses -$2.50 at (0.5, 0.5, 1) -> global non-negativity catches it!
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.50"), lot_id="lA", acquired_at_ms=100)
    short_a_nb = InventoryLot(
        VenueKind.PMUS, "crossd-AnB", Fraction(-10), Fraction("0.30"),
        is_combo=True, combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL")),
        lot_id="sAnB", acquired_at_ms=250,
    )
    assert compute_pooled_portfolio_cover_capacity(
        [("leg-A", "SIDE_BUY"), ("leg-E", "SIDE_BUY")],
        owned_inventory=[lot_a, short_b_comb, short_a_nb],
        entailment_graph=g,
    ) == 0.0


# --------------------------------------------------------------------------- #
# 6. Ranked Sequence VoI, Honest Continuation Bounds & Paper Bankroll Conservation
# --------------------------------------------------------------------------- #


def test_ranked_sequence_voi_honest_continuation_bounds_and_paper_bankroll_conservation() -> None:
    """Verifies real non-zero `funded_voi_nats`, no single-print collapse, and zero paper cash reset across cycles!"""
    # 6A. Ranked Sequence VoI puts fast high-regret queries strictly above slow small ones
    ranked = rank_information_actions_by_sequence_voi(
        [
            ("q_slow", "verify_tie:ev1", "subbasket", 0.50, 2.0),
            ("q_fast", "fetch_l2:ev2", "subbasket", 1.00, 0.05),
        ],
        initial_wealth_usd=178.14,
        best_executable_rate_usd_per_hour=0.50,
    )
    assert ranked[0].decision_id == "q_fast"
    assert ranked[0].funded_voi_nats > 0.0 and ranked[0].dominates_best_executable_rate is True
    assert ranked[0].voi_rate_usd_per_hour > ranked[1].voi_rate_usd_per_hour

    # 6B. Continuation bounds refuse 1-print and 2-print point collapse, and tighten monotonically from n=5 -> n=50!
    rfq = _mk_rfq("r-cb", "crossd-CB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="10")
    t1 = (PublicRFQTradePrint("t1", "crossd-CB", Fraction("0.22"), Fraction(10), "buy", 1000),)
    t2 = t1 + (PublicRFQTradePrint("t2", "crossd-CB", Fraction("0.22"), Fraction(10), "buy", 2000),)
    assert estimate_public_print_price_ranges(snapshot_rfqs=(rfq,), snapshot_rfq_trades=t1) == {}
    assert estimate_public_print_price_ranges(snapshot_rfqs=(rfq,), snapshot_rfq_trades=t2) == {}
    t5 = tuple(PublicRFQTradePrint(f"a{i}", "crossd-CB", Fraction("0.22"), Fraction(10), "buy", 1000 + i) for i in range(5))
    t50 = tuple(PublicRFQTradePrint(f"b{i}", "crossd-CB", Fraction("0.22"), Fraction(10), "buy", 1000 + i) for i in range(50))
    lo5, hi5 = estimate_public_print_price_ranges(snapshot_rfqs=(rfq,), snapshot_rfq_trades=t5)["r-cb"]
    lo50, hi50 = estimate_public_print_price_ranges(snapshot_rfqs=(rfq,), snapshot_rfq_trades=t50)["r-cb"]
    assert hi5 > lo5  # NEVER a zero-width point interval!
    assert hi50 > lo50
    assert (hi50 - lo50) < (hi5 - lo5)  # Tightens strictly with independent evidence!

    # 6C. Paper-mode multi-cycle bankroll conservation (Codex Step 5498 defect permanently closed!):
    # Live exchange reports flat $155.4499 PMUS + $22.69 Kalshi. After Cycle 1 paper trade spends $100.00,
    # Cycle 2 `reconcile_live_accounts_read_only()` MUST report `$0.0000` live cash drift AND keep
    # paper `free_bp_by_venue[PMUS] == $55.4499` (NEVER resetting back to `$155.4499`!)
    mock_creds = MagicMock()
    mock_creds.pmus = MagicMock()
    mock_creds.pmus.sign_headers.return_value = {}
    mock_creds.kalshi = MagicMock()
    mock_creds.kalshi.sign_headers.return_value = {}

    def _fake_get(url: str, **kwargs: object) -> MagicMock:
        resp = MagicMock()
        resp.status_code = 200
        if "/v1/account/balances" in url:
            resp.json.return_value = {"balances": [{"buyingPower": "155.4499", "marginRequirement": "0"}]}
        elif "/v1/portfolio/positions" in url:
            resp.json.return_value = {"positions": {}}
        elif "/v1/portfolio/activities" in url:
            resp.json.return_value = {"activities": [], "eof": True}
        elif "/trade-api/v2/portfolio/balance" in url:
            resp.json.return_value = {"balance": 2269}
        elif "/trade-api/v2/portfolio/positions" in url:
            resp.json.return_value = {"market_positions": []}
        return resp

    eng = UniversalExecutionEngine(creds=mock_creds, execution_mode=ExecutionMode.PAPER_ONLY, ledger_path=":memory:")
    eng.http = MagicMock()
    eng.http.get.side_effect = _fake_get

    # Cycle 1 initial sync anchors baseline to $155.4499 + $22.6900
    rec1 = eng.reconcile_live_accounts_read_only()
    assert abs(rec1.unattributed_cash_drift_usd) < 1e-6
    assert abs(eng.free_bp_by_venue[VenueKind.PMUS] - 155.4499) < 1e-6

    # Simulate Cycle 1 paper fill locking $100.00 of PMUS buying power into a paper lot
    eng.owned_inventory.append(
        InventoryLot(VenueKind.PMUS, "paper-leg", Fraction(200), Fraction("0.50"), lot_id="paper:1", acquired_at_ms=500)
    )
    eng.free_bp_by_venue[VenueKind.PMUS] -= 100.0
    eng.scoreboard.open_locked_bp_usd += 100.0

    # Cycle 2 live reconciliation checks live exchange (still flat $155.4499) -> MUST keep paper free BP at $55.4499!
    rec2 = eng.reconcile_live_accounts_read_only()
    assert abs(rec2.unattributed_cash_drift_usd) < 1e-6
    assert abs(eng.free_bp_by_venue[VenueKind.PMUS] - 55.4499) < 1e-6


# --------------------------------------------------------------------------- #
# 7. Pillar 8.2 — Post-Action Successor Portfolio, Fractional Bisection,
#    Attainable Incremental Delivery Pricing & Prefix Cash Feasibility
# --------------------------------------------------------------------------- #


def test_post_fill_customer2_selected_by_allocator_despite_zero_free_exitable_qty() -> None:
    """Codex Bug 1 permanently closed: `+10 A` with filled `-10 AB` has `free_exitable_qty == 0`
    yet `10.0` complementary residual capacity -> controller allocator MUST select Customer 2!"""
    now_ms = 1_700_000_000_000
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.40"), lot_id="lA", acquired_at_ms=100)
    short_ab = InventoryLot(
        VenueKind.PMUS, "crossd-AB", Fraction(-10), Fraction("0.45"),
        is_combo=True, combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")),
        lot_id="sAB", acquired_at_ms=200,
    )
    rfq_c2 = _mk_rfq("rfq-AnB", "crossd-AnB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL")], qty="10")
    ctrl = UniversalBothSidesController()

    # Case A: Customer 2 arrives ALONE after Customer 1 is filled
    snap_alone = UniversalSnapshot("s-c2-alone", now_ms, events=(), rfqs=(rfq_c2,))
    summ = ctrl.run_cycle(snap_alone, owned_inventory=[lot_a, short_ab], free_bp_by_venue={VenueKind.PMUS: 100.0, VenueKind.KALSHI: 0.0})
    assert summ.covered_rfq_plans[0].policy is not None and summ.covered_rfq_plans[0].policy.executable_ready is True
    assert summ.sequence_allocation is not None
    assert "covered_rfq:rfq-AnB" in summ.sequence_allocation.selected_candidate_ids

    # Execute through Stage 3 engine -> accepted cleanly!
    eng = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY, starting_pmus_cash_usd=100.0, starting_kalshi_cash_usd=0.0)
    eng.owned_inventory = [lot_a, short_ab]
    recs = eng.process_controller_cycle(summ, dry_run=True)
    assert len(recs) == 1 and recs[0].accepted is True

    # Case B: TWO incompatible Customer-2 RFQs (`6 A(1-B)C` vs `10 A(1-B)D`) arrive on `+10 A - 10 AB`
    # (`free_exitable_qty == 0`!) -> allocator MUST select higher-value `10 A(1-B)D` (NOT reject both!)
    rfq_c2_small = _mk_rfq("rfq-AnBC", "crossd-AnBC", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL"), ("leg-C", "SIDE_BUY")], qty="6")
    rfq_c2_big = _mk_rfq("rfq-AnBD", "crossd-AnBD", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL"), ("leg-D", "SIDE_BUY")], qty="10")
    snap_two = UniversalSnapshot("s-c2-two", now_ms, events=(), rfqs=(rfq_c2_small, rfq_c2_big))
    summ_two = ctrl.run_cycle(snap_two, owned_inventory=[lot_a, short_ab], free_bp_by_venue={VenueKind.PMUS: 100.0, VenueKind.KALSHI: 0.0})
    assert summ_two.sequence_allocation is not None
    assert set(summ_two.sequence_allocation.selected_candidate_ids) == {"covered_rfq:rfq-AnBD"}


def test_post_action_global_fractional_capacity_and_bisection_tranche() -> None:
    """Codex Bug 2 permanently closed (`post_action_global_residual_iff_safe_tranche`):
    Conditioning on `H(w) = 1` overstates fractional capacity under `B <= A`; post-action global
    verification returns exact `q_cert = 0.0` on `+10A - 10BD` vs `A(1-B)`, and bisects cleanly
    to certified tranche `q_cert = 5.0` (with refinement gap `[5.0, 10.0]`) on `+10A - 5BD`!"""
    g = EntailmentCoverGraph(edges=(EntailmentEdge(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY"), 0.0, True),))
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.50"), lot_id="lA", acquired_at_ms=100)
    short_bd_10 = InventoryLot(
        VenueKind.PMUS, "crossd-BD", Fraction(-10), Fraction("0.40"),
        is_combo=True, combo_legs=(("leg-B", "SIDE_BUY"), ("leg-D", "SIDE_BUY")),
        lot_id="sBD10", acquired_at_ms=200,
    )
    short_bd_5 = InventoryLot(
        VenueKind.PMUS, "crossd-BD", Fraction(-5), Fraction("0.40"),
        is_combo=True, combo_legs=(("leg-B", "SIDE_BUY"), ("leg-D", "SIDE_BUY")),
        lot_id="sBD5", acquired_at_ms=200,
    )
    # Fully encumbered at fractional (0.5, 0.5, 1): `R = 0`, `H = 0.25` -> `q_cert == 0.0`, `q_hi == 10.0`!
    q_cert_0, q_hi_0 = compute_post_action_cover_capacity_bounds(
        [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL")],
        owned_inventory=[lot_a, short_bd_10],
        entailment_graph=g,
    )
    assert q_cert_0 == 0.0 and q_hi_0 == 10.0

    # Partially encumbered (`-5 BD` on `+10 A`): bisection certifies `q_cert = 5.0` immediately while retaining `q_hi = 10.0`!
    q_cert_5, q_hi_5 = compute_post_action_cover_capacity_bounds(
        [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL")],
        owned_inventory=[lot_a, short_bd_5],
        entailment_graph=g,
    )
    assert abs(q_cert_5 - 5.0) < 1e-4 and q_hi_5 == 10.0


def test_successor_residual_incremental_delivery_pricing_and_breakeven_acceptance() -> None:
    """Realizes Lean `successor_residual_incremental_delivery_pricing`: unlocks attainable
    Customer-1 asks below sunk parent cost `c_A` as a cold-start candidate,
    bounded standalone drawdown, and exact break-even second-customer acceptance probability!"""
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.75"), lot_id="lA", acquired_at_ms=100)
    rfq_ab = _mk_rfq("rfq-AB-att", "crossd-AB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="10", leg_bid="0.40", leg_ask="0.44")

    # Standalone mode demands ask > $0.76 (unattainable for a $0.40 combo!)
    p_standalone = price_covered_rfq_two_sided(rfq_ab, owned_inventory=[lot_a])
    assert p_standalone is not None and p_standalone.maker_ask_price is not None
    assert p_standalone.maker_ask_price > 0.75

    # Successor-incremental mode with evidenced successor residual `[0.38, 0.42]` & $4.00 standalone drawdown budget:
    p_inc = price_covered_rfq_two_sided(
        rfq_ab,
        owned_inventory=[lot_a],
        successor_residual_bounds=(0.38, 0.42),
        max_standalone_drawdown_usd=4.00,
        expected_second_customer_net_unit=0.41,
        fallback_residual_unit=0.0,
    )
    assert p_inc is not None and p_inc.policy is not None and p_inc.maker_ask_price is not None
    assert not p_inc.policy.executable_ready
    assert p_inc.maker_ask_price < 0.42  # Attainable public-market ask (~$0.38)!
    assert p_inc.policy.calibration_kind is CalibrationKind.UNCALIBRATED_PRIOR
    assert p_inc.policy.diagnostics["standalone_ask_floor_usd"] < 0.0
    assert p_inc.policy.diagnostics["incremental_sequence_surplus_usd"] > 0.0
    be_c2 = p_inc.policy.diagnostics["breakeven_second_customer_acceptance_prob"]
    assert be_c2 is not None and 0.85 < be_c2 < 1.0  # Exact break-even Customer-2 acceptance!

    # Too-tight standalone drawdown budget ($1.00 < $3.80 standalone loss) MUST hard-block!
    p_blocked = price_covered_rfq_two_sided(
        rfq_ab,
        owned_inventory=[lot_a],
        successor_residual_bounds=(0.38, 0.42),
        max_standalone_drawdown_usd=1.00,
    )
    assert p_blocked is not None and p_blocked.policy is not None
    assert p_blocked.policy.executable_ready is False
    assert "standalone_drawdown_exceeds_budget" in (p_blocked.policy.block_reason or "")


def test_prefix_cash_feasibility_blocks_phase2_when_phase1_exit_misses() -> None:
    """Realizes Lean `prefix_cash_feasibility_under_partial_release`: if a coupled Phase-1 exit
    misses (0 filled), Phase-2 entries depending on that cash are cleanly blocked and cash >= 0!"""
    from semarb.live.execution_state import OrderLifecycleState
    from semarb.live.universal_executor import ParsedV2OrderResponse

    now_ms = 1_700_000_000_000
    lot = InventoryLot(VenueKind.PMUS, "leg-exit", Fraction(10), Fraction("0.50"), lot_id="l_exit", acquired_at_ms=100)
    m_exit = UniversalMarket(
        venue=VenueKind.PMUS, market_id="leg-exit", event_id="ev-exit", category="macro", title="Exit Leg",
        best_bid=Fraction("0.49"), best_ask=Fraction("0.51"), bid_qty=Fraction(100), ask_qty=Fraction(100),
        orderbook=_mk_book("0.49", "0.51"), close_time_ms=now_ms + 72 * 3_600_000, metadata={"has_l2": True},
    )
    sub_mkts = tuple(
        UniversalMarket(
            venue=VenueKind.PMUS, market_id=f"sub-{i}", event_id="ev-sub-pf", category="macro", title=f"O{i}",
            best_bid=Fraction("0.60"), best_ask=Fraction("0.62"), bid_qty=Fraction(3), ask_qty=Fraction(3),
            orderbook=OrderBookLadder(bids=(PriceLevel(Fraction("0.60"), Fraction(3)),), asks=(PriceLevel(Fraction("0.62"), Fraction(3)),)),
            close_time_ms=now_ms + 12 * 3_600_000, clearing_structure="mutually_exclusive", metadata={"has_l2": True},
        )
        for i in range(3)
    )
    snap = UniversalSnapshot(
        "s-pf", now_ms,
        events=(
            UniversalEvent(VenueKind.PMUS, "ev-exit", "macro", "Exit Ev", markets=(m_exit,)),
            UniversalEvent(VenueKind.PMUS, "ev-sub-pf", "macro", "Sub PF", mutually_exclusive=True, markets=sub_mkts, metadata={"cardinality_k": 1, "has_explicit_tie_clause": False}),
        ),
    )
    ctrl = UniversalBothSidesController()
    summ = ctrl.run_cycle(snap, owned_inventory=[lot], free_bp_by_venue={VenueKind.PMUS: 4.50, VenueKind.KALSHI: 0.0}, verified_tie_rule_event_ids=frozenset({"ev-sub-pf"}))
    sub_dec = next(d for d in summ.decisions if d.action_kind is DecisionActionKind.ACT_STRUCTURAL_ARB)
    summ_coupled = replace(
        summ,
        sequence_allocation=replace(summ.sequence_allocation, selected_candidate_ids=("lot_manage:l_exit", sub_dec.decision_id)),  # type: ignore[arg-type]
    )

    eng = UniversalExecutionEngine(execution_mode=ExecutionMode.PAPER_ONLY, starting_pmus_cash_usd=0.50, starting_kalshi_cash_usd=0.0)
    eng.owned_inventory = [lot]
    eng.risk.update_venue_equity(VenueKind.PMUS, Fraction("5.50"))
    # Mock Phase-1 IOC exit to MISS (`EXPIRED`, `filled_qty=0`)!
    eng._submit_pmus_v2_order = MagicMock(  # type: ignore[method-assign]
        return_value=({}, ParsedV2OrderResponse("ord-miss", OrderLifecycleState.EXPIRED, Fraction(0), Fraction(10), None, Fraction(0), {}))
    )
    recs = eng.process_controller_cycle(summ_coupled, dry_run=True)
    assert len(recs) == 2
    assert recs[0].status == "lot_cross_exit_unfilled" and recs[0].accepted is False
    assert eng.last_phase1_prefix_report["pmus"]["confirmed_release_usd"] == 0.0
    assert recs[1].accepted is False and "insufficient_buying_power" in (recs[1].block_reason or "")
    assert abs(eng.free_bp_by_venue[VenueKind.PMUS] - 0.50) < 1e-6  # Spendable cash strictly >= 0 on EVERY prefix!


def test_kway_joint_successor_cutting_plane_and_frechet_successor_bounds() -> None:
    """Adversarial k-way coexistence + model-free Fréchet successor residual wiring:
    1) On `+10 A`, three RFQs (`4 AB`, `4 AC`, `4 AD`) ALL pass pairwise (`8 <= 10`) yet fail
       3-way (`12 > 10` at `A=B=C=D=1`) -> lazy-constraint cutting-plane loop MUST select at most 2!
    2) `can_portfolio_support_joint_actions` rejects oversized exits (`q_ex > q_abs`) cleanly.
    3) `estimate_successor_residual_bounds` computes exact model-free Fréchet `(bid_A - ask_B, ...)`
       and `expected_pnl_interval_usd[0] == policy.settlement_floor_usd` stays strictly honest!"""
    from semarb.growth.coverable_policy import can_portfolio_support_joint_actions
    from semarb.live.universal_executor import estimate_successor_residual_bounds

    now_ms = 1_700_000_000_000
    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.40"), lot_id="lA", acquired_at_ms=100)
    rfq1 = _mk_rfq("rfq-4AB", "crossd-AB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="4")
    rfq2 = _mk_rfq("rfq-4AC", "crossd-AC", [("leg-A", "SIDE_BUY"), ("leg-C", "SIDE_BUY")], qty="4")
    rfq3 = _mk_rfq("rfq-4AD", "crossd-AD", [("leg-A", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], qty="4")

    # Sanity: every pair fits (`8 <= 10`), all 3 together fail (`12 > 10`), oversized exit fails!
    assert can_portfolio_support_joint_actions(
        owned_inventory=[lot_a],
        additional_short_combos=[
            ([("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], 4.0),
            ([("leg-A", "SIDE_BUY"), ("leg-C", "SIDE_BUY")], 4.0),
        ],
    ) is True
    assert can_portfolio_support_joint_actions(
        owned_inventory=[lot_a],
        additional_short_combos=[
            ([("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], 4.0),
            ([("leg-A", "SIDE_BUY"), ("leg-C", "SIDE_BUY")], 4.0),
            ([("leg-A", "SIDE_BUY"), ("leg-D", "SIDE_BUY")], 4.0),
        ],
    ) is False
    assert can_portfolio_support_joint_actions(owned_inventory=[lot_a], exit_lot_slices=[("lA", 12.0)]) is False

    # Controller MUST enforce 3-way joint post-action feasibility via cutting plane -> selects 2 of 3!
    ctrl = UniversalBothSidesController()
    snap = UniversalSnapshot("s-3way", now_ms, events=(), rfqs=(rfq1, rfq2, rfq3))
    summ = ctrl.run_cycle(snap, owned_inventory=[lot_a], free_bp_by_venue={VenueKind.PMUS: 100.0, VenueKind.KALSHI: 0.0})
    assert summ.sequence_allocation is not None
    sel_rfqs = [cid for cid in summ.sequence_allocation.selected_candidate_ids if cid.startswith("covered_rfq:")]
    assert len(sel_rfqs) == 2
    sel_combos = [
        (pl.constituent_signed_legs, float(pl.requested_qty_contracts))
        for pl in summ.covered_rfq_plans
        if pl.policy is not None and pl.policy.policy_id in sel_rfqs and pl.requested_qty_contracts is not None
    ]
    assert can_portfolio_support_joint_actions(owned_inventory=[lot_a], additional_short_combos=sel_combos) is True

    # Model-free Fréchet successor bounds (`bid_A = 0.74, ask_B = 0.36 -> V_res_lo = 0.38`) + honest interval floor!
    lot_hi = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.75"), lot_id="lA_hi", acquired_at_ms=100)
    rfq_10 = _mk_rfq("rfq-10AB", "crossd-10AB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")], qty="10")
    books = {"leg-A": _mk_book("0.74", "0.76"), "leg-B": _mk_book("0.34", "0.36")}
    succ_b = estimate_successor_residual_bounds(
        owned_inventory=[lot_hi],
        snapshot_rfqs=[rfq_10],
        snapshot_books_by_id=books,
    )
    assert "rfq-10AB" in succ_b
    assert abs(succ_b["rfq-10AB"][0] - 0.38) < 1e-6 and abs(succ_b["rfq-10AB"][1] - 0.66) < 1e-6
    snap2 = UniversalSnapshot("s-succ", now_ms, events=(), rfqs=(rfq_10,))
    summ2 = ctrl.run_cycle(
        snap2,
        owned_inventory=[lot_hi],
        free_bp_by_venue={VenueKind.PMUS: 100.0, VenueKind.KALSHI: 0.0},
        successor_residual_bounds_by_rfq=succ_b,
        max_standalone_drawdown_usd=4.50,
    )
    pol2 = summ2.covered_rfq_plans[0].policy
    assert pol2 is not None and not pol2.executable_ready
    assert pol2.calibration_kind is CalibrationKind.UNCALIBRATED_PRIOR
    assert abs(pol2.diagnostics["expected_pnl_interval_usd"][0] - pol2.settlement_floor_usd) < 1e-5
    assert pol2.diagnostics["expected_pnl_interval_usd"][0] < 0.0
    assert pol2.diagnostics["incremental_sequence_surplus_usd"] > 0.0


def test_multi_parent_proceeds_conservation_and_post_wave1_zero_successor_residual() -> None:
    """Adversarial real-tape invariants caught on S1..S8 public-print replay:
    1) Multi-parent proceeds conservation: owning `18 A ($0.53)` + `13 B ($0.75)` and selling `20 AB`
       must allocate `20 AB`'s proceeds strictly ONCE (`sum_l credit(l) <= net_proceeds`), NEVER
       double-counting the same `$8.57` onto both `A` and `B` — AND must stay invariant when `18 A`
       is split into `9 A + 9 A`!
    2) Post-Wave-1 zero successor residual: after `+10 A` sells `-10 AB` in Wave 1, calling
       `estimate_successor_residual_bounds` for Wave 2 (`10 A(1 - B)`) MUST see that `R_after = 0`
       and return NO phantom `AB` residual credit (preventing Wave 2 ask collapse to `$0.0002`)!"""
    from semarb.growth.coverable_policy import _canonical_prior_proceeds_by_lot_id
    from semarb.live.universal_executor import estimate_successor_residual_bounds

    lot_a = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(18), Fraction("0.53"), lot_id="lA", acquired_at_ms=100)
    lot_b = InventoryLot(VenueKind.PMUS, "leg-B", Fraction(13), Fraction("0.75"), lot_id="lB", acquired_at_ms=100)
    short_ab = InventoryLot(
        VenueKind.PMUS, "crossd-AB", Fraction(-20), Fraction("0.42"),
        is_combo=True, combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")),
        lot_id="sAB20", acquired_at_ms=200,
    )
    # 1a) Exact conservation across overlapping parents A and B
    credits = _canonical_prior_proceeds_by_lot_id([lot_a, lot_b, short_ab])
    fee_u = float(PMUS_EMPIRICAL_FEES.maker_fee(Fraction("0.42"), Fraction(1), is_combo=True))
    total_net_ab = 20.0 * (0.42 - fee_u)
    assert abs((credits[id(lot_a)] + credits[id(lot_b)]) - total_net_ab) < 1e-6
    assert abs(credits[id(lot_a)] - total_net_ab * (18.0 / 20.0)) < 1e-6
    assert abs(credits[id(lot_b)] - total_net_ab * (2.0 / 20.0)) < 1e-6

    # Pricing a fresh `B ∧ C` RFQ against `lot_b` must keep `B`'s true unrecovered basis (~$8.90), NOT ~$1.35!
    rfq_bc = _mk_rfq("rfq-BC", "crossd-BC", [("leg-B", "SIDE_BUY"), ("leg-C", "SIDE_BUY")], qty="10")
    plan_bc = price_covered_rfq_two_sided(rfq_bc, owned_inventory=[lot_a, lot_b, short_ab])
    assert plan_bc is not None and plan_bc.maker_ask_price is not None
    assert plan_bc.maker_ask_price > 0.70

    # 1b) Lot-split invariance: splitting `18 A` into `9 A + 9 A` produces the EXACT same quote on `B ∧ C` and `A ∧ ¬B`!
    lot_a1 = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(9), Fraction("0.53"), lot_id="lA1", acquired_at_ms=100)
    lot_a2 = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(9), Fraction("0.53"), lot_id="lA2", acquired_at_ms=101)
    plan_bc_split = price_covered_rfq_two_sided(rfq_bc, owned_inventory=[lot_a1, lot_a2, lot_b, short_ab])
    assert plan_bc_split is not None and plan_bc_split.maker_ask_price == plan_bc.maker_ask_price

    # 2) Post-Wave-1 `estimate_successor_residual_bounds` must return EMPTY on Wave 2 (`A ∧ ¬B`) once `AB` is sold!
    lot_a10 = InventoryLot(VenueKind.PMUS, "leg-A", Fraction(10), Fraction("0.55"), lot_id="lA10", acquired_at_ms=100)
    short_ab10 = InventoryLot(
        VenueKind.PMUS, "crossd-AB", Fraction(-10), Fraction("0.42"),
        is_combo=True, combo_legs=(("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY")),
        lot_id="sAB10", acquired_at_ms=200,
    )
    rfq_w2 = _mk_rfq("rfq-W2-AnB", "crossd-AnB", [("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_SELL")], qty="10")
    books = {"leg-A": _mk_book("0.54", "0.56"), "leg-B": _mk_book("0.30", "0.32")}
    emp_map = {frozenset((("leg-A", "SIDE_BUY"), ("leg-B", "SIDE_BUY"))): (0.40, 0.45)}
    succ_w2 = estimate_successor_residual_bounds(
        owned_inventory=[lot_a10, short_ab10],
        snapshot_rfqs=[rfq_w2],
        snapshot_books_by_id=books,
        empirical_combo_bounds_by_signed_legs=emp_map,
    )
    assert "rfq-W2-AnB" not in succ_w2
    # Wave 2 honors the Fréchet floor (`0.54 + 0.68 - 1 = 0.22`) when > unrecovered basis (`$0.1373`),
    # AND when Fréchet floor == 0 (`leg-B` at `0.55/0.57`), prices strictly off `$0.1373` unrecovered basis — NEVER `$0.0002`!
    plan_w2 = price_covered_rfq_two_sided(
        rfq_w2,
        owned_inventory=[lot_a10, short_ab10],
        leg_l2_books=books,
        successor_residual_bounds=succ_w2.get("rfq-W2-AnB"),
        max_standalone_drawdown_usd=5.0,
    )
    assert plan_w2 is not None and plan_w2.maker_ask_price is not None
    assert 0.22 <= plan_w2.maker_ask_price <= 0.24

    books_zero_fr = {"leg-A": _mk_book("0.54", "0.56"), "leg-B": _mk_book("0.55", "0.57")}
    succ_w2_z = estimate_successor_residual_bounds(
        owned_inventory=[lot_a10, short_ab10],
        snapshot_rfqs=[rfq_w2],
        snapshot_books_by_id=books_zero_fr,
        empirical_combo_bounds_by_signed_legs=emp_map,
    )
    assert "rfq-W2-AnB" not in succ_w2_z
    plan_w2_z = price_covered_rfq_two_sided(
        rfq_w2,
        owned_inventory=[lot_a10, short_ab10],
        leg_l2_books=books_zero_fr,
        successor_residual_bounds=succ_w2_z.get("rfq-W2-AnB"),
        max_standalone_drawdown_usd=5.0,
    )
    assert plan_w2_z is not None and plan_w2_z.maker_ask_price is not None
    assert 0.13 <= plan_w2_z.maker_ask_price <= 0.16



