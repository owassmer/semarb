"""Adversarial & Real-Tape Verification Suite for Pillar 9 (Combinatorial Dealership,
Order-Polytope Bernstein–Handelman Positivstellensatz, Online Dual Mirror Descent,
Optimal Adverse-Selection RFQ Quoting, Passive 0%-Maker Lifecycle, and Canonical
Single-Bankroll Causal Tape Replay).
"""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sqlite3

import pytest

from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth.combinatorial_dealership import (
    DealershipClaimSpec,
    DealershipParentSpec,
    OnlineDealershipDualTracker,
    compute_obligation_handelman_upper_bound,
    compute_optimal_rfq_markup_quote,
    dealership_reservation_ask,
    evaluate_parent_multiwave_state_price_demand,
    internalization_dominates_externalization,
    optimal_mirror_descent_step_size,
    order_polytope_handelman_cut_bound,
    solve_joint_dealership_packing_lp,
)
from semarb.growth.coverable_policy import (
    CalibrationKind,
    ConcreteOrderLeg,
    FundedPolicy,
    InventoryLot,
    PartialFillContingency,
    _solve_component_max_deficit,
    compute_pooled_portfolio_cover_capacity,
    price_covered_rfq_two_sided,
)
from semarb.growth.sequence_financing import EntailmentCoverGraph, EntailmentEdge
from semarb.latent.controller import (
    DecisionActionKind,
    PublicCoverDemandEvidence,
    UniversalBothSidesController,
)
from semarb.live.auth import ExecutionMode
from semarb.live.universal_executor import (
    UniversalExecutionEngine,
    run_causal_single_bankroll_replay,
)
from semarb.universe.models import (
    PMUS_EMPIRICAL_FEES,
    LiveRFQLeg,
    LiveRFQObservation,
    UniversalEvent,
    UniversalMarket,
    UniversalSnapshot,
)


def test_theorem_9_1_boolean_3cycle_packing_beats_all_singles_and_pairs() -> None:
    """Realization check of `exploit_boolean_3cycle_packing_beats_all_singles_and_pairs` &
    `dealership_joint_acquisition_packaging_strong_duality`:
    H1 = A(1-x1)x2, H2 = A(1-x2)x3, H3 = A(1-x3)x1 at r=0.30 vs parent A at c=0.70.
    Every singleton loses -0.40, every pair loses -0.10, yet packing all 3 onto 1 A locks +0.20
    with zero primal-dual gap!"""
    parent = DealershipParentSpec(
        parent_id="A",
        signed_legs=(("A", "SIDE_BUY"),),
        unit_cost=0.70,
        max_qty=10.0,
    )
    claims = [
        DealershipClaimSpec("H1", (("A", "SIDE_BUY"), ("x1", "SIDE_SELL"), ("x2", "SIDE_BUY")), price=0.30, fee=0.0, max_qty=10.0),
        DealershipClaimSpec("H2", (("A", "SIDE_BUY"), ("x2", "SIDE_SELL"), ("x3", "SIDE_BUY")), price=0.30, fee=0.0, max_qty=10.0),
        DealershipClaimSpec("H3", (("A", "SIDE_BUY"), ("x3", "SIDE_SELL"), ("x1", "SIDE_BUY")), price=0.30, fee=0.0, max_qty=10.0),
    ]

    # Every singleton & every pair must return 0.0 surplus (strictly unprofitable)
    for c in claims:
        r_single = solve_joint_dealership_packing_lp([parent], [c], bankroll_usd=100.0)
        assert r_single.primal_surplus_usd == pytest.approx(0.0, abs=1e-6)
        assert r_single.duality_gap_usd < 1e-6
    for i in range(3):
        for j in range(i + 1, 3):
            r_pair = solve_joint_dealership_packing_lp([parent], [claims[i], claims[j]], bankroll_usd=100.0)
            assert r_pair.primal_surplus_usd == pytest.approx(0.0, abs=1e-6)
            assert r_pair.duality_gap_usd < 1e-6

    # All 3 together pack onto 10 units of A -> +$2.00 (+0.20/unit) with zero duality gap!
    r_all = solve_joint_dealership_packing_lp([parent], claims, bankroll_usd=100.0)
    assert r_all.solver_exact is True
    assert r_all.duality_gap_usd < 1e-6
    assert r_all.primal_surplus_usd == pytest.approx(2.0, abs=1e-5)
    assert r_all.parent_qtys["A"] == pytest.approx(10.0, abs=1e-5)
    assert all(r_all.claim_qtys[cid] == pytest.approx(10.0, abs=1e-5) for cid in ("H1", "H2", "H3"))
    assert r_all.parent_state_price_value["A"] >= 0.70 - 1e-6

    # Multi-wave parent demand valuation returns exact 0.90 state-price value (+0.20 net over 0.70)
    mw = evaluate_parent_multiwave_state_price_demand(
        parent_literal=("A", "SIDE_BUY"),
        parent_unit_cost=0.70,
        observed_claims=claims,
    )
    assert mw.state_price_value_per_unit == pytest.approx(0.90, abs=1e-5)
    assert mw.multiwave_net_surplus_per_unit == pytest.approx(0.20, abs=1e-5)
    assert mw.packed_claim_count == 3


def test_theorem_9_1_cardinality_k2_and_penny_collateral_tax() -> None:
    """Realization check of `exploit_cardinality_k2_superadditive_packing` &
    `dealership_reservation_ask_and_penny_collateral_tax`."""
    parent = DealershipParentSpec("A", (("A", "SIDE_BUY"),), unit_cost=0.70, max_qty=20.0)
    claims = [
        DealershipClaimSpec(f"C{i}", (("A", "SIDE_BUY"), (f"x{i}", "SIDE_BUY")), price=0.50, fee=0.0, max_qty=10.0)
        for i in (1, 2, 3)
    ]
    # Without cardinality bound, x1=x2=x3=1 forces 3 A (cost 2.10 > 1.50 -> 0 surplus)
    r_unbound = solve_joint_dealership_packing_lp([parent], claims, bankroll_usd=100.0)
    assert r_unbound.primal_surplus_usd == pytest.approx(0.0, abs=1e-6)

    # Under Top-2 cardinality x1 + x2 + x3 <= 2, 20 units of A back 10 of all 3 -> +$1.00 (+0.10 per 2 A)!
    r_k2 = solve_joint_dealership_packing_lp(
        [parent],
        claims,
        bankroll_usd=100.0,
        cardinality_bounds=[(("x1", "x2", "x3"), 2.0)],
    )
    assert r_k2.duality_gap_usd < 1e-6
    assert r_k2.primal_surplus_usd == pytest.approx(1.0, abs=1e-5)
    assert r_k2.parent_qtys["A"] == pytest.approx(20.0, abs=1e-5)

    # Binding bankroll produces λ* > 0 and strictly raises reservation ask (taxing penny combos!)
    r_tight = solve_joint_dealership_packing_lp(
        [parent],
        claims,
        bankroll_usd=15.0,
        cardinality_bounds=[(("x1", "x2", "x3"), 2.0)],
    )
    assert r_tight.duality_gap_usd < 1e-6
    assert r_tight.capital_shadow_price_lambda > 0.0
    ask_zero_lam = dealership_reservation_ask(state_price_cost_s_h=0.01, capital_shadow_price_lambda=0.0, unit_fee=0.005)
    ask_pos_lam = dealership_reservation_ask(
        state_price_cost_s_h=0.01,
        capital_shadow_price_lambda=r_tight.capital_shadow_price_lambda,
        unit_fee=0.005,
    )
    assert ask_pos_lam > ask_zero_lam


def test_theorem_9_2_order_polytope_handelman_strictly_beats_mccormick_in_coverable_policy() -> None:
    """Realization check of `order_polytope_weighted_power_bound` wired straight into
    `coverable_policy._solve_component_max_deficit` & `compute_pooled_portfolio_cover_capacity`!"""
    assert order_polytope_handelman_cut_bound(1, 1) == pytest.approx(0.25, abs=1e-12)
    assert order_polytope_handelman_cut_bound(2, 1) == pytest.approx(4.0 / 27.0, abs=1e-12)
    assert order_polytope_handelman_cut_bound(3, 1) == pytest.approx(27.0 / 256.0, abs=1e-12)

    # Chain u1 <= t, u2 <= t, t <= v1: obligation u1 * u2 * (1 - v1) <= 4/27 ≈ 0.148148!
    # Old 1-pair AM-GM only gave 0.25; McCormick LP alone only gave 0.50!
    ent = [
        (("T", "SIDE_BUY"), ("U1", "SIDE_BUY")),  # U1 <= T
        (("T", "SIDE_BUY"), ("U2", "SIDE_BUY")),  # U2 <= T
        (("V1", "SIDE_BUY"), ("T", "SIDE_BUY")),  # T <= V1
    ]
    legs_2_1 = frozenset({("U1", "SIDE_BUY"), ("U2", "SIDE_BUY"), ("V1", "SIDE_SELL")})
    ub_2_1 = compute_obligation_handelman_upper_bound(legs_2_1, ent, (), ("T", "U1", "U2", "V1"))
    assert ub_2_1 == pytest.approx(4.0 / 27.0, abs=1e-9)

    # Verify `_solve_component_max_deficit` uses this exact `4/27` cut directly!
    # Parent = 1.0 of C; Obligation = 1.0 of U1*U2*(1-V1); deficit <= 4/27 -> remaining capacity >= 23/27 ≈ 0.85185!
    deficit = _solve_component_max_deficit(
        comp_vars=("T", "U1", "U2", "V1"),
        comp_parents=(),
        comp_obls=[(tuple(legs_2_1), 1.0)],
        comp_entailments=ent,
    )
    assert deficit == pytest.approx(4.0 / 27.0, abs=1e-6)

    # End-to-end through `compute_pooled_portfolio_cover_capacity`:
    # Own 1 C, open obligation 1 U1*U2*(1-V1), target C -> certified capacity = 1 - 4/27 = 23/27 > 0.75!
    eg = EntailmentCoverGraph()
    eg.add_edge(EntailmentEdge(("T", "SIDE_BUY"), ("U1", "SIDE_BUY"), licensed_by_governing_evidence=True))
    eg.add_edge(EntailmentEdge(("T", "SIDE_BUY"), ("U2", "SIDE_BUY"), licensed_by_governing_evidence=True))
    eg.add_edge(EntailmentEdge(("V1", "SIDE_BUY"), ("T", "SIDE_BUY"), licensed_by_governing_evidence=True))
    lot_c = InventoryLot(VenueKind.PMUS, "C", Fraction(1), Fraction(1, 2), lot_id="lot_c", acquired_at_ms=1)
    lot_short = InventoryLot(
        VenueKind.PMUS,
        "combo_cu1u2nv1",
        Fraction(-1),
        Fraction(1, 10),
        is_combo=True,
        combo_legs=(("C", "SIDE_BUY"), ("U1", "SIDE_BUY"), ("U2", "SIDE_BUY"), ("V1", "SIDE_SELL")),
        lot_id="lot_s",
        acquired_at_ms=2,
    )
    cap = compute_pooled_portfolio_cover_capacity(
        venue=VenueKind.PMUS,
        owned_inventory=[lot_c, lot_short],
        committed_obligations=(),
        target_combo_legs=(("C", "SIDE_BUY"),),
        entailment_graph=eg,
    )
    assert cap == pytest.approx(23.0 / 27.0, abs=1e-5)


def test_theorem_9_3_online_dual_mirror_descent_regret_bound() -> None:
    """Realization check of `online_dealership_dual_mirror_descent_regret` & `O(√T)` scaling."""
    T = 100
    eta = optimal_mirror_descent_step_size(dual_radius_r=1.0, subgrad_norm_g=2.0, horizon_t=T)
    assert eta == pytest.approx(1.0 / 20.0, abs=1e-12)

    tracker = OnlineDealershipDualTracker(target_rates={"capital": 1.0}, step_size=eta, initial_dual={"capital": 0.0})
    for t in range(T):
        # Alternating high-value and low-value adversarial stream
        r_t = 0.45 if (t % 3 == 0) else 0.10
        a_t = 0.60 if (t % 3 == 0) else 0.90
        tracker.decide_and_update(resource_consumption={"capital": a_t}, net_receipt=r_t, max_qty=1.5)

    for lam_ref in (0.0, 0.25, 0.50, 0.75):
        actual_reg, thm_bound = tracker.regret_against_reference({"capital": lam_ref})
        assert actual_reg <= thm_bound + 1e-8

    # Reusable collateral release lowers capital dual cleanly without going negative
    before = tracker.theta["capital"]
    after = tracker.record_collateral_release(50.0)
    assert 0.0 <= after <= before


def test_theorem_9_4_optimal_rfq_markup_and_internalization_threshold() -> None:
    """Realization check of `optimal_rfq_markup_inverse_hazard_global` & `internalization_vs_externalization_threshold_iff`."""
    q = compute_optimal_rfq_markup_quote(reservation_ask=0.40, hazard_rate_k=20.0, adverse_selection_zeta=0.015, arrival_scale_a=2.0)
    assert q.optimal_markup_delta == pytest.approx(0.065, abs=1e-6)
    assert q.quoted_ask == pytest.approx(0.465, abs=1e-6)
    # Verify global optimality against perturbations `delta != delta*`
    for delta_test in (0.01, 0.04, 0.064, 0.066, 0.12, 0.25):
        surplus_test = 2.0 * math.exp(-20.0 * delta_test) * (delta_test - 0.015)
        assert surplus_test <= q.expected_surplus_per_unit + 1e-9

    # Internalization vs externalization exact threshold
    win, adv = internalization_dominates_externalization(
        v_inv=0.52,
        v_ext=0.50,
        expected_rfq_surplus=0.04,
        rho_per_dollar_hour=0.005,
        wait_hours=2.0,
        immediate_bp_release=0.50,
    )
    assert win is True
    assert adv == pytest.approx(0.055, abs=1e-8)


def test_passive_maker_lifecycle_auto_cancel_cascade_and_controller_multiwave_trigger() -> None:
    """Tests canonical `RestingPassiveOrder` fill -> `InventoryLot` + PMUS shared-BP auto-cancel cascade
    + exact full-denominator conservation + Pillar 9 Trigger B multi-wave controller trigger."""
    from semarb.growth.coverable_policy import QuoteExploration

    # The multi-wave evidence raises the value of investigating this parent.
    m_a = UniversalMarket(
        venue=VenueKind.PMUS,
        market_id="pm_parent_A",
        event_id="ev_A",
        category="sports",
        title="Parent A",
        best_bid=Fraction(65, 100),
        best_ask=Fraction(68, 100),
        bid_qty=Fraction(50),
        ask_qty=Fraction(50),
        min_trade_qty=Fraction(1, 100),
        fee_schedule=PMUS_EMPIRICAL_FEES,
    )
    snap = UniversalSnapshot(
        snapshot_id="s_mw",
        captured_at_ms=10_000,
        events=(UniversalEvent(VenueKind.PMUS, "ev_A", "Event A", "sports", (m_a,)),),
    )
    ev_mw = PublicCoverDemandEvidence(
        market_id="pm_parent_A",
        vwap_combo_price=0.40,  # Strictly below 0.65 -> old single-combo Trigger B dropped this!
        observed_print_count=12,
        observed_total_qty=120.0,
        public_print_alignment_rate=0.01,
        side="SIDE_BUY",
        best_bid=Fraction(65, 100),
        best_ask=Fraction(68, 100),
        bid_qty=Fraction(50),
        ask_qty=Fraction(50),
        multiwave_state_price_value_usd=0.82,
        multiwave_packed_claim_count=3,
        multiwave_aligned_pack_count=15,
        multiwave_print_alignment_rate=0.80,
    )
    ctrl = UniversalBothSidesController()
    summary = ctrl.run_cycle(
        snap,
        free_bp_by_venue={VenueKind.PMUS: 100.0, VenueKind.KALSHI: 0.0},
        public_rfq_trade_cover_value_by_market={"pm_parent_A::SIDE_BUY": ev_mw},
    )
    passive_decs = [d for d in summary.decisions if d.decision_id == "shared_bp:pmus:pm_parent_A"]
    assert len(passive_decs) == 1
    assert passive_decs[0].funded_policy is not None
    assert passive_decs[0].action_kind is DecisionActionKind.ACQUIRE_EXTERNAL_SIGNAL
    assert passive_decs[0].diagnostics["public_proxy_margin_unit"] == pytest.approx(0.17)

    # 2) Execute TWO shared-BP resting orders ($60 on A, $60 on B) on a $100 PMUS bankroll -> BOTH rest ($0 free BP deducted)!
    #    When A fills ($60 debited -> $40 free BP left), PMUS shared-BP auto-cancel cascade MUST cancel B ($60 > $40)
    #    and preserve exact conservation `free_bp + locked_bp == 100.00`!
    probe = QuoteExploration(Fraction(60), Fraction(1))
    eng = UniversalExecutionEngine(
        execution_mode=ExecutionMode.PAPER_ONLY,
        starting_pmus_cash_usd=100.0,
        starting_kalshi_cash_usd=0.0,
        reserve_floor_fraction=Fraction(0),
        max_single_trade_fraction=Fraction(1),
        quote_exploration=probe,
    )
    for mid in ("pm_parent_A", "pm_parent_B"):
        leg = ConcreteOrderLeg(
            venue=VenueKind.PMUS,
            instrument_id=mid,
            side="buy_yes",
            quantity=Fraction(100),
            limit_price=Fraction(60, 100),
            post_only=True,
            is_combo=False,
            upfront_fee_usd=Fraction(0),
            net_fee_usd=Fraction(0),
            buying_power_usd=Fraction(60),
            min_trade_qty=Fraction(1, 100),
        )
        pol = FundedPolicy.from_scenario_payoffs(
            policy_id=f"rest_{mid}",
            strategy_family="shared_bp_orthogonal_maker",
            category="sports",
            calibration_kind=CalibrationKind.UNCALIBRATED_PRIOR,
            existing_lots=(),
            order_legs=(leg,),
            partial_fill_plan=PartialFillContingency("single_leg_atomic", 60.0, "test"),
            scenario_net_pnls_usd=(0.0, -60.0, 40.0),
            reference_law=None,
            initial_wealth_usd=100.0,
            kl_radius=0.0,
            quote_exploration=probe,
        )
        rec = eng.execute_passive_shared_bp_policy(pol, dry_run=True, now_ms=10_000)
        assert rec.accepted is True
        assert rec.buying_power_used_usd == 0.0
        assert rec.resting_order_notional_usd == pytest.approx(60.0, abs=1e-6)

    assert len(eng.resting_passive_orders) == 2
    assert eng.free_bp_by_venue[VenueKind.PMUS] == pytest.approx(100.0, abs=1e-6)
    oid_a = next(oid for oid, ro in eng.resting_passive_orders.items() if ro.instrument_id == "pm_parent_A")
    oid_b = next(oid for oid, ro in eng.resting_passive_orders.items() if ro.instrument_id == "pm_parent_B")

    lot_a, auto_canc = eng.fill_resting_passive_order(oid_a, filled_at_ms=20_000, dry_run=True)
    assert lot_a is not None
    assert lot_a.instrument_id == "pm_parent_A"
    assert lot_a.net_qty == Fraction(100)
    assert oid_b in auto_canc  # PMUS auto-cancel cascade evicted unfunded B ($60 > $40)!
    assert len(eng.resting_passive_orders) == 0
    assert eng.free_bp_by_venue[VenueKind.PMUS] == pytest.approx(40.0, abs=1e-6)
    assert eng.scoreboard.open_locked_bp_usd == pytest.approx(60.0, abs=1e-6)
    assert eng.free_bp_by_venue[VenueKind.PMUS] + eng.scoreboard.open_locked_bp_usd == pytest.approx(100.0, abs=1e-9)


def test_canonical_single_bankroll_causal_replay_synthetic_3snapshot_conservation(tmp_path: Path) -> None:
    """End-to-end adversarial test of `run_causal_single_bankroll_replay`:
    Verifies zero lookahead, strict passive cross-through fill (no fantasy fills), multi-wave
    k >= 3 clearing on real `UniversalExecutionEngine`, and exact full-denominator bankroll conservation."""
    db = tmp_path / "mini_tape.sqlite"
    conn = sqlite3.connect(str(db))
    conn.execute(
        "CREATE TABLE snapshots (snapshot_id TEXT PRIMARY KEY, captured_at_ms INTEGER, coverage_json TEXT)"
    )
    conn.execute(
        "CREATE TABLE markets (snapshot_id TEXT, venue TEXT, market_id TEXT, event_id TEXT, category TEXT, "
        "clearing_structure TEXT, bid REAL, ask REAL, bid_qty REAL, ask_qty REAL, spread REAL, close_time_ms INTEGER, is_novel INTEGER, terms_url TEXT)"
    )
    conn.execute(
        "CREATE TABLE rfq_trades (snapshot_id TEXT, trade_id TEXT, combo_symbol TEXT, price REAL, "
        "qty_decimal REAL, aggressor_side TEXT, executed_at_ms INTEGER, matched_legs_json TEXT)"
    )
    conn.execute("CREATE TABLE combo_symbols (combo_symbol TEXT PRIMARY KEY, legs_json TEXT)")

    # S0 (train, t=1000), S1 (eval start, t=2000), S2 (cross-through fill at t=3000), S3 (end, t=4000)
    for sid, ts in (("s0", 1000), ("s1", 2000), ("s2", 3000), ("s3", 4000)):
        conn.execute(
            "INSERT INTO snapshots VALUES (?, ?, ?)",
            (sid, ts, f'{{"pmus_catalog_complete": true, "capture_completed_at_ms": {ts}}}'),
        )

    # S1: A bid=0.58 ask=0.62 (Arm C rests passive 0%-maker bid at 0.58; Arms A/B take ask 0.62 + fee!)
    # S2: A drops to bid=0.55 ask=0.58 -> strictly crosses through Arm C's 0.58 bid (0% fee fill!)
    for sid, (ab, aa) in (("s0", (0.58, 0.62)), ("s1", (0.58, 0.62)), ("s2", (0.55, 0.58)), ("s3", (0.56, 0.60))):
        conn.execute(
            "INSERT INTO markets VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
            (sid, "pmus", "mkt_A", "ev_A", "sports", "standalone", ab, aa, 50.0, 50.0, aa - ab, 999999, 0, ""),
        )
        for m_other, (ob, oa) in (("mkt_B", (0.30, 0.34)), ("mkt_C", (0.45, 0.49))):
            conn.execute(
                "INSERT INTO markets VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?)",
                (sid, "pmus", m_other, f"ev_{m_other}", "sports", "standalone", ob, oa, 50.0, 50.0, oa - ob, 999999, 0, ""),
            )

    # Strictly causal train trades (t < 2000) showing complementary pair AB @ 0.42 + A(1-B)C @ 0.40 > 0.58!
    legs_1 = '[{"symbol": "mkt_A", "side": "SIDE_BUY"}, {"symbol": "mkt_B", "side": "SIDE_BUY"}]'
    legs_2 = '[{"symbol": "mkt_A", "side": "SIDE_BUY"}, {"symbol": "mkt_B", "side": "SIDE_SELL"}, {"symbol": "mkt_C", "side": "SIDE_BUY"}]'
    conn.execute("INSERT INTO rfq_trades VALUES (?,?,?,?,?,?,?,?)", ("s0", "t_tr_1", "c_AB", 0.42, 5.0, "SIDE_BUY", 1500, legs_1))
    conn.execute("INSERT INTO rfq_trades VALUES (?,?,?,?,?,?,?,?)", ("s0", "t_tr_2", "c_AnBC", 0.40, 5.0, "SIDE_BUY", 1600, legs_2))

    # Eval trades AFTER S2 (t=3100, 3200): complementary k=2 + k=3 prints that clear multi-wave asks!
    conn.execute("INSERT INTO rfq_trades VALUES (?,?,?,?,?,?,?,?)", ("s2", "t_ev_1", "c_AB", 0.44, 5.0, "SIDE_BUY", 3100, legs_1))
    conn.execute("INSERT INTO rfq_trades VALUES (?,?,?,?,?,?,?,?)", ("s2", "t_ev_2", "c_AnBC", 0.42, 5.0, "SIDE_BUY", 3200, legs_2))
    conn.commit()
    conn.close()

    rep = run_causal_single_bankroll_replay(
        db,
        starting_bankroll_usd=100.0,
        max_standalone_drawdown_usd=10.0,
        max_parents_to_target=4,
        per_parent_notional_cap_usd=10.0,
        train_snapshot_fraction=0.25,
    )
    assert rep.eval_public_buy_prints_with_signed_legs == 2
    assert rep.eval_public_buy_prints_k3_plus == 1

    for arm in rep.arms.values():
        assert arm.max_conservation_drift_usd < 1e-4
        assert arm.customer_acceptance_unobserved is True

    # Arm C (Pillar 9 passive 0%-maker) must fill on S2 cross-through with $0 acquisition fee!
    arm_c = rep.arms["pillar9_passive_maker_dealership"]
    arm_b = rep.arms["multiwave_taker"]
    assert arm_c.passive_orders_rested >= 1
    assert arm_c.passive_orders_filled == 1
    assert arm_c.acquisition_upfront_fees_usd == 0.0
    assert arm_b.acquisition_upfront_fees_usd > 0.0
    assert arm_c.clearing_prints_total >= 2
    assert arm_c.wave2_plus_fills >= 1
    assert arm_c.k3_plus_fills >= 1
    # Passive 0%-maker strictly improves full-denominator floor over upfront taker!
    assert arm_c.full_denominator_unconditional_floor_usd > arm_b.full_denominator_unconditional_floor_usd


def test_partial_lot_residual_basis_lot_split_invariance_and_zero_false_discount() -> None:
    """Adversarial invariance check of lot-split-invariant partial-lot encumbered residual basis:
    Owning `17.24 A` @ `$0.58` with `-5 AB` @ `$0.37` net vs. split `(5 A + 12.24 A)` @ `$0.58`
    with `-5 AB` @ `$0.37` must produce the EXACT same `maker_ask_price` for complementary `5 A(1-B)C`
    (~`$0.21` unrecovered basis, NOT `$0.58`!) while giving ZERO false discount on non-complementary `5 AD`!"""
    short_ab = InventoryLot(
        VenueKind.PMUS,
        "c_AB",
        Fraction(-5),
        Fraction(37, 100),
        is_combo=True,
        combo_legs=(("A", "SIDE_BUY"), ("B", "SIDE_BUY")),
        lot_id="s_ab",
        acquired_at_ms=200,
    )
    inv_merged = [
        InventoryLot(VenueKind.PMUS, "A", Fraction(1724, 100), Fraction(58, 100), lot_id="p_all", acquired_at_ms=100),
        short_ab,
    ]
    inv_split = [
        InventoryLot(VenueKind.PMUS, "A", Fraction(5), Fraction(58, 100), lot_id="p_5", acquired_at_ms=100),
        InventoryLot(VenueKind.PMUS, "A", Fraction(1224, 100), Fraction(58, 100), lot_id="p_12", acquired_at_ms=100),
        short_ab,
    ]
    rfq_comp = LiveRFQObservation(
        rfq_id="rfq_comp",
        combo_symbol="c_AnBC",
        cash_order_qty_usd=None,
        legs=(
            LiveRFQLeg("A", "SIDE_BUY", Fraction(55, 100), Fraction(58, 100), Fraction(50), Fraction(50)),
            LiveRFQLeg("B", "SIDE_SELL", Fraction(30, 100), Fraction(34, 100), Fraction(50), Fraction(50)),
            LiveRFQLeg("C", "SIDE_BUY", Fraction(45, 100), Fraction(49, 100), Fraction(50), Fraction(50)),
        ),
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=300,
        observed_at_ms=300,
        order_qty_contracts=Fraction(5),
    )
    rfq_noncomp = LiveRFQObservation(
        rfq_id="rfq_noncomp",
        combo_symbol="c_AD",
        cash_order_qty_usd=None,
        legs=(
            LiveRFQLeg("A", "SIDE_BUY", Fraction(55, 100), Fraction(58, 100), Fraction(50), Fraction(50)),
            LiveRFQLeg("D", "SIDE_BUY", Fraction(45, 100), Fraction(49, 100), Fraction(50), Fraction(50)),
        ),
        status="RFQ_STATUS_OPEN",
        tick_size=Fraction(1, 10_000),
        existing_quote_count=0,
        best_existing_quote=None,
        created_at_ms=300,
        observed_at_ms=300,
        order_qty_contracts=Fraction(5),
    )

    p_comp_merged = price_covered_rfq_two_sided(rfq_comp, owned_inventory=inv_merged, pmus_fees=PMUS_EMPIRICAL_FEES)
    p_comp_split = price_covered_rfq_two_sided(rfq_comp, owned_inventory=inv_split, pmus_fees=PMUS_EMPIRICAL_FEES)
    assert p_comp_merged.maker_ask_price is not None
    assert p_comp_split.maker_ask_price is not None
    assert p_comp_merged.maker_ask_price == pytest.approx(p_comp_split.maker_ask_price, abs=1e-6)
    # Complementary `5 A(1-B)C` rides on the `5 A(1-B)` residual slice (~0.21 unrecovered basis, well below 0.58!)
    assert p_comp_merged.maker_ask_price < 0.25

    # Non-complementary `5 AD` CANNOT ride on `-5 AB` -> must require full `0.58 + fee` basis!
    p_nc_merged = price_covered_rfq_two_sided(rfq_noncomp, owned_inventory=inv_merged, pmus_fees=PMUS_EMPIRICAL_FEES)
    p_nc_split = price_covered_rfq_two_sided(rfq_noncomp, owned_inventory=inv_split, pmus_fees=PMUS_EMPIRICAL_FEES)
    assert p_nc_merged.maker_ask_price is not None
    assert p_nc_split.maker_ask_price is not None
    assert p_nc_merged.maker_ask_price == pytest.approx(p_nc_split.maker_ask_price, abs=1e-6)
    assert p_nc_merged.maker_ask_price > 0.58
