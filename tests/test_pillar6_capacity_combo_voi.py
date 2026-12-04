"""Verification suite for Pillar 6 (`capacity_combo_voi.py`) and the `s1-lab`
Lean-aligned seam upgrades (`s1_seam.py`), cross-checked against exact rational
identities, brute-force vertex/convex oracles, and GPT-6-Pro's numerical examples.
"""

from __future__ import annotations

from fractions import Fraction
import math
import random

import numpy as np
from scipy.optimize import minimize

from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth import (
    ActionConditionalEProcess,
    ClearingEventDepthCurve,
    CollateralFillLevel,
    ComboChildSpec,
    CredalAmbiguitySpec,
    FillCoupledLevel,
    LinearLawConstraint,
    ProvenanceTag,
    S1BeliefPacket,
    SeamContract,
    WorldAtom,
    combo_completion_price_floor,
    compute_funded_bregman_regret,
    compute_funded_voi,
    evaluate_combo_partition_replication,
    evaluate_s1_packet,
    evaluate_s1_signal_voi,
    kl_divergence,
    materialize_credal_laws,
    optimize_reverse_kl_allocation,
    simulate_whole_contract_round_robin,
    solve_finite_capacity_fixed_point,
    solve_reverse_kl_robust_log_growth,
    verify_multilinear_cube_coverage,
)


# --------------------------------------------------------------------------- #
# 1. Multi-Event Finite-Capacity Originating-Event Funding (`b_e = C - r_e q_e`)
# --------------------------------------------------------------------------- #


def test_finite_capacity_100x_whole_contract_exact_1003_tranches() -> None:
    """Reproduces GPT-6-Pro's & Lean's exact `$10 -> $1,000` 20-event whole-contract construction."""
    events = [
        ClearingEventDepthCurve.constant(
            f"ev_{i}",
            depth=990,
            unit_edge=Fraction(5, 100),
            returned_collateral=Fraction(1),
        )
        for i in range(20)
    ]
    cap = solve_finite_capacity_fixed_point(Fraction(10), events)
    assert cap.total_available_profit == Fraction(990)
    assert cap.max_origin_requirement == Fraction(990)
    assert cap.full_depth_reachable is True
    assert cap.minimum_seed_capital == Fraction(0)
    assert cap.breadth_eta == Fraction(1)
    assert cap.unbounded_linear_multiplier is None
    assert abs(cap.max_reachable_cash - 1000.0) < 1e-9
    assert cap.fixed_point_residual < 1e-9

    sched = simulate_whole_contract_round_robin(Fraction(10), events)
    assert sched.all_depth_exhausted is True
    assert sched.tranche_count == 1003
    assert sched.total_units_filled == 19_800
    assert sched.ending_cash == Fraction(1000)
    assert sched.min_eligible_bp_seen >= 0
    assert sched.first_ten_deltas[:6] == (10, 11, 11, 12, 12, 13)


def test_finite_capacity_breadth_threshold_table_and_concave_tiers() -> None:
    """Verify exact `1 / (1 - η)` breadth threshold multipliers (1, 2, 10, 19 events) & concave tiers."""
    expected_mult = {
        1: Fraction(20, 19),
        2: Fraction(10, 9),
        10: Fraction(2, 1),
        19: Fraction(20, 1),
    }
    for n, mult in expected_mult.items():
        evs = [
            ClearingEventDepthCurve.constant(
                f"e{i}",
                depth=100_000,
                unit_edge=Fraction(5, 100),
                returned_collateral=Fraction(1),
            )
            for i in range(n)
        ]
        res = solve_finite_capacity_fixed_point(Fraction(10), evs)
        assert res.unbounded_linear_multiplier == mult
        assert abs(res.max_reachable_cash / 10.0 - float(mult)) < 1e-6
        assert res.fixed_point_residual < 1e-7

    # Concave multi-tier depth curve: verify fixed-point residual and seed infimum
    concave_evs = [
        ClearingEventDepthCurve("evA", Fraction(1), [(100, Fraction(8, 100)), (200, Fraction(3, 100))]),
        ClearingEventDepthCurve("evB", Fraction(1), [(150, Fraction(6, 100)), (150, Fraction(2, 100))]),
    ]
    res_c = solve_finite_capacity_fixed_point(Fraction(20), concave_evs)
    assert res_c.fixed_point_residual < 1e-8
    assert res_c.total_available_profit == Fraction(26)  # 8 + 6 + 9 + 3 = 26
    assert res_c.max_origin_requirement == Fraction(300)
    assert res_c.minimum_seed_capital == Fraction(274)
    assert res_c.full_depth_reachable is False


# --------------------------------------------------------------------------- #
# 2. Native Combo Replication & Multilinear Fractional-Cube Coverage
# --------------------------------------------------------------------------- #


def test_multilinear_cube_coverage_exact_and_randomized_fractional_oracle() -> None:
    """Check `AB + A(1-B)` covered, `AB + AC` caught, and randomized fractional cube oracle."""
    # Disjoint partition: AB and A(1-B) covered by Q = 1
    cov_ok = verify_multilinear_cube_coverage(
        num_vars=2,
        parent_qty=1,
        children=[
            ComboChildSpec("AB", {0: True}, 1),
            ComboChildSpec("A_notB", {0: False}, 1),
        ],
    )
    assert cov_ok.covered_on_entire_cube is True
    assert cov_ok.max_vertex_liability == Fraction(1)
    assert cov_ok.shortfall == Fraction(0)

    # Overlapping AB + AC fails Q = 1 at B = C = 1
    cov_bad = verify_multilinear_cube_coverage(
        num_vars=2,
        parent_qty=1,
        children=[
            ComboChildSpec("AB", {0: True}, 1),
            ComboChildSpec("AC", {1: True}, 1),
        ],
    )
    assert cov_bad.covered_on_entire_cube is False
    assert cov_bad.max_vertex_liability == Fraction(2)
    assert cov_bad.worst_vertex == (True, True)
    assert cov_bad.shortfall == Fraction(1)

    # Randomized fractional cube stress test: no fractional point in [0, 1]^4 can exceed vertex max!
    rng = random.Random(42)
    children = [
        ComboChildSpec("c0", {0: True, 1: False}, Fraction(3, 10)),
        ComboChildSpec("c1", {1: True, 2: True}, Fraction(4, 10)),
        ComboChildSpec("c2", {0: True, 3: False}, Fraction(5, 10)),
        ComboChildSpec("c3", {2: False, 3: True}, Fraction(6, 10)),
        ComboChildSpec("c4", {0: False, 2: True}, Fraction(2, 10)),
    ]
    res = verify_multilinear_cube_coverage(4, Fraction(1), children)
    for _ in range(300):
        B = [Fraction(rng.randint(0, 100), 100) for _ in range(4)]
        liab = sum((ch.quantity * ch.eval_fractional(B) for ch in children), Fraction(0))
        assert liab <= res.max_vertex_liability


def test_combo_partition_replication_pmus_published_fees_and_floor() -> None:
    """Reproduces GPT-6-Pro's PMUS published-fee example (1,000 parent @ 0.54, children @ 0.31 & 0.29)."""
    rep = evaluate_combo_partition_replication(
        parent_qty=1000,
        parent_ask=Fraction(54, 100),
        child_bids=(Fraction(31, 100), Fraction(29, 100)),
        parent_fee_coeff=Fraction(695, 10_000),
        combo_maker_fee_coeff=Fraction(3, 100),
    )
    assert rep.k_identity_residual == Fraction(0)
    assert abs(float(rep.parent_fee) - 17.2638) < 1e-4
    assert abs(float(rep.child_fees[0]) - 6.417) < 1e-4
    assert abs(float(rep.child_fees[1]) - 6.177) < 1e-4
    assert abs(float(rep.fully_collateralized_bp_required) - 1969.8578) < 1e-3
    assert rep.fixed_settlement_payout == Fraction(2000)
    assert abs(float(rep.guaranteed_terminal_profit) - 30.1422) < 1e-3
    # Intermediate guaranteed P&L after only the first child sale is strictly negative (~ -$253.68)!
    assert abs(float(rep.intermediate_guaranteed_pnl_after_each_child[0]) - (-253.6808)) < 1e-3

    # Deterministic completion-price floor recovers exact target profit
    rem_cost = rep.parent_cost_ex_fee + rep.parent_fee + rep.child_fees[0] - Fraction(1000) * Fraction(31, 100)
    p0 = combo_completion_price_floor(
        remaining_cost_basis=rem_cost,
        target_profit=rep.guaranteed_terminal_profit,
        qty=1000,
        combo_maker_fee_coeff=Fraction(3, 100),
    )
    assert abs(p0 - 0.29) < 1e-9


# --------------------------------------------------------------------------- #
# 3. Exact Reverse-KL Robust Expected Log-Growth (`L_ε`) & Action-Conditional E-Process
# --------------------------------------------------------------------------- #


def test_reverse_kl_robust_log_growth_exact_and_sizing_turnaround() -> None:
    """Reproduces GPT-6-Pro's `X = (1.02, 0.10)`, `ε = 0.01`:
    - Unobserved loss receives boundary mass `1 - exp(-0.01) ≈ 0.0099502`,
    - Full size has positive arithmetic mean `1.01085` yet negative log growth `-0.003306`,
    - Optimal fractional sizing `f* ≈ 0.60255` achieves `L_ε ≈ +0.004083` with zero duality gap!
    """
    r_full = solve_reverse_kl_robust_log_growth([1.0, 0.0], [1.02, 0.10], kl_radius=0.01)
    assert r_full.duality_gap < 1e-12
    assert abs(r_full.worst_case_law[0] - math.exp(-0.01)) < 1e-10
    assert abs(r_full.unobserved_boundary_mass - (1.0 - math.exp(-0.01))) < 1e-10
    assert abs(r_full.kl_divergence_at_worst_case - 0.01) < 1e-10
    assert abs(r_full.robust_expected_log_growth - (-0.003306027)) < 1e-6

    sizing = optimize_reverse_kl_allocation([1.0, 0.0], [0.02, -0.90], kl_radius=0.01)
    assert sizing.full_size_arithmetic_mean_worst_case > 1.01
    assert sizing.full_size_robust_log_growth < -0.003
    assert abs(sizing.optimal_fraction - 0.60255) < 1e-4
    assert abs(sizing.optimal_robust_log_growth - 0.004083) < 1e-5
    assert sizing.duality_gap < 1e-12

    # Cross-check interior optimum against direct SLSQP constrained minimization over Δ(S)
    p_hat = [0.5, 0.3, 0.2]
    X_vec = [1.4, 1.05, 0.65]
    eps = 0.04
    r_int = solve_reverse_kl_robust_log_growth(p_hat, X_vec, kl_radius=eps)
    assert r_int.duality_gap < 1e-10
    assert abs(r_int.kl_divergence_at_worst_case - eps) < 1e-8
    ell = np.log(X_vec)
    slsqp = minimize(
        lambda p: float(np.dot(p, ell)),
        x0=np.array(p_hat),
        bounds=[(1e-9, 1.0)] * 3,
        constraints=[
            {"type": "eq", "fun": lambda p: float(np.sum(p) - 1.0)},
            {"type": "ineq", "fun": lambda p: eps - kl_divergence(p_hat, p.tolist())},
        ],
        method="SLSQP",
        options={"ftol": 1e-14},
    )
    assert slsqp.success
    assert abs(r_int.robust_expected_log_growth - float(slsqp.fun)) < 1e-6


def test_action_conditional_eprocess_rejects_wrong_model_and_never_extrapolates_untried() -> None:
    """Action-conditional e-process rejects misspecified model on tried action `quote_tight`
    while refusing to gather fake evidence on untried action `quote_wide`."""
    ep = ActionConditionalEProcess(
        num_outcomes=2,
        candidate_models={
            "true_model": {"quote_tight": [0.8, 0.2], "quote_wide": [0.5, 0.5]},
            "wrong_on_tight": {"quote_tight": [0.2, 0.8], "quote_wide": [0.5, 0.5]},
            "differs_only_on_wide": {"quote_tight": [0.8, 0.2], "quote_wide": [0.05, 0.95]},
        },
        alpha=0.05,
    )
    # Feed 40 outcomes strictly on `quote_tight` (32 favorable, 8 adverse)
    for i in range(40):
        ep.observe("quote_tight", 0 if i % 5 != 0 else 1)

    surv = set(ep.surviving_models())
    assert "true_model" in surv
    assert "wrong_on_tight" not in surv
    # Untried action `quote_wide` has ZERO observations, so `differs_only_on_wide` MUST survive!
    assert ep.action_sample_count("quote_wide") == 0
    assert "differs_only_on_wide" in surv


# --------------------------------------------------------------------------- #
# 4. Exact Funded Value of Information (`VoI_C`) & `s1-lab` Seam Alignment
# --------------------------------------------------------------------------- #


def test_funded_bregman_regret_and_voi_bounds_and_zero_voi_invariance() -> None:
    """Certifies `E_q[X_p / X_q] <= 1`, `0 <= D_Γ(p, q) <= D_KL(p || q)`,
    `0 <= VoI_C(Z) <= I(S; Z)`, and `VoI_C(Z) == 0` when signal cannot change optimal trade."""
    # Single binary contract quoted at ask 0.50, bid 0.48
    levels = [
        CollateralFillLevel(
            level=FillCoupledLevel(
                level_id="buy_yes",
                phi=(Fraction(1), Fraction(1)),
                depth=Fraction(500),
                sign=Fraction(1),
                price=Fraction(50, 100),
                payoff=(Fraction(0), Fraction(1)),
            ),
            lockup=(Fraction(50, 100),),
        ),
        CollateralFillLevel(
            level=FillCoupledLevel(
                level_id="sell_yes",
                phi=(Fraction(1), Fraction(1)),
                depth=Fraction(500),
                sign=Fraction(-1),
                price=Fraction(48, 100),
                payoff=(Fraction(0), Fraction(1)),
            ),
            lockup=(Fraction(52, 100),),
        ),
    ]
    breg = compute_funded_bregman_regret(
        true_law=[0.25, 0.75],
        forecast_law=[0.50, 0.50],
        levels=levels,
        budgets=[Fraction(100)],
        initial_wealth=Fraction(100),
    )
    assert breg.duality_gap_true < 1e-6
    assert breg.duality_gap_forecast < 1e-6
    assert breg.numeraire_expectation_under_q <= 1.0 + 1e-6
    assert 0.0 < breg.bregman_regret <= breg.kl_p_q + 1e-8

    # Informative signal moving belief from [0.5, 0.5] to [0.2, 0.8] vs [0.8, 0.2] -> VoI > 0 & <= MI
    voi_pos = compute_funded_voi(
        joint_state_signal=[[0.10, 0.40], [0.40, 0.10]],
        levels=levels,
        budgets=[Fraction(100)],
        initial_wealth=Fraction(100),
    )
    assert voi_pos.decision_changes_under_signal is True
    assert 0.0 < voi_pos.funded_voi <= voi_pos.mutual_information + 1e-8

    # Signal that moves probability strictly INSIDE the bid-ask no-trade wedge [0.48, 0.50]:
    # Posteriors [0.515, 0.485] and [0.505, 0.495] both leave X* = 1 (zero trade) optimal -> VoI == 0 despite MI > 0!
    voi_zero = compute_funded_voi(
        joint_state_signal=[[0.2575, 0.2525], [0.2425, 0.2475]],
        levels=levels,
        budgets=[Fraction(100)],
        initial_wealth=Fraction(100),
    )
    assert voi_zero.mutual_information > 0.0
    assert voi_zero.funded_voi < 1e-9
    assert voi_zero.decision_changes_under_signal is False


def test_s1_seam_provenance_price_laws_polytope_and_signal_voi() -> None:
    """Verifies `s1-lab` Lean-aligned seam features: 3-axis ATMS `ProvenanceTag`,
    `LinearLawConstraint` (`priceLaws`), fractional graded payoffs, and `evaluate_s1_signal_voi`."""
    tag1 = ProvenanceTag(obs_deps=frozenset({"obs_a"}), rule_deps=frozenset({"rule_1"}), hyp_deps=frozenset())
    tag2 = ProvenanceTag(obs_deps=frozenset({"obs_a"}), rule_deps=frozenset({"rule_1"}), hyp_deps=frozenset())
    tag3 = ProvenanceTag(obs_deps=frozenset({"obs_a"}), rule_deps=frozenset({"rule_2"}), hyp_deps=frozenset())
    assert tag1.matches_for_cache_reuse(tag2) is True
    assert tag1.matches_for_cache_reuse(tag3) is False

    # Graded 3-world payoff (0, 1/2 void, 1) honoring `pricingDistinguishesSameTag` + `priceLaws` polytope!
    pkt = S1BeliefPacket(
        packet_id="s1_polytope_graded",
        worlds=(WorldAtom("no"), WorldAtom("void_half"), WorldAtom("yes")),
        contracts=(
            SeamContract(
                contract_id="PMUS-GRADED",
                venue=VenueKind.PMUS,
                payoff_by_world=(Fraction(0), Fraction(1, 2), Fraction(1)),
                payoff_hi_by_world=(Fraction(0), Fraction(1, 2), Fraction(1)),
            ),
        ),
        p_s1=(0.3, 0.2, 0.5),
        ambiguity=CredalAmbiguitySpec(
            linear_constraints=(
                # 0.55 <= E_q[payoff] <= 0.70 expressed as two half-spaces
                LinearLawConstraint(row=(0.0, 0.5, 1.0), rhs=0.70, label="upper_band"),
                LinearLawConstraint(row=(0.0, -0.5, -1.0), rhs=-0.55, label="lower_band"),
            ),
            is_non_convex_family=False,
        ),
        provenance_tag=tag1,
    )
    laws = materialize_credal_laws(pkt)
    assert len(laws) >= 2
    ev = evaluate_s1_packet(
        pkt,
        books_by_contract={"PMUS-GRADED": OrderBookLadder(asks=(PriceLevel(Fraction("0.50"), Fraction(20)),), bids=(PriceLevel(Fraction("0.48"), Fraction(20)),))},
        venue_budgets={VenueKind.PMUS: Fraction(100)},
        initial_wealth=Fraction(100),
    )
    # Since ask 0.50 < lower priceLaws bound 0.55, buying YES is strictly profitable across entire polytope!
    assert ev.unified_linear_result.primal_value > 0.0
    assert ev.unified_linear_result.duality_gap < 1e-7
    assert ev.robust_log_growth_result.duality_gap < 1e-5

    # Signal VoI directly through the seam
    voi = evaluate_s1_signal_voi(
        pkt,
        joint_state_signal=[[0.25, 0.05], [0.10, 0.10], [0.15, 0.35]],
        books_by_contract={"PMUS-GRADED": OrderBookLadder(asks=(PriceLevel(Fraction("0.50"), Fraction(20)),), bids=(PriceLevel(Fraction("0.48"), Fraction(20)),))},
        venue_budgets={VenueKind.PMUS: Fraction(100)},
        initial_wealth=Fraction(100),
    )
    assert 0.0 <= voi.funded_voi <= voi.mutual_information + 1e-8


def test_s1_seam_empty_bid_11way_mutually_exclusive_emits_zero_fake_ev() -> None:
    """Regression caught on live PMUS `ufc-lightw-2026-12-31-champ`:
    11 mutually exclusive legs where leg 0 is 0.98/0.99 and legs 1..10 have empty bids
    and 0.01-0.02 asks (`sum_bids = 0.98 <= 1 <= 1.10 = sum_asks`) MUST certify 0.0 EV!"""
    from semarb.growth import build_mutually_exclusive_packet

    cids = [f"ufc_{i}" for i in range(11)]
    books: dict[str, OrderBookLadder] = {
        "ufc_0": OrderBookLadder(
            asks=(PriceLevel(Fraction("0.99"), Fraction(1000)),),
            bids=(PriceLevel(Fraction("0.98"), Fraction(1000)),),
        )
    }
    mids = [Fraction("0.985")]
    for i in range(1, 11):
        ask_p = Fraction("0.02") if i == 1 else Fraction("0.01")
        books[f"ufc_{i}"] = OrderBookLadder(
            asks=(PriceLevel(ask_p, Fraction(1000)),),
            bids=(),
        )
        mids.append(ask_p)

    pkt = build_mutually_exclusive_packet(
        packet_id="ufc_11way_regression",
        venue=VenueKind.PMUS,
        contract_ids=cids,
        market_mids=mids,
        books_by_contract=books,
        exhaustive=False,
        kl_radius=0.01,
    )
    ev = evaluate_s1_packet(
        pkt,
        books_by_contract=books,
        venue_budgets={VenueKind.PMUS: Fraction(135)},
        initial_wealth=Fraction(135),
        max_levels_per_side=1,
    )
    assert ev.unified_linear_result.primal_value <= 1e-9
    assert ev.unified_linear_result.duality_gap < 1e-8
    assert ev.robust_log_growth_result.primal_log_growth <= 1e-9
    assert ev.robust_log_growth_result.duality_gap < 1e-8

