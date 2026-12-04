"""Lean-to-Python Property & Oracle Verification Suite for SemArb Pillars 2, 3, 4, and 5
plus Root-Cause Audit Regressions (Zero-Proxy Checkably Faithful Realization).

Every test below directly checks an exact Lean 4 theorem, counterexample, or strong-duality
certificate from:
  - ``lean/SemArb/AsynchronousExecution.lean`` (Pillar 2)
  - ``lean/SemArb/CollateralNetwork.lean`` (Pillar 3 & Unified Pillar 2+3)
  - ``lean/SemArb/FundedGrowth.lean`` (Pillar 4)
  - ``lean/SemArb/EndogenousGrowth.lean`` (Pillar 5)
"""

from __future__ import annotations

from fractions import Fraction
import itertools
import math
import random

import pytest

from semarb.compiler.live_bridge import (
    CellStatus,
    JointCellSpec,
    compile_joint_cell_market,
    compute_twap_flip_bounds,
    evaluate_joint_cell_voi_bracket,
)
from semarb.core.clash_duality import OrderBookLadder, PriceLevel
from semarb.dynamic.dated_filtration import VenueKind
from semarb.growth import (
    AnytimeFillTiltLearner,
    CanonicalTreasuryLedger,
    CollateralFillLevel,
    CommonShock,
    FillCoupledLevel,
    FillInterval,
    FiltrationNode,
    FragilityLeg,
    OpportunityRate,
    PendingOrder,
    SemiMarkovFundingModel,
    UniversalModelMixture,
    adaptive_recourse_value,
    breadth_multiplier,
    causal_martingale_fill_covariance,
    continuous_partial_fill_corner_min,
    davis_norman_transfer_wedge,
    directional_ladder_margin,
    early_unwind_compression_worthwhile,
    effective_orthogonal_opportunities,
    evaluate_simultaneous_sweep_offset_maker,
    exact_proper_subset_min,
    fill_tilted_covariance_decomposition,
    is_nonneg_supermartingale,
    is_orthogonal_to_shocks,
    joint_mark_to_settlement_pnl,
    joint_worst_case_pnl,
    kl_divergence,
    marshall_olkin_renewal_rate,
    mutually_exclusive_margin,
    physical_vs_synthetic_bridge_decision,
    plan_tranche_chunked_recycling,
    portfolio_margin,
    renewal_growth_rate,
    safe_to_unwind_long,
    seq_expected_unwind_cost,
    solve_dinkelbach_optimal_quote_set,
    solve_robust_log_growth_dual,
    solve_semi_markov_log_growth,
    solve_sequence_form_robust_policy,
    solve_unified_nonatomic_collateral_lp,
    sort_by_fragility_index,
    stopped_expectation,
    time_expanded_shadow_decomposition,
    ville_hit_probability,
    zero_edge_hitting_prob_ceiling,
)
from semarb.live.execution_state import (
    UncertainOrderExposure,
    compute_dual_outcome_risk,
    parse_exchange_order_state,
)


# --------------------------------------------------------------------------- #
# Part 0: Root-Cause Codex Audit Regressions (All 5 Code Bugs Eliminated!)
# --------------------------------------------------------------------------- #


def test_audit_regressions_joint_risk_7leg_partial_signal_venue_undetermined_and_twap() -> None:
    # 1. Exact joint cash+inventory loss: +10 YES @ 0.50 + pending buy 10 @ 0.99 -> EXACT -$14.90 (NOT $10.00!)
    rep_unk = parse_exchange_order_state(VenueKind.PMUS, {"id": "O99"}, Fraction(10))
    env = compute_dual_outcome_risk(
        instrument_id="mkt-1",
        confirmed_net_qty=Fraction(10),
        pending_orders=[UncertainOrderExposure(VenueKind.PMUS, "mkt-1", "buy_yes", Fraction(99, 100), rep_unk)],
        yes_mark_price=Fraction(1, 2),
    )
    assert env.worst_case_max_loss_usd == Fraction(149, 10)  # Exactly $14.90!

    # 2. 7-way mutually exclusive exhaustive partition at 10c each: exact complete arb +30c,
    #    exact partial-fill loss across ALL 2^7 - 2 subsets = 60c (ZERO `n > 6` cutoff!).
    cids = tuple(f"out_{i}" for i in range(7))
    cells = {}
    for tup in itertools.product(("T", "F"), repeat=7):
        lbl = "".join(tup)
        cells[lbl] = CellStatus.FEASIBLE if tup.count("T") == 1 else CellStatus.IMPOSSIBLE
    spec7 = JointCellSpec.from_cell_statuses(
        pair_id="7way-partition",
        contract_ids=cids,
        venues=(VenueKind.PMUS,) * 7,
        cell_statuses=cells,
    )
    books7 = [
        OrderBookLadder(
            asks=(PriceLevel(Fraction(1, 10), Fraction(1)),),
            bids=(PriceLevel(Fraction(8, 100), Fraction(1)),),
        )
        for _ in range(7)
    ]
    _, rep7 = compile_joint_cell_market(spec7, books7, evaluate_partial_fills=True)
    assert rep7.complete_net_arb_usd == Fraction(3, 10)
    assert rep7.max_partial_fill_loss_usd == Fraction(6, 10)  # Exactly $0.60!
    assert len(rep7.partial_fill_contingencies) == 1
    assert len(rep7.partial_fill_contingencies[0].filled_contract_ids) == 6

    # 3. `PM_INTL_SIGNAL` is strictly non-executable (`executable_subset_monotone`): ZERO certified arb!
    sig_spec = JointCellSpec.from_cell_statuses(
        pair_id="sig-guard",
        contract_ids=("k1", "pm_intl_1"),
        venues=(VenueKind.KALSHI, VenueKind.PM_INTL_SIGNAL),
        cell_statuses={"TT": "feasible", "TF": "impossible", "FT": "impossible", "FF": "feasible"},
    )
    bk_low = OrderBookLadder(asks=(PriceLevel(Fraction(42, 100), Fraction(10)),), bids=(PriceLevel(Fraction(40, 100), Fraction(10)),))
    bk_high = OrderBookLadder(asks=(PriceLevel(Fraction(58, 100), Fraction(10)),), bids=(PriceLevel(Fraction(56, 100), Fraction(10)),))
    _, rep_sig = compile_joint_cell_market(sig_spec, [bk_low, bk_high])
    assert rep_sig.has_certified_arb is False
    assert rep_sig.complete_net_arb_usd == Fraction(0)

    # 4. `"undetermined"` accepted cleanly without crashing + witnessed FEASIBLE cells cannot be discarded!
    und_spec = JointCellSpec.from_cell_statuses(
        pair_id="audit-undetermined",
        contract_ids=("a", "b"),
        venues=(VenueKind.KALSHI, VenueKind.PMUS),
        cell_statuses={"TT": "feasible", "TF": "undetermined", "FT": "impossible", "FF": "feasible"},
        reasons={"TF": "Governing text leaves deadline interaction open."},
    )
    assert und_spec.undetermined_cells == ("TF",)
    assert und_spec.open_cells == ("TF",)
    assert und_spec.established_relation is None

    boj_full = JointCellSpec.from_cell_statuses(
        pair_id="boj-audited",
        contract_ids=("a", "b"),
        venues=(VenueKind.KALSHI, VenueKind.PMUS),
        cell_statuses={"TT": "feasible", "TF": "feasible", "FT": "impossible", "FF": "feasible"},
    )
    with pytest.raises(ValueError, match="already-witnessed FEASIBLE"):
        evaluate_joint_cell_voi_bracket(boj_full, [bk_high, bk_low], optimistic_cells=("TT", "FF"))

    # 5. Missing TWAP sample with NO supplied bounds MUST NOT fabricate +/-0.5% to return deterministic YES!
    obs_59 = {i: Fraction(100) for i in range(59)}
    cert_twap = compute_twap_flip_bounds(
        strike=Fraction(9999, 100),
        live_spot=Fraction(100),
        observed_by_sec=obs_59,
        elapsed_samples=60,
        total_samples=60,
    )
    assert cert_twap.missing_samples == 1
    assert cert_twap.missing_bounds_supplied is False
    assert cert_twap.deterministic_outcome is None
    assert cert_twap.is_missing_band_ambiguous is True
    assert cert_twap.breakeven_missing_avg == Fraction(994, 10)  # 60*99.99 - 5900 = 99.40!


# --------------------------------------------------------------------------- #
# Part 1: Pillar 2 Realization (AsynchronousExecution.lean)
# --------------------------------------------------------------------------- #


def test_pillar2_joint_risk_refinement_and_exact_partial_fill_oracles() -> None:
    # Galois refinement monotonicity (`execution_refinement_monotone`)
    outer = PendingOrder(0, 1, Fraction(99, 100), FillInterval(0, 10))
    inner = PendingOrder(0, 1, Fraction(99, 100), FillInterval(0, 4))
    assert inner.fills.refines(outer.fills)
    r_outer = joint_worst_case_pnl((10,), (Fraction(1, 2),), (0,), (outer,))
    r_inner = joint_worst_case_pnl((10,), (Fraction(1, 2),), (0,), (inner,))
    assert r_outer.worst_pnl == Fraction(-149, 10)
    assert r_outer.worst_pnl <= r_inner.worst_pnl
    # Attaining fill achieves exact minimum over random feasible fills
    for f in (0, 3, 7, 10):
        assert r_outer.worst_pnl <= joint_mark_to_settlement_pnl((10,), (Fraction(1, 2),), (0,), (outer,), (f,))
    assert safe_to_unwind_long(4, 8) == Fraction(4)
    assert safe_to_unwind_long(0, 10) == Fraction(0)

    # Randomized brute-force oracle for `exact_proper_subset_min` across ALL 2^n - 2 proper subsets!
    rng = random.Random(2026)
    for n in range(2, 10):
        for _ in range(15):
            r = [Fraction(rng.randint(-50, 50), 10) for _ in range(n)]
            res = exact_proper_subset_min(r)
            assert 0 < len(res.attaining_indices) < n
            assert sum((r[i] for i in res.attaining_indices), Fraction(0)) == res.min_net_pnl
            brute = min(
                sum((r[i] for i in sub), Fraction(0))
                for k in range(1, n)
                for sub in itertools.combinations(range(n), k)
            )
            assert res.min_net_pnl == brute

    # Continuous corner theorem (`continuous_partial_fill_min_at_corners`)
    min_c, corner = continuous_partial_fill_corner_min([1, 0, 1], [Fraction(4, 10), Fraction(6, 10), Fraction(12, 10)])
    assert min_c == Fraction(-8, 10)
    assert corner == (0, 1, 1)


def test_pillar2_fragility_global_perm_optimality_recourse_and_nonatomic_ftap() -> None:
    # Global n!-permutation optimality oracle (`seqExpectedUnwindCost_global_perm_optimal`)
    rng = random.Random(42)
    for n in range(2, 7):
        legs = [
            FragilityLeg(
                f"leg_{i}",
                Fraction(rng.randint(1, 10), 10),
                Fraction(rng.randint(1, 25), 10),
            )
            for i in range(n)
        ]
        # Force one certain leg (p = 1, u > 0) to verify certain-leg-strictly-last!
        legs[0] = FragilityLeg("certain_leg", Fraction(1), Fraction(5))
        opt = sort_by_fragility_index(legs)
        opt_cost = seq_expected_unwind_cost(opt)
        for perm in itertools.permutations(legs):
            assert opt_cost <= seq_expected_unwind_cost(perm)
        assert opt[-1].fill_prob == Fraction(1)

    # Adaptive recourse free spread call option (`adaptive_recourse_option_identity`)
    rec = adaptive_recourse_value(Fraction(45, 100), Fraction(40, 100), Fraction(50, 100))
    assert rec.optimal_pnl == rec.hold_exit_pnl + rec.spread_call_option_value
    assert rec.spread_call_option_value == Fraction(10, 100)
    assert rec.choose_complete is True

    # Non-Atomic Fill-Coupled FTAP Counterexamples (`counterexample_adverse_selection_kills_static_arb`
    # and `exploit_favorable_fill_tilt_creates_arb_without_static_arb`)
    P_half = (Fraction(1, 2), Fraction(1, 2))
    Y_bin = (Fraction(0), Fraction(1))  # s=0 -> Y=0, s=1 -> Y=1

    # Toxic adverse selection destroys 14c static cross-venue arb!
    askA = FillCoupledLevel("askA", phi=(1, 0), depth=1, sign=1, price=Fraction(42, 100), payoff=Y_bin)
    bidB = FillCoupledLevel("bidB", phi=(0, 1), depth=1, sign=-1, price=Fraction(56, 100), payoff=Y_bin)
    decA = fill_tilted_covariance_decomposition(P_half, askA)
    decB = fill_tilted_covariance_decomposition(P_half, bidB)
    assert decA.expected_unit_profit == Fraction(-21, 100)
    assert decB.expected_unit_profit == Fraction(-22, 100)
    res_toxic = solve_unified_nonatomic_collateral_lp(
        [CollateralFillLevel(askA, ()), CollateralFillLevel(bidB, ())],
        laws=[P_half],
        budgets=(),
    )
    assert res_toxic.primal_value == pytest.approx(0.0, abs=1e-12)
    assert res_toxic.duality_gap < 1e-10

    # Favorable fill-tilt creates +14c profit despite -2c static edge!
    ask_ft = FillCoupledLevel(
        "askFT",
        phi=(Fraction(2, 10), Fraction(8, 10)),
        depth=1,
        sign=1,
        price=Fraction(52, 100),
        payoff=Y_bin,
    )
    dec_ft = fill_tilted_covariance_decomposition(P_half, ask_ft)
    assert dec_ft.static_edge_component < 0
    assert dec_ft.fill_tilted_fair_value == Fraction(8, 10)
    assert dec_ft.expected_unit_profit == Fraction(14, 100)
    res_ft = solve_unified_nonatomic_collateral_lp(
        [CollateralFillLevel(ask_ft, ())],
        laws=[P_half],
        budgets=(),
    )
    assert res_ft.primal_value == pytest.approx(0.14, abs=1e-12)
    assert res_ft.duality_gap < 1e-10


# --------------------------------------------------------------------------- #
# Part 2: Pillar 3 Realization (CollateralNetwork.lean)
# --------------------------------------------------------------------------- #


def test_pillar3_unified_strong_duality_teleportation_compression_and_treasury() -> None:
    # Unified Pillar 2+3 Strong Minimax Duality with composite credal laws AND signed collateral release!
    Y = (Fraction(0), Fraction(1))
    lv_open = CollateralFillLevel(
        FillCoupledLevel("arb_open", phi=(1, 1), depth=10, sign=1, price=Fraction(40, 100), payoff=(1, 1)),
        lockup=(Fraction(4), Fraction(0)),  # Locks $4 on scarce venue K
    )
    lv_swap = CollateralFillLevel(
        FillCoupledLevel("inv_release", phi=(1, 1), depth=1, sign=1, price=Fraction(52, 100), payoff=(Fraction(50, 100), Fraction(50, 100))),
        lockup=(Fraction(-4), Fraction(4)),  # Releases $4 on scarce K, locks $4 on abundant P at -$0.02 static cost!
    )
    res = solve_unified_nonatomic_collateral_lp(
        [lv_open, lv_swap],
        laws=[(Fraction(4, 10), Fraction(6, 10)), (Fraction(6, 10), Fraction(4, 10))],
        budgets=(Fraction(0), Fraction(10)),  # K starts at $0! Only swapping unlocks the $6 arb!
    )
    assert res.duality_gap < 1e-9
    # Releasing $4 on K at -$0.02 enables $6.00 arb -> net +$5.98!
    assert res.primal_value == pytest.approx(5.98, abs=1e-8)
    assert res.dual_value == pytest.approx(5.98, abs=1e-8)
    assert res.submissions[0] == pytest.approx(1.0, abs=1e-6)
    assert res.submissions[1] == pytest.approx(1.0, abs=1e-6)

    # Exploit 3.2b: Negative static spread (-1c) yields +$0.004 positive shadow value!
    split = time_expanded_shadow_decomposition(
        p_win_k=Fraction(85, 100),
        c_k=Fraction(78, 100),
        c_p=Fraction(23, 100),
        lam_k0=Fraction(20, 100),
        lam_kt=Fraction(20, 100),
        lam_p0=Fraction(0),
        lam_pt=Fraction(0),
    )
    assert split.static_spread == Fraction(-1, 100)
    assert split.total_shadow_value == Fraction(4, 1000)

    # Early-unwind compression law & bridge dominance
    ok_unwind, haircut, thresh = early_unwind_compression_worthwhile(Fraction(95, 100), Fraction(20, 100), Fraction(0))
    assert ok_unwind is True and haircut == Fraction(5, 100) and thresh == Fraction(1, 6)

    br = physical_vs_synthetic_bridge_decision(
        pi_src=Fraction(1), pi_dst_now=Fraction(12, 10), pi_dst_lat=Fraction(11, 10),
        amount=Fraction(100), prop_fee=Fraction(1, 100), fixed_fee=Fraction(2),
        synthetic_spread_cost=Fraction(3, 100),
    )
    assert br.physical_profitable is True
    assert br.synthetic_dominates_physical is True

    # Canonical 4-account treasury conservation, idempotency, and Martingale-drain impossibility!
    led = CanonicalTreasuryLedger(
        cash={"kalshi": Fraction(40), "pmus": Fraction(150)},
        equity_floor=Fraction(180),
    )
    # Simulate -$25 Kalshi loss + +$25 unrelated PMUS credit (matched migration = 0!)
    led.cash["kalshi"] -= Fraction(25)
    led.cash["pmus"] += Fraction(25)
    with pytest.raises(ValueError, match="provenance guard"):
        led.initiate_transfer("k-martingale", "pmus", "kalshi", Fraction(25), Fraction(0))

    # Credit $20 matched migration from settled bundle -> initiate, retry (idempotent!), settle!
    led.credit_matched_migration("pmus", "kalshi", Fraction(20))
    eq0 = led.total_credal_equity()
    assert led.initiate_transfer("k-real-1", "pmus", "kalshi", Fraction(20), Fraction(1)) is True
    assert led.cash["kalshi"] == Fraction(15)  # Destination cash UNCHANGED on initiate!
    assert led.total_credal_equity() == eq0 - Fraction(1)
    assert led.initiate_transfer("k-real-1", "pmus", "kalshi", Fraction(20), Fraction(1)) is False  # Idempotent!
    assert led.settle_transfer("k-real-1") is True
    assert led.cash["kalshi"] == Fraction(35)
    assert led.total_credal_equity() == eq0 - Fraction(1)


# --------------------------------------------------------------------------- #
# Part 3: Pillar 4 Realization (FundedGrowth.lean)
# --------------------------------------------------------------------------- #


def test_pillar4_dinkelbach_margin_tranche_recycling_log_growth_and_sequence_form() -> None:
    # 1. Checked breadth multiplier table (`checked_breadth_multiplier_table`)
    assert breadth_multiplier(100, Fraction(1, 1000)) == Fraction(91)
    assert breadth_multiplier(100, Fraction(1, 100)) == Fraction(505, 10)
    assert breadth_multiplier(100, Fraction(1, 10)) == Fraction(10)
    assert breadth_multiplier(100, Fraction(1)) == Fraction(200, 101)

    # Exact rational Dinkelbach oracle check against ALL 2^m subsets!
    opps = [
        OpportunityRate("fast_fat", alpha=Fraction(2), log_gain=Fraction(5, 100), occupation_time=Fraction(1, 10)),
        OpportunityRate("slow_ok", alpha=Fraction(1), log_gain=Fraction(3, 100), occupation_time=Fraction(2)),
        OpportunityRate("med_good", alpha=Fraction(3), log_gain=Fraction(4, 100), occupation_time=Fraction(1, 5)),
        OpportunityRate("zero_occ", alpha=Fraction(1), log_gain=Fraction(1, 100), occupation_time=Fraction(0)),
        OpportunityRate("neg_edge", alpha=Fraction(5), log_gain=Fraction(-2, 100), occupation_time=Fraction(1, 10)),
    ]
    dres = solve_dinkelbach_optimal_quote_set(opps)
    assert dres.fixed_point_residual == Fraction(0)  # EXACT zero rational residual!
    for r in range(len(opps) + 1):
        for sub in itertools.combinations(opps, r):
            assert renewal_growth_rate(sub) <= dres.optimal_growth_rate
    assert renewal_growth_rate([opps[j] for j in dres.selected_indices]) == dres.optimal_growth_rate
    assert "slow_ok" not in dres.selected_ids  # Endogenously excluded despite positive +3% gain!
    assert "zero_occ" in dres.selected_ids

    # 2. PMUS clearing margin geometry & self-financing tranche-chunked recycling pump!
    assert mutually_exclusive_margin([10, 25, 15]) == Fraction(25)
    assert directional_ladder_margin([100, -100]) == Fraction(0)
    assert directional_ladder_margin([-100, 100]) == Fraction(100)
    # Verify portfolio_margin matches directional ladder explicitly
    dir_y = [(0, 0), (1, 0), (1, 1)]
    assert portfolio_margin(dir_y, (100, -100)) == Fraction(0)

    # Checked tranche-chunked recycling witness (`$10` sweeps 100-ct 45c/50c book that fails at `$95` single-shot!)
    plan_int = plan_tranche_chunked_recycling(
        starting_bp=Fraction(10),
        buy_lower_ask=Fraction(45, 100),
        sell_higher_bid=Fraction(50, 100),
        available_depth=Fraction(100),
        lot_step=Fraction(1),
    )
    assert plan_int.single_shot_feasible is False
    assert plan_int.single_shot_bp_required == Fraction(95)
    assert plan_int.steps[0].tranche_qty == Fraction(10)
    assert plan_int.steps[0].ending_bp == Fraction(105, 10)  # $10.50 after 1st tranche!
    assert plan_int.total_qty_swept == Fraction(100)  # Sweeps ALL 100 contracts with only $10 starting capital!
    assert plan_int.ending_bp == Fraction(15)  # +$5.00 profit (+50% return on $10 before settlement!)

    # Exact continuous geometric compounding formula `B_K = B_0 * (1 + edge / c_peak)^K`!
    plan_cont = plan_tranche_chunked_recycling(
        starting_bp=Fraction(10),
        buy_lower_ask=Fraction(45, 100),
        sell_higher_bid=Fraction(50, 100),
        available_depth=Fraction(10000),
        lot_step=None,
        max_tranches=5,
    )
    assert plan_cont.ending_bp == Fraction(10) * (Fraction(1) + Fraction(5, 95)) ** 5

    # 3. Attainable-Wealth Robust Log-Growth Strong Dual: Kelly counterexample (`+$100 / -$50`)
    kelly_lv = CollateralFillLevel(
        FillCoupledLevel("kelly_bet", phi=(1, 1), depth=1, sign=1, price=Fraction(50), payoff=(0, 150)),
        lockup=(),
    )
    res_kelly = solve_robust_log_growth_dual(
        [kelly_lv],
        laws=[(Fraction(1, 2), Fraction(1, 2))],
        budgets=(),
        initial_wealth=Fraction(100),
    )
    assert res_kelly.submissions[0] == pytest.approx(0.5, abs=1e-4)  # Half-size Kelly optimal!
    assert res_kelly.primal_log_growth == pytest.approx(0.5 * math.log(9.0 / 8.0), abs=1e-7)
    assert res_kelly.duality_gap < 1e-7
    assert res_kelly.dual_kl_upper_bound == pytest.approx(res_kelly.dual_exp_cone_upper_bound, abs=1e-9)

    # Multi-law composite credal log-growth WITH binding segregated collateral!
    lv_c1 = CollateralFillLevel(
        FillCoupledLevel("trade1", phi=(1, 1), depth=1, sign=1, price=Fraction(40), payoff=(0, 100)),
        lockup=(Fraction(40),),
    )
    res_comp = solve_robust_log_growth_dual(
        [lv_c1],
        laws=[(Fraction(3, 10), Fraction(7, 10)), (Fraction(45, 100), Fraction(55, 100))],
        budgets=(Fraction(20),),  # Caps u <= 0.5
        initial_wealth=Fraction(100),
    )
    assert res_comp.submissions[0] <= 0.5 + 1e-6
    assert res_comp.duality_gap < 1e-5
    assert res_comp.dual_kl_upper_bound >= res_comp.primal_log_growth - 1e-8

    # 4. Causal Sequence-Form Robust Policy Strong Duality + Persistent (`+20c`) vs Rectangular (`-40c`)!
    # Tree: root flows 1 into probe (x0=1), after observing θ, choose a2=F (x1) or a2=T (x2) for obs=F,
    # and a2=F (x3) or a2=T (x4) for obs=T.
    # Flow constraints: x0 = 1, x1 + x2 - x0 = 0, x3 + x4 - x0 = 0.
    # Under persistent θ=F: obs=F triggers -> reward -0.10*x0 + 0.30*x1 - 0.30*x2
    # Under persistent θ=T: obs=T triggers -> reward -0.10*x0 - 0.30*x3 + 0.30*x4
    E_seq = [
        [1, 0, 0, 0, 0],
        [-1, 1, 1, 0, 0],
        [-1, 0, 0, 1, 1],
    ]
    e_seq = [1, 0, 0]
    g_seq = [
        [Fraction(-1, 10), Fraction(3, 10), Fraction(-3, 10), 0, 0],
        [Fraction(-1, 10), 0, 0, Fraction(-3, 10), Fraction(3, 10)],
    ]
    sf_res = solve_sequence_form_robust_policy(E_seq, e_seq, g_seq)
    assert sf_res.primal_value == pytest.approx(0.20, abs=1e-10)
    assert sf_res.dual_value == pytest.approx(0.20, abs=1e-10)
    assert sf_res.duality_gap < 1e-10

    # Causal martingale fill-covariance identity & zero-edge 100x hitting ceiling (`<= 1%`)
    cf = causal_martingale_fill_covariance(
        cell_probs=(Fraction(1, 2), Fraction(1, 2)),
        signed_fills=(Fraction(2, 10), Fraction(8, 10)),
        post_fill_martingale_values=(Fraction(0), Fraction(1)),
        quote_price=Fraction(52, 100),
    )
    assert cf.expected_profit == Fraction(14, 100)
    assert zero_edge_hitting_prob_ceiling(100) == Fraction(1, 100)


# --------------------------------------------------------------------------- #
# Part 4: Pillar 5 Realization (EndogenousGrowth.lean)
# --------------------------------------------------------------------------- #


def test_pillar5_semi_markov_endogenous_teleportation_marshall_olkin_and_anytime_learning() -> None:
    # 1. Exact 3-state 2-office Semi-Markov model (`exploit_endogenous_two_office_teleportation`):
    #    Bridge-only caps at 1%/step; adding -1% negative-static-spread teleportation jumps 4.5x to 4.5%/step
    #    with derived endogenous bias spread `h*(bal) - h*(officeA) = +5.5%`!
    states = ("bal", "officeA", "officeB")
    actions = ("arb", "idle", "bridge", "teleport")
    P_full = [
        # bal
        [(0, Fraction(1, 2), Fraction(1, 2)), (1, 0, 0), (1, 0, 0), (1, 0, 0)],
        # officeA
        [(0, 1, 0), (0, 1, 0), (1, 0, 0), (1, 0, 0)],
        # officeB
        [(0, 0, 1), (0, 0, 1), (1, 0, 0), (1, 0, 0)],
    ]
    g_full = [
        [Fraction(10, 100), 0, 0, 0],
        [0, 0, Fraction(-5, 100), Fraction(-1, 100)],
        [0, 0, Fraction(-5, 100), Fraction(-1, 100)],
    ]
    tau_full = [
        [1, 1, 1, 1],
        [1, 1, 4, 1],
        [1, 1, 4, 1],
    ]
    model_full = SemiMarkovFundingModel(states, actions, g_full, tau_full, P_full)
    sm_res = solve_semi_markov_log_growth(model_full, anchor_state=1)  # anchor h(officeA) = 0
    assert sm_res.optimal_growth_rate == pytest.approx(0.045, abs=1e-10)
    assert sm_res.dual_growth_rate == pytest.approx(0.045, abs=1e-10)
    assert sm_res.duality_gap < 1e-10
    assert sm_res.max_flow_violation < 1e-10
    assert sm_res.max_bellman_violation < 1e-10
    assert sm_res.max_complementary_slackness < 1e-10
    # Derived endogenous bias spread h*(bal) - h*(officeA) == +0.055!
    assert sm_res.bias_potentials_h[0] - sm_res.bias_potentials_h[1] == pytest.approx(0.055, abs=1e-10)

    # Davis-Norman transfer wedge: physical bridge (5% fee, tau=4) sits strictly INSIDE no-trade wedge!
    wedge = davis_norman_transfer_wedge(
        sm_res.bias_potentials_h,
        sm_res.optimal_growth_rate,
        src_state=1,
        dst_state=0,
        proportional_fee=0.05,
        transfer_latency=4.0,
    )
    assert wedge.in_no_trade_wedge is True
    assert wedge.should_transfer is False

    # 2. Marshall-Olkin Common-Shock Shared BP & PMUS Simultaneous-Sweep Offset-Making Exploit!
    opps2 = [
        OpportunityRate("m0", alpha=1, log_gain=Fraction(2, 100), occupation_time=1),
        OpportunityRate("m1", alpha=1, log_gain=Fraction(2, 100), occupation_time=1),
    ]
    toxic_shock = CommonShock(
        "macro_news",
        rate_beta=1,
        footprint=(0, 1),
        joint_log_gain=lambda s: Fraction(-10, 100) if len(s) == 2 else Fraction(0),
        joint_occupation=lambda _: Fraction(1),
    )
    assert is_orthogonal_to_shocks({0}, [toxic_shock]) is True
    assert is_orthogonal_to_shocks({0, 1}, [toxic_shock]) is False
    assert marshall_olkin_renewal_rate(opps2, [toxic_shock], {0, 1}) < 0
    assert marshall_olkin_renewal_rate(opps2, [toxic_shock], {0}) > 0

    # Orthogonal cluster identity (`orthogonal_clusters_zero_shock_collision`)
    orth_shocks = [
        CommonShock("sh0", 2, (0,), lambda _: Fraction(2, 100), lambda _: Fraction(1)),
        CommonShock("sh1", 3, (1,), lambda _: Fraction(2, 100), lambda _: Fraction(1)),
    ]
    assert is_orthogonal_to_shocks({0, 1}, orth_shocks) is True
    assert marshall_olkin_renewal_rate(opps2, orth_shocks, {0, 1}) == renewal_growth_rate(
        effective_orthogonal_opportunities(opps2, orth_shocks)
    )

    # PMUS Simultaneous-Sweep Combinatorial Offset-Maker (`exploit_simultaneous_sweep_offset_maker`):
    # Even with ZERO standalone single-leg edge (gL = gH = 0), recognized offset sweep generates > 0 growth!
    sweep = evaluate_simultaneous_sweep_offset_maker(
        alpha_lower=1,
        alpha_higher=1,
        g_lower=0,
        g_higher=0,
        tau_lower=1,
        tau_higher=1,
        shock_rate_beta=2,
        buy_lower_bid=Fraction(45, 100),
        sell_higher_ask=Fraction(50, 100),
        maker_rebate_per_leg=Fraction(1, 200),
        capital_base=Fraction(1),
    )
    assert sweep.rate_without_shock == Fraction(0)
    assert sweep.rate_with_offset_sweep > 0
    assert sweep.post_sweep_margin == Fraction(0)

    # 3. Ville's Maximal Inequality, Universal Portfolio Causal Telescoping, & Anytime KL Fill-Tilt Learning!
    tree = FiltrationNode(
        value=1,
        probs=(Fraction(1, 2), Fraction(1, 2)),
        children=(
            FiltrationNode(
                value=Fraction(3, 2),
                probs=(Fraction(1, 2), Fraction(1, 2)),
                children=(FiltrationNode(Fraction(5, 2)), FiltrationNode(Fraction(1, 2))),
            ),
            FiltrationNode(Fraction(1, 2)),
        ),
    )
    assert is_nonneg_supermartingale(tree) is True
    assert ville_hit_probability(tree, Fraction(2)) <= tree.value / Fraction(2)
    assert stopped_expectation(tree, lambda n: n.value >= Fraction(3, 2)) <= tree.value

    # Causal universal portfolio telescoping & non-asymptotic regret bound
    mix = UniversalModelMixture(("toxic", "favorable"), (0.5, 0.5))
    rng = random.Random(7)
    for _ in range(40):
        r0 = 0.98 + 0.04 * rng.random()
        r1 = 1.03 + 0.04 * rng.random()
        mix.update((r0, r1))
    assert mix.mixture_wealth == pytest.approx(
        0.5 * mix.expert_wealths[0] + 0.5 * mix.expert_wealths[1], rel=1e-12
    )
    assert math.log(mix.mixture_wealth) >= mix.max_expert_log_wealth() - mix.guaranteed_regret_bound() - 1e-12

    # End-to-end Anytime-Valid Online Fill-Tilt Discovery + Plug-In to Pillar 4 Log-Growth Dual!
    # True joint (world, fill) law: favorable fill-tilt where ask @ 0.52 earns +14c expected profit!
    # Scenarios: 0=(Y=0, nofill), 1=(Y=0, fill), 2=(Y=1, nofill), 3=(Y=1, fill)
    # True probs: (0.40, 0.10, 0.10, 0.40) -> P(Y=1)=0.50 (no static edge!), E[phi|Y=1]=0.80, E[phi|Y=0]=0.20!
    true_law = (0.40, 0.10, 0.10, 0.40)
    learner = AnytimeFillTiltLearner(num_scenarios=4, alpha=0.05)
    # Feed 400 exact empirical draws (160, 40, 40, 160)
    learner.observe_many([0] * 160 + [1] * 40 + [2] * 40 + [3] * 160)
    cert = learner.certificate()
    assert learner.law_in_confidence_set(true_law) is True
    assert kl_divergence(cert.empirical_dist, true_law) <= cert.kl_ball_radius + 1e-12

    # Plug anytime-valid KL-ball boundary laws straight into Pillar 4 Robust Log-Growth Dual!
    lv_online = CollateralFillLevel(
        FillCoupledLevel(
            "maker_ask_52",
            phi=(0, 1, 0, 1),
            depth=10,
            sign=1,
            price=Fraction(52, 100),
            payoff=(0, 0, 1, 1),
        ),
        lockup=(Fraction(52, 10),),
    )
    net_dir = [float(x) for x in lv_online.level.net_profit_vector()]
    credal_laws = learner.credal_boundary_laws(extra_directions=[net_dir])
    lg_online = solve_robust_log_growth_dual(
        [lv_online],
        laws=credal_laws,
        budgets=(Fraction(50),),
        initial_wealth=Fraction(100),
    )
    # After 400 fills, the shrinking anytime-valid KL ball strictly unlocks positive robust log-growth!
    assert lg_online.primal_log_growth > 0.0
    assert lg_online.submissions[0] > 0.0
    assert lg_online.duality_gap < 1e-5
