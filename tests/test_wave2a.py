"""Wave 2A paired soundness and completeness verification tests.

Covers:
1. Sparse ``DualUpperCertificate`` & ``PrimalDualBracket`` (0-oracle verification,
   tamper rejection, zero-arb pruning, exact bracket L <= V* <= U, Tier-1 vs Tier-2
   action admissibility classification).
2. ``PersistentContextualSession`` (certified basis-region cache hits with 0 oracle /
   0 HiGHS solves, degenerate non-contextual basis protection, region_hint routing,
   warm-started CG on cone exit, structural Farkas ray hits).
3. World-preserving clique-merge structural refinement (``merge_cliques`` &
   ``propose_merges`` closing frustrated odd-cycle pairwise integrality gaps).
4. Adaptive shrunk likelihood-ratio e-values & ``MixtureESRMonitor`` (exact rational
   null expectation <= 1, stake conservation, anytime alarm behavior).
5. Exact Brown-Smith-Sun information-relaxation stopping duality (exact finite-tree
   verification proving E[R(pi)] <= V* <= V_BSS and pathwise zero-variance equality
   V_BSS == V* when using the exact Bellman value function).
"""

from __future__ import annotations

from dataclasses import replace
from fractions import Fraction as F

import pytest

from benchmarks.graph_pricing import torus
from semarb.core.clash_duality import (
    ActionTier,
    ClashMarket,
    Instrument,
    OrderBookLadder,
    PriceLevel,
    bracket_portfolio,
    build_dual_upper_certificate,
    classify_action,
    solve_clash,
    verify_dual_upper_certificate,
    verify_primal_dual_bracket,
)
from semarb.core.contextual_sep import (
    ContextualRegime,
    PersistentContextualSession,
    separate,
    verify_certificate as verify_contextual_certificate,
)
from semarb.core.epistemic import PayoffInterval
from semarb.core.execution_guards import (
    INFORMED,
    MixtureESRMonitor,
    PhysicalQueueKernel,
    QueueCancelPolicy,
    UNINFORMED,
    bss_stopping_path_bound,
    exact_bss_stopping_tree,
    shrunk_likelihood_ratio_evalue,
    verify_likelihood_ratio_law,
)
from semarb.core.factor_graph import SemanticFactorGraph, verify_pricing_bound


def _clash_two_venue_market(ask2: F, bid1: F, dispute: PayoffInterval) -> ClashMarket:
    # Single binary variable with 2 states: clean False (0) and clash/True (1).
    graph = SemanticFactorGraph((2,), ((0,),), (((0,), (1,)),))
    inst1 = Instrument(
        "v1", 0, (PayoffInterval(0, 0), PayoffInterval(1, 1)),
        OrderBookLadder(asks=(PriceLevel(bid1 + F(1, 20), 5),), bids=(PriceLevel(bid1, 5),)),
    )
    inst2 = Instrument(
        "v2", 0, (PayoffInterval(0, 0), dispute),
        OrderBookLadder(asks=(PriceLevel(ask2, 5),), bids=(PriceLevel(ask2 - F(1, 20), 5),)),
    )
    return ClashMarket(graph, (inst1, inst2))


# --------------------------------------------------------------------------- #
# 1. DualUpperCertificate, PrimalDualBracket, and Tier-1 / Tier-2 Admissibility
# --------------------------------------------------------------------------- #


def test_dual_upper_certificate_soundness_and_completeness():
    # Fair no-arb market: v1 in [0, 1], v2 in [0, [1/2, 3/4]], spreads bracket [1/2, 1/2] and [3/8, 3/8].
    market = _clash_two_venue_market(ask2=F(4, 10), bid1=F(45, 100), dispute=PayoffInterval(F(1, 2), F(3, 4)))
    cert = build_dual_upper_certificate(market, worlds=((0,), (1,)))
    verify_dual_upper_certificate(market, cert)
    assert cert.upper_bound == F(0)
    assert cert.certifies_no_arbitrage

    # Explicit simplex weights & realizations path.
    explicit = build_dual_upper_certificate(
        market,
        worlds=((0,), (1,)),
        weights=(F(1, 2), F(1, 2)),
        realizations={(0,): (F(0), F(0)), (1,): (F(1), F(3, 4))},
    )
    verify_dual_upper_certificate(market, explicit)
    assert explicit.fair_price == (F(1, 2), F(3, 8))
    assert explicit.upper_bound == F(0)

    # Mutation resistance: tampered fair price, tampered upper bound, bad weights, out-of-box realization.
    with pytest.raises(ValueError, match="fair price"):
        verify_dual_upper_certificate(market, replace(explicit, fair_price=(F(1, 2), F(1, 2))))
    with pytest.raises(ValueError, match="upper bound"):
        verify_dual_upper_certificate(market, replace(explicit, upper_bound=F(1, 10)))
    with pytest.raises(ValueError, match="sum to one"):
        verify_dual_upper_certificate(market, replace(explicit, measure=(((0,), F(1, 3)), ((1,), F(1, 3)))))
    with pytest.raises(ValueError, match="outside its payoff box"):
        verify_dual_upper_certificate(
            market,
            replace(
                explicit,
                realizations=(((0,), (F(0), F(0))), ((1,), (F(1), F(9, 10)))),
                fair_price=(F(1, 2), F(9, 20)),
                upper_bound=market.conjugate((F(1, 2), F(9, 20))),
            ),
        )
    # Inadmissible world rejected at construction and verification.
    restricted = market.restrict(0, lambda row: row == (0,))
    with pytest.raises(ValueError, match="inadmissible"):
        build_dual_upper_certificate(restricted, worlds=((1,),))
    with pytest.raises(ValueError, match="inadmissible"):
        verify_dual_upper_certificate(restricted, explicit)


def test_primal_dual_bracket_and_action_tier_classification():
    # Arbitrage market: lower facet violation ask2 = 1/5 < delta_lo * bid1 = (1/2) * (3/5) = 3/10.
    market = _clash_two_venue_market(ask2=F(1, 5), bid1=F(3, 5), dispute=PayoffInterval(F(1, 2), F(3, 4)))
    opt = solve_clash(market)
    assert opt.surplus > 0

    # Optimal portfolio brackets V* tightly: L == V* == U.
    bracket = bracket_portfolio(market, opt.portfolio, upper_worlds=((0,), (1,)))
    verify_primal_dual_bracket(market, bracket)
    assert bracket.lower_bound == opt.surplus == bracket.upper_bound
    assert bracket.is_exact
    assert bracket.decision() == "executable"

    # Zero portfolio gives [0, V*] -> refinable.
    zero_bracket = bracket_portfolio(market, (F(0), F(0)), upper_worlds=((0,), (1,)))
    verify_primal_dual_bracket(market, zero_bracket)
    assert zero_bracket.lower_bound == F(0)
    assert zero_bracket.upper_bound == opt.surplus
    assert zero_bracket.decision() == "refinable"

    # Tier-1 vs Tier-2 vs Inadmissible action classification.
    t1 = classify_action(bracket.primal, available_risk_budget=F(0))
    assert t1.tier is ActionTier.TIER_1_CERTIFIED_ARB
    assert t1.required_risk_budget == F(0) and t1.admissible

    # Directional unhedged long on v1 (buy 1 at 13/20, worst payoff 0 -> worst surplus = -13/20).
    risky_bracket = bracket_portfolio(market, (F(1), F(0)), upper_worlds=((0,), (1,)))
    t2 = classify_action(risky_bracket.primal, available_risk_budget=F(7, 10), expected_net_value=F(1, 10))
    assert t2.tier is ActionTier.TIER_2_RISK_BUDGETED
    assert t2.worst_case_surplus == -F(13, 20)
    assert t2.required_risk_budget == F(13, 20)
    assert t2.admissible

    inadm = classify_action(risky_bracket.primal, available_risk_budget=F(1, 2), expected_net_value=F(1, 10))
    assert inadm.tier is ActionTier.INADMISSIBLE
    assert not inadm.admissible


# --------------------------------------------------------------------------- #
# 2. PersistentContextualSession: Certified Basis Regions & World-Pool Reuse
# --------------------------------------------------------------------------- #


def test_persistent_contextual_session_basis_hits_and_exact_verification():
    graph = torus(3)

    def torus_nu(anti: F, deltas: dict[int, F] | None = None) -> tuple[F, ...]:
        d = deltas or {}
        out: list[F] = []
        for k in range(graph.num_cliques):
            a = anti + d.get(k, F(0))
            out.extend(((F(1) - a) / 2, a / 2, a / 2, (F(1) - a) / 2))
        return tuple(out)

    session = PersistentContextualSession(graph)

    # Cold contextual solve caches basis region 0.
    nu0 = torus_nu(F(1))
    c0 = session.separate(nu0)
    verify_contextual_certificate(graph, nu0, c0)
    assert c0.regime is ContextualRegime.PROBABILISTICALLY_CONTEXTUAL
    assert c0.negativity == F(1, 2)
    assert session.statistics.cached_regions == 1

    # Small perturbation inside the certified contextual basis cone -> 0 oracle calls, 0 master solves!
    nu1 = torus_nu(F(99, 100))
    c1 = session.separate(nu1, region_hint=0)
    verify_contextual_certificate(graph, nu1, c1)
    assert c1.telemetry.oracle_calls == 0
    assert c1.telemetry.master_solves == 0
    assert c1.telemetry.lp_routes[0].startswith("cached-basis-region:")
    assert c1.negativity == separate(graph, nu1).negativity

    # Non-contextual quote caches a NON_CONTEXTUAL region; nearby perturbation hits it with 0 oracle calls.
    nu_nc0 = torus_nu(F(1, 2))
    c_nc0 = session.separate(nu_nc0)
    verify_contextual_certificate(graph, nu_nc0, c_nc0)
    assert c_nc0.regime is ContextualRegime.NON_CONTEXTUAL

    nu_nc1 = torus_nu(F(51, 100))
    c_nc1 = session.separate(nu_nc1)
    verify_contextual_certificate(graph, nu_nc1, c_nc1)
    assert c_nc1.regime is ContextualRegime.NON_CONTEXTUAL
    assert c_nc1.telemetry.oracle_calls == 0
    assert c_nc1.telemetry.master_solves == 0

    # Structural identity violation (R b != 0) returns instant Farkas ray in 0 LP solves.
    bad_nu = (F(1, 4), F(1, 4), F(1, 4), F(1, 2)) + nu0[4:]
    c_bad = session.separate(bad_nu)
    verify_contextual_certificate(graph, bad_nu, c_bad)
    assert c_bad.regime is ContextualRegime.AFFINELY_CONTEXTUAL
    assert c_bad.telemetry.master_solves == 0
    assert session.statistics.structural_farkas_hits == 1
    assert session.statistics.basis_region_hits >= 2


# --------------------------------------------------------------------------- #
# 3. Clique-Merge Structural Refinement (Frustrated Odd Cycles)
# --------------------------------------------------------------------------- #


@pytest.mark.parametrize("length", [3, 5])
def test_clique_merge_closes_frustrated_odd_cycle_gap(length: int):
    cliques = tuple((i, (i + 1) % length) for i in range(length))
    graph = SemanticFactorGraph.with_full_tables((2,) * length, cliques)
    psi = (F(1), F(0), F(0), F(1)) * length

    # Pairwise relaxation has a strict gap (0 < 1) on an anti-ferromagnetic odd cycle.
    base = graph.lower_bound(psi, max_updates=200)
    verify_pricing_bound(graph, psi, base)
    exact = graph.oracle().minimize(psi).value
    assert exact == F(1)
    assert base.lower_bound == F(0)

    # propose_merges discovers the cycle, merges it, and closes the gap identically to 1!
    candidates = graph.propose_merges(psi, base, max_cycle_len=length, max_updates=200)
    assert candidates
    best = candidates[0]
    assert best.refined_bound.lower_bound == F(1)
    assert best.bound_gain == F(1)
    lifted = best.merged_map.lift_objective(psi)
    verify_pricing_bound(best.merged_map.refined, lifted, best.refined_bound)

    # Exact world preservation across all 2^length global worlds.
    for mask in range(1 << length):
        world = tuple((mask >> i) & 1 for i in range(length))
        assert graph.contains(world) == best.merged_map.refined.contains(world)
        assert graph.settle(psi, world) == best.merged_map.refined.settle(lifted, world)


# --------------------------------------------------------------------------- #
# 4. Adaptive Mixture Likelihood-Ratio E-SR
# --------------------------------------------------------------------------- #


def test_likelihood_ratio_evalue_and_mixture_esr_monitor():
    null_law = {"stay": F(7, 10), "cancel": F(2, 10), "sweep": F(1, 10)}
    alt_law = {"stay": F(3, 10), "cancel": F(4, 10), "sweep": F(3, 10)}
    sub_alt = {"stay": F(2, 10), "cancel": F(4, 10), "sweep": F(2, 10)}

    assert verify_likelihood_ratio_law(null_law, alt_law, weight=F(1)) == F(1)
    assert verify_likelihood_ratio_law(null_law, alt_law, weight=F(1, 2)) == F(1)
    assert verify_likelihood_ratio_law(null_law, sub_alt, weight=F(1)) < F(1)

    with pytest.raises(ValueError, match="outside null support"):
        shrunk_likelihood_ratio_evalue(0.0, 0.25, weight=0.5)

    mon = MixtureESRMonitor(threshold=10.0, prior_weights=(F(1, 2), F(1, 2)))
    assert not mon.alarmed
    # Two strong sweep observations trigger the mixture alarm while conserving exact settled stake.
    e_sweep = shrunk_likelihood_ratio_evalue(0.1, 0.3, weight=1.0)
    mon.observe_ratios((e_sweep, e_sweep), stake=F(1))
    assert mon.S == F(1)
    assert mon.R == pytest.approx(3.0)
    mon.observe_ratios((e_sweep, e_sweep), stake=F(1))
    assert mon.S == F(2)
    assert mon.R == pytest.approx(12.0)
    assert mon.alarmed


# --------------------------------------------------------------------------- #
# 5. Exact Brown-Smith-Sun Information-Relaxation Stopping Duality
# --------------------------------------------------------------------------- #


def test_exact_bss_stopping_tree_zero_gap_and_valid_upper_bound():
    kernel = PhysicalQueueKernel(
        physical_depth_cap=4,
        market_order=F(1, 5),
        cancel_per_lot=F(1, 10),
        join=F(1, 10),
        sweep=(F(0), F(1, 5), F(1, 10), F(1, 20), F(1, 40)),
        uniformization_rate=F(1),
    )
    horizon = 4
    gain, loss = F(1, 10), F(1, 4)
    policy = QueueCancelPolicy(kernel, horizon, {0: (gain, loss)})

    exact_v0 = policy.value(0, 0, 1, 3)
    # Build exact V* lookup table for every state (step, q, l).
    exact_table = {
        (t, q, l): policy.value(0, t, q, l)
        for t in range(horizon)
        for l in range(1, kernel.physical_depth_cap + 1)
        for q in range(l)
    }
    # Perfect value function -> pathwise zero-variance equality min == mean == max == V*!
    mean_u, min_u, max_u = exact_bss_stopping_tree(kernel, horizon, gain, loss, 1, 3, exact_table)
    assert mean_u == exact_v0
    assert min_u == exact_v0
    assert max_u == exact_v0

    # Imperfect (zero) continuation approximation -> strictly valid upper bound >= V*!
    zero_mean_u, _, _ = exact_bss_stopping_tree(kernel, horizon, gain, loss, 1, 3, {})
    assert zero_mean_u >= exact_v0

    # Direct single-path helper sanity check.
    path_u = bss_stopping_path_bound([0.0, 0.0, 0.1], [0.05, 0.1], [0.04, 0.06])
    assert path_u == pytest.approx(0.05)
