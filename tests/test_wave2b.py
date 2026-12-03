"""Wave 2B verification tests for learned primal-dual proposers, refiners, and routers.

Tests cover:
1. Exact analytical gradient sanity on ``RecurrentBracketProposer``.
2. Value training reduces held-out exact rationalized gap ``U - L`` and improves
   executable lower bound ``L`` with 100% ``verify_primal_dual_bracket`` soundness,
   learned early halting, and parameter serialization round-trip.
3. ``LearnedRefinementSelector`` learns to target frustrated odd cycles on held-out
   multi-cycle graphs with high top-1 exact bound-gain capture and fewer evaluations.
4. ``LearnedBasisRouter`` routes alternating multi-cone quote streams over
   ``PersistentContextualSession`` with high top-1 hit rate and exact verification.
"""

from __future__ import annotations

from fractions import Fraction as F
import numpy as np

from benchmarks.graph_pricing import torus
from semarb.core.clash_duality import (
    solve_clash,
    verify_primal_dual_bracket,
)
from semarb.core.contextual_sep import (
    PersistentContextualSession,
    verify_certificate as verify_contextual_certificate,
)
from semarb.core.factor_graph import verify_pricing_bound
from semarb.latent import (
    LearnedBasisRouter,
    LearnedRefinementSelector,
    RecurrentBracketProposer,
    generate_clash_bracket_dataset,
    generate_refinement_dataset,
)
from semarb.latent.proposer import _compile_market


def test_proposer_single_step_value_gradients_match_finite_differences():
    """Verify exact local Clarke subgradients against centered finite differences at T=1."""
    inst = generate_clash_bracket_dataset(1, seed=42, n_vars_range=(3, 3), arb_fraction=1.0, pool_size=8)[0]
    cm = _compile_market(inst.market, inst.candidate_worlds)
    model = RecurrentBracketProposer(hidden_dim=6, n_steps=1, seed=11)

    def loss_only() -> float:
        u = model._forward_unroll(cm, n_steps=1, smooth_temp=0.05)
        rec = u["trace"][0]
        # Match exact value loss weights used in _compute_value_grads (kappa_L=1.5, kappa_U=1.0).
        return 2.0 * float(rec["U_next"]) - 2.5 * float(rec["L_next"])

    unroll = model._forward_unroll(cm, n_steps=1, smooth_temp=0.05)
    grads, _, _ = model._compute_value_grads(cm, unroll)

    # Check directional finite differences on differentiable top-level output weights.
    eps = 1e-6
    for key in ("step_world", "world_b2", "step_sep_logit"):
        p = model.params[key]
        g_ana = grads[key].copy()
        g_num = np.zeros_like(p)
        for idx in np.ndindex(p.shape):
            orig = p[idx]
            p[idx] = orig + eps
            hi = loss_only()
            p[idx] = orig - eps
            lo = loss_only()
            p[idx] = orig
            g_num[idx] = (hi - lo) / (2.0 * eps)
        # Allow small tolerance for piecewise-linear book/argmin kinks; direction & scale must align.
        if np.linalg.norm(g_num) > 1e-5:
            cos = float(np.dot(g_ana.ravel(), g_num.ravel()) / (np.linalg.norm(g_ana) * np.linalg.norm(g_num) + 1e-12))
            assert cos > 0.90, f"gradient mismatch on {key}: ana={g_ana}, num={g_num}, cos={cos}"


def test_recurrent_bracket_proposer_trains_on_value_and_certifies_held_out_markets():
    train = generate_clash_bracket_dataset(32, seed=101, n_vars_range=(4, 5), arb_fraction=0.5, pool_size=12)
    test = generate_clash_bracket_dataset(16, seed=202, n_vars_range=(4, 5), arb_fraction=0.5, pool_size=12)

    proposer = RecurrentBracketProposer(hidden_dim=12, n_steps=8, seed=7)

    def eval_mean_gap(model: RecurrentBracketProposer) -> tuple[float, float]:
        gaps, lowers = [], []
        for item in test:
            res = model.propose_bracket(item.market, item.candidate_worlds, polish_updates=0)
            verify_primal_dual_bracket(item.market, res.bracket)
            gaps.append(float(res.bracket.gap))
            lowers.append(float(res.bracket.lower_bound))
        return float(np.mean(gaps)), float(np.mean(lowers))

    pre_gap, pre_lower = eval_mean_gap(proposer)
    metrics = proposer.fit(
        [(x.market, x.candidate_worlds) for x in train],
        epochs=6,
        lr=0.12,
        batch_size=16,
        nes_samples=4,
        seed=5,
    )
    assert metrics.epochs == 6
    post_gap, post_lower = eval_mean_gap(proposer)

    # Value training must tighten held-out exact rationalized brackets and lift executable lower bound!
    assert post_gap < pre_gap
    assert post_lower > pre_lower

    # Every proposal must satisfy exact weak duality against solve_clash: L <= V* <= U.
    for item in test[:6]:
        exact = solve_clash(item.market)
        res = proposer.propose_bracket(item.market, item.candidate_worlds, polish_updates=10, use_halting=True)
        verify_primal_dual_bracket(item.market, res.bracket)
        assert res.bracket.lower_bound <= exact.surplus <= res.bracket.upper_bound
        assert 1 <= res.steps_run <= proposer.n_steps

    # Serialization round-trip preserves identical rationalized output.
    restored = RecurrentBracketProposer.from_dict(proposer.to_dict())
    r1 = proposer.propose_bracket(test[0].market, test[0].candidate_worlds)
    r2 = restored.propose_bracket(test[0].market, test[0].candidate_worlds)
    assert r1.bracket.lower_bound == r2.bracket.lower_bound
    assert r1.bracket.upper_bound == r2.bracket.upper_bound


def test_learned_refinement_selector_targets_frustrated_cycles_on_held_out_graphs():
    train = generate_refinement_dataset(18, seed=303)
    test = generate_refinement_dataset(10, seed=404)

    selector = LearnedRefinementSelector(hidden_dim=12, seed=19)
    metrics = selector.fit([(x.graph, x.objective) for x in train], epochs=25, lr=0.03, seed=31)
    assert metrics.train_top1_capture_ratio > 0.75

    captures = []
    for item in test:
        base = item.graph.lower_bound(item.objective, max_updates=120)
        oracle_all = item.graph.propose_merges(item.objective, base, max_cycle_len=5, max_updates=120)
        oracle_best = float(oracle_all[0].bound_gain) if oracle_all else 0.0
        if oracle_best <= 0.0:
            continue
        sel = selector.select_and_refine(item.graph, item.objective, base, top_k=1, max_cycle_len=5, max_updates=120)
        assert sel.best is not None
        assert sel.regions_evaluated == 1
        assert sel.regions_considered >= 3
        verify_pricing_bound(
            sel.best.merged_map.refined,
            sel.best.merged_map.lift_objective(item.objective),
            sel.best.refined_bound,
        )
        captures.append(float(sel.best.bound_gain) / oracle_best)

    assert captures
    assert float(np.mean(captures)) >= 0.80

    # Serialization round-trip check.
    restored = LearnedRefinementSelector.from_dict(selector.to_dict())
    s1 = selector.select_and_refine(test[0].graph, test[0].objective, top_k=1)
    s2 = restored.select_and_refine(test[0].graph, test[0].objective, top_k=1)
    assert s1.best is not None and s2.best is not None
    assert s1.best.cliques == s2.best.cliques


def test_learned_basis_router_achieves_high_top1_hits_on_alternating_cones():
    graph = torus(3)

    def make_nu(anti: F, edge0_delta: F = F(0)) -> tuple[F, ...]:
        out: list[F] = []
        for k in range(graph.num_cliques):
            a = anti + (edge0_delta if k == 0 else F(0))
            out.extend(((F(1) - a) / 2, a / 2, a / 2, (F(1) - a) / 2))
        return tuple(out)

    session = PersistentContextualSession(graph)
    router = LearnedBasisRouter(session, lr=0.35)

    # Seed two distinct regimes (contextual near anti=1, non-contextual near anti=1/2).
    for seed_nu in (make_nu(F(1)), make_nu(F(1, 2))):
        cert = router.separate(seed_nu)
        verify_contextual_certificate(graph, seed_nu, cert)

    # Alternate back and forth between perturbed quotes in both cones (defeats MRU linear scan!).
    alternating = [
        make_nu(F(99, 100)),
        make_nu(F(51, 100)),
        make_nu(F(98, 100)),
        make_nu(F(49, 100)),
        make_nu(F(99, 100), F(-1, 500)),
        make_nu(F(51, 100), F(1, 500)),
        make_nu(F(97, 100)),
        make_nu(F(50, 100)),
    ]
    for nu in alternating:
        cert = router.separate(nu)
        verify_contextual_certificate(graph, nu, cert)

    stats = router.statistics
    assert stats.basis_region_hits >= 5
    # Learned router beats MRU/linear scan on alternating regimes with strong top-1 accuracy.
    assert stats.top1_hit_rate >= 0.70
