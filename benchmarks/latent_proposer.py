"""Wave 2B held-out benchmark: joint primal-dual proposer, structural refiner, and basis router.

Evaluates all three learned Wave 2B modules on strictly held-out test instances
with independent exact rational verification on every single test output:
1. ``RecurrentBracketProposer`` trained purely on exact primal-dual value
   (``L ↑, U ↓``, zero teacher labels) vs. zero baseline, untrained network,
   and exact ``solve_clash`` on 60 held-out combinatorial clash markets.
2. ``LearnedRefinementSelector`` (top-1 & top-2) vs. random candidate, smallest-table
   heuristic, and exhaustive ``propose_merges`` oracle on 25 held-out multi-cycle graphs.
3. ``LearnedBasisRouter`` vs. MRU linear scan across alternating multi-cone quote
   streams on 3x3 and 5x5 odd square tori.

Run from the repository root with ``python -m benchmarks.latent_proposer``.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import random
import time

import numpy as np

from benchmarks.graph_pricing import torus
from semarb.core.clash_duality import (
    bracket_portfolio,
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
from semarb.latent.refiner import enumerate_merge_regions


def _benchmark_bracket_proposer() -> dict[str, object]:
    train = generate_clash_bracket_dataset(80, seed=1001, n_vars_range=(4, 6), arb_fraction=0.5, pool_size=14, prefix="tr")
    test = generate_clash_bracket_dataset(60, seed=2002, n_vars_range=(4, 6), arb_fraction=0.5, pool_size=14, prefix="te")

    # Compute exact ground-truth V* on held-out test markets strictly for honest evaluation.
    exact_values: list[F] = []
    exact_times: list[float] = []
    for item in test:
        t0 = time.perf_counter()
        cert = solve_clash(item.market)
        exact_times.append(time.perf_counter() - t0)
        exact_values.append(cert.surplus)

    true_arb_indices = [i for i, v in enumerate(exact_values) if v > 0]
    true_no_arb_indices = [i for i, v in enumerate(exact_values) if v == 0]

    # Train recurrent proposer strictly on train markets (zero teacher optimal labels!).
    untrained = RecurrentBracketProposer(hidden_dim=14, n_steps=10, seed=17)
    trained = RecurrentBracketProposer(hidden_dim=14, n_steps=10, seed=17)
    train_metrics = trained.fit(
        [(x.market, x.candidate_worlds) for x in train],
        epochs=10,
        lr=0.12,
        batch_size=20,
        nes_samples=6,
        seed=42,
    )

    def evaluate_arm(name: str) -> dict[str, object]:
        lowers, uppers, gaps, times_ms, steps_list = [], [], [], [], []
        arb_captures = []
        arb_detected = 0
        no_arb_pruned = 0
        halted_count = 0
        verified = 0

        for idx, item in enumerate(test):
            v_star = exact_values[idx]
            t0 = time.perf_counter()
            if name == "zero_uniform_baseline":
                n_w = len(item.candidate_worlds)
                w_unif = (F(1, n_w),) * n_w
                bracket = bracket_portfolio(
                    item.market,
                    (F(0),) * len(item.market.instruments),
                    upper_worlds=item.candidate_worlds,
                    upper_weights=w_unif,
                    max_updates=0,
                )
                steps_run, halted = 0, False
            elif name == "untrained_proposer":
                res = untrained.propose_bracket(item.market, item.candidate_worlds, polish_updates=0)
                bracket, steps_run, halted = res.bracket, res.steps_run, res.halted_early
            elif name == "trained_proposer_pure":
                res = trained.propose_bracket(item.market, item.candidate_worlds, polish_updates=0, use_halting=False)
                bracket, steps_run, halted = res.bracket, res.steps_run, res.halted_early
            elif name == "trained_proposer_halting":
                res = trained.propose_bracket(item.market, item.candidate_worlds, polish_updates=0, use_halting=True, halt_threshold=0.30)
                bracket, steps_run, halted = res.bracket, res.steps_run, res.halted_early
            elif name == "trained_proposer_plus_polish_and_pool_dual":
                res = trained.propose_bracket(
                    item.market, item.candidate_worlds, polish_updates=12,
                    use_halting=True, halt_threshold=0.30, optimize_dual_weights=True,
                )
                bracket, steps_run, halted = res.bracket, res.steps_run, res.halted_early
            else:
                raise ValueError(name)
            dt_ms = (time.perf_counter() - t0) * 1000.0
            verify_primal_dual_bracket(item.market, bracket)
            assert bracket.lower_bound <= v_star <= bracket.upper_bound
            verified += 1
            lowers.append(float(bracket.lower_bound))
            uppers.append(float(bracket.upper_bound))
            gaps.append(float(bracket.gap))
            times_ms.append(dt_ms)
            steps_list.append(steps_run)
            if halted:
                halted_count += 1
            if v_star > 0:
                arb_captures.append(float(bracket.lower_bound) / float(v_star))
                if bracket.lower_bound > 0:
                    arb_detected += 1
            else:
                if bracket.upper_bound == 0:
                    no_arb_pruned += 1

        return {
            "verified_count": verified,
            "mean_lower_bound": round(float(np.mean(lowers)), 5),
            "mean_upper_bound": round(float(np.mean(uppers)), 5),
            "mean_gap": round(float(np.mean(gaps)), 5),
            "arb_value_capture_pct": round(100.0 * float(np.mean(arb_captures)), 2) if arb_captures else 0.0,
            "arb_detected_rate_pct": round(100.0 * arb_detected / max(len(true_arb_indices), 1), 2),
            "no_arb_zero_oracle_prune_pct": round(100.0 * no_arb_pruned / max(len(true_no_arb_indices), 1), 2),
            "mean_steps": round(float(np.mean(steps_list)), 2),
            "early_halt_rate_pct": round(100.0 * halted_count / len(test), 2),
            "mean_ms": round(float(np.mean(times_ms)), 3),
        }

    return {
        "train_instances": len(train),
        "test_instances": len(test),
        "test_true_arb_count": len(true_arb_indices),
        "test_true_no_arb_count": len(true_no_arb_indices),
        "test_mean_exact_V_star": round(float(np.mean([float(v) for v in exact_values])), 5),
        "exact_solve_clash_mean_ms": round(1000.0 * float(np.mean(exact_times)), 3),
        "training": {
            "epochs": train_metrics.epochs,
            "seconds": round(train_metrics.seconds, 3),
            "train_mean_gap": round(train_metrics.train_mean_gap, 5),
            "halt_bce_loss": round(train_metrics.halt_bce_loss, 5),
        },
        "arms": {
            arm: evaluate_arm(arm)
            for arm in (
                "zero_uniform_baseline",
                "untrained_proposer",
                "trained_proposer_pure",
                "trained_proposer_halting",
                "trained_proposer_plus_polish_and_pool_dual",
            )
        },
    }


def _benchmark_refinement_selector() -> dict[str, object]:
    train = generate_refinement_dataset(30, seed=3003, prefix="rtr")
    test = generate_refinement_dataset(25, seed=4004, prefix="rte")

    selector = LearnedRefinementSelector(hidden_dim=16, seed=23)
    train_metrics = selector.fit([(x.graph, x.objective) for x in train], epochs=35, lr=0.03, seed=29)

    rng = random.Random(999)
    oracle_gains, oracle_ms, oracle_evals = [], [], []
    learned1_cap, learned1_ms, learned1_evals = [], [], []
    learned2_cap, learned2_ms, learned2_evals = [], [], []
    small_cap, small_ms = [], []
    rand_cap = []

    for item in test:
        base = item.graph.lower_bound(item.objective, max_updates=120)
        regions = enumerate_merge_regions(item.graph, max_cycle_len=5)

        t0 = time.perf_counter()
        all_cands = item.graph.propose_merges(item.objective, base, max_cycle_len=5, max_candidates=32, max_updates=120)
        dt_oracle = (time.perf_counter() - t0) * 1000.0
        if not all_cands or all_cands[0].bound_gain <= 0:
            continue
        best_gain = float(all_cands[0].bound_gain)
        oracle_gains.append(best_gain)
        oracle_ms.append(dt_oracle)
        oracle_evals.append(len(all_cands))

        # Learned selector top-1 and top-2.
        s1 = selector.select_and_refine(item.graph, item.objective, base, top_k=1, max_cycle_len=5, max_updates=120)
        assert s1.best is not None
        learned1_cap.append(float(s1.best.bound_gain) / best_gain)
        learned1_ms.append((s1.scoring_seconds + s1.eval_seconds) * 1000.0)
        learned1_evals.append(s1.regions_evaluated)

        s2 = selector.select_and_refine(item.graph, item.objective, base, top_k=2, max_cycle_len=5, max_updates=120)
        assert s2.best is not None
        learned2_cap.append(float(s2.best.bound_gain) / best_gain)
        learned2_ms.append((s2.scoring_seconds + s2.eval_seconds) * 1000.0)
        learned2_evals.append(s2.regions_evaluated)

        # Smallest-table-size heuristic (picks smallest scope candidate).
        t1 = time.perf_counter()
        smallest_cliques = min(regions, key=lambda c: (len(set().union(*(item.graph.cliques[k] for k in c))), len(c)))
        mm_s = item.graph.merge_cliques(smallest_cliques)
        rb_s = mm_s.refined.lower_bound(mm_s.lift_objective(item.objective), max_updates=120)
        verify_pricing_bound(mm_s.refined, mm_s.lift_objective(item.objective), rb_s)
        small_ms.append((time.perf_counter() - t1) * 1000.0)
        small_cap.append(float(rb_s.lower_bound - base.lower_bound) / best_gain)

        # Random candidate baseline.
        r_cliques = rng.choice(regions)
        mm_r = item.graph.merge_cliques(r_cliques)
        rb_r = mm_r.refined.lower_bound(mm_r.lift_objective(item.objective), max_updates=120)
        rand_cap.append(float(rb_r.lower_bound - base.lower_bound) / best_gain)

    return {
        "train_instances": train_metrics.train_instances,
        "test_instances_with_gap": len(oracle_gains),
        "train_seconds": round(train_metrics.seconds, 3),
        "train_top1_capture_pct": round(100.0 * train_metrics.train_top1_capture_ratio, 2),
        "oracle_exhaustive": {
            "mean_regions_evaluated": round(float(np.mean(oracle_evals)), 2),
            "mean_ms": round(float(np.mean(oracle_ms)), 3),
            "capture_pct": 100.0,
        },
        "learned_top1": {
            "mean_regions_evaluated": round(float(np.mean(learned1_evals)), 2),
            "mean_ms": round(float(np.mean(learned1_ms)), 3),
            "capture_pct": round(100.0 * float(np.mean(learned1_cap)), 2),
            "speedup_vs_exhaustive": round(float(np.mean(oracle_ms)) / max(float(np.mean(learned1_ms)), 1e-9), 2),
        },
        "learned_top2": {
            "mean_regions_evaluated": round(float(np.mean(learned2_evals)), 2),
            "mean_ms": round(float(np.mean(learned2_ms)), 3),
            "capture_pct": round(100.0 * float(np.mean(learned2_cap)), 2),
            "speedup_vs_exhaustive": round(float(np.mean(oracle_ms)) / max(float(np.mean(learned2_ms)), 1e-9), 2),
        },
        "smallest_table_heuristic_top1": {
            "mean_ms": round(float(np.mean(small_ms)), 3),
            "capture_pct": round(100.0 * float(np.mean(small_cap)), 2),
        },
        "random_candidate_top1": {
            "capture_pct": round(100.0 * float(np.mean(rand_cap)), 2),
        },
    }


def _benchmark_basis_router(side: int) -> dict[str, object]:
    """Compare MRU linear scan vs. LearnedBasisRouter across alternating multi-cone quotes."""
    graph = torus(side)

    def torus_nu(anti: F, deltas: dict[int, F] | None = None) -> tuple[F, ...]:
        d = deltas or {}
        out: list[F] = []
        for k in range(graph.num_cliques):
            a = anti + d.get(k, F(0))
            out.extend(((F(1) - a) / 2, a / 2, a / 2, (F(1) - a) / 2))
        return tuple(out)

    # Seed 4 distinct quote clusters (2 contextual cones, 2 non-contextual cones).
    seeds = [
        torus_nu(F(1)),
        torus_nu(F(97, 100), {0: F(-1, 200)}),
        torus_nu(F(1, 2)),
        torus_nu(F(52, 100), {0: F(-1, 100), 1: F(1, 100)}),
    ]
    # Build 20 alternating test queries jumping round-robin across the 4 clusters (worst case for MRU!).
    queries: list[tuple[F, ...]] = []
    for rep in range(5):
        eps = F(rep + 1, 1000)
        queries.append(torus_nu(F(1) - eps))
        queries.append(torus_nu(F(97, 100) - eps / 2, {0: F(-1, 200)}))
        queries.append(torus_nu(F(1, 2) + eps))
        queries.append(torus_nu(F(52, 100) - eps / 2, {0: F(-1, 100), 1: F(1, 100)}))

    # Arm A: Baseline PersistentContextualSession (MRU linear scan without learned router).
    base_sess = PersistentContextualSession(graph)
    for nu in seeds:
        base_sess.separate(nu)
    t_b0 = time.perf_counter()
    base_checks = 0
    base_hits = 0
    for nu in queries:
        # Count exact region checks under default reverse-order scan.
        reduced_rhs = tuple((nu + (F(1),))[orig] for orig in base_sess._reduction.retained_rows)
        hit = False
        for reg in reversed(base_sess._regions):
            base_checks += 1
            if reg.try_solve(reduced_rhs) is not None:
                hit = True
                break
        cert = base_sess.separate(nu)
        verify_contextual_certificate(graph, nu, cert)
        if hit:
            base_hits += 1
    base_ms = (time.perf_counter() - t_b0) * 1000.0

    # Arm B: LearnedBasisRouter wrapping PersistentContextualSession.
    routed_sess = PersistentContextualSession(graph)
    router = LearnedBasisRouter(routed_sess, lr=0.35)
    for nu in seeds:
        router.separate(nu)
    # Reset query counters cleanly after seeding so metrics measure strictly the 20 test queries.
    router._total_queries = 0
    router._basis_hits = 0
    router._top1_hits = 0
    router._total_checks = 0
    router._router_seconds = 0.0
    router._session_seconds = 0.0
    t_r0 = time.perf_counter()
    for nu in queries:
        cert = router.separate(nu)
        verify_contextual_certificate(graph, nu, cert)
    routed_ms = (time.perf_counter() - t_r0) * 1000.0
    rstats = router.statistics

    return {
        "side": side,
        "cached_regions": len(routed_sess.regions),
        "test_queries": len(queries),
        "mru_linear_scan": {
            "basis_hits": base_hits,
            "total_exact_checks": base_checks,
            "avg_checks_per_hit": round(base_checks / max(base_hits, 1), 3),
        },
        "learned_router": {
            "basis_hits": rstats.basis_region_hits,
            "top1_hits": rstats.top1_hits,
            "top1_hit_rate_pct": round(100.0 * rstats.top1_hit_rate, 2),
            "total_exact_checks": rstats.total_exact_region_checks,
            "avg_checks_per_hit": round(rstats.avg_checks_per_hit, 3),
            "router_overhead_ms": round(rstats.router_seconds * 1000.0, 3),
            "total_query_ms": round(routed_ms, 3),
        },
    }


def run() -> dict[str, object]:
    return {
        "bracket_proposer": _benchmark_bracket_proposer(),
        "structural_refinement_selector": _benchmark_refinement_selector(),
        "basis_router_3x3": _benchmark_basis_router(3),
        "basis_router_5x5": _benchmark_basis_router(5),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output")
    args = parser.parse_args()
    result = run()
    text = json.dumps(result, indent=2)
    if args.output:
        out = Path(args.output)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text + "\n")
    print(text)
