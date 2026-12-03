"""Streaming quote-update, clique-merge refinement, and dual-upper pruning benchmark.

Measures three Wave 2A capabilities on exact rational instances:
1. ``PersistentContextualSession`` vs. cold ``separate`` across streaming quote
   updates on 3x3 and 5x5 odd square tori (basis-region hits in 0 oracle / 0 LP
   calls, retained world-pool warm starts, and 0-LP structural Farkas rays).
2. Frustrated odd-cycle clique-merge refinement (``propose_merges`` / ``merge_cliques``)
   closing the pairwise local-polytope integrality gap to zero.
3. Zero-oracle sparse ``DualUpperCertificate`` / ``PrimalDualBracket`` no-arbitrage
   pruning vs. full ``solve_clash``.

Run from the repository root with ``python -m benchmarks.streaming_quotes``.
"""

from __future__ import annotations

import argparse
from fractions import Fraction as F
import json
from pathlib import Path
import time

from benchmarks.graph_pricing import torus
from semarb.core.clash_duality import (
    ClashMarket, Instrument, OrderBookLadder, PriceLevel,
    bracket_portfolio, build_dual_upper_certificate, solve_clash,
    verify_dual_upper_certificate, verify_primal_dual_bracket,
)
from semarb.core.contextual_sep import (
    ContextualRegime, PersistentContextualSession, separate, verify_certificate,
)
from semarb.core.epistemic import PayoffInterval
from semarb.core.factor_graph import SemanticFactorGraph, verify_pricing_bound


def _edge_perturbed_torus_prices(
    graph: SemanticFactorGraph,
    anti_weight: F,
    per_edge_deltas: dict[int, F] | None = None,
) -> tuple[F, ...]:
    """Build locally consistent binary-edge prices on a torus with anti-correlation weight ``anti_weight``.

    Each edge ``k`` has marginal ``((1-a)/2, a/2, a/2, (1-a)/2)`` so every vertex
    marginal equals ``(1/2, 1/2)`` and all structural identities ``R b = 0`` hold.
    """
    deltas = per_edge_deltas or {}
    out: list[F] = []
    for k in range(graph.num_cliques):
        a = anti_weight + deltas.get(k, F(0))
        same = (F(1) - a) / 2
        diff = a / 2
        out.extend((same, diff, diff, same))
    return tuple(out)


def _benchmark_torus_stream(side: int, *, run_cold_every_step: bool) -> dict[str, object]:
    graph = torus(side)
    # Build a 12-quote realistic stream:
    # 0: initial cold contextual quote (anti = 1)
    # 1..5: small contextual perturbations inside/near the same basis cone
    # 6: non-contextual quote (anti = 1/2 -> product measure, N = 0)
    # 7..9: small perturbations inside the non-contextual cone (all N = 0)
    # 10: return to contextual region (cache hit on initial contextual basis!)
    # 11: structural identity violation (R b != 0 -> instant Farkas ray)
    stream: list[tuple[str, tuple[F, ...]]] = [
        ("cold_contextual", _edge_perturbed_torus_prices(graph, F(1))),
        ("ctx_perturb_1", _edge_perturbed_torus_prices(graph, F(99, 100))),
        ("ctx_perturb_2", _edge_perturbed_torus_prices(graph, F(98, 100))),
        ("ctx_perturb_3", _edge_perturbed_torus_prices(graph, F(97, 100), {0: F(-1, 200)})),
        ("ctx_perturb_4", _edge_perturbed_torus_prices(graph, F(96, 100), {1: F(-1, 200), 2: F(1, 200)})),
        ("ctx_perturb_5", _edge_perturbed_torus_prices(graph, F(95, 100))),
        ("non_ctx_seed", _edge_perturbed_torus_prices(graph, F(1, 2))),
        ("non_ctx_perturb_1", _edge_perturbed_torus_prices(graph, F(51, 100))),
        ("non_ctx_perturb_2", _edge_perturbed_torus_prices(graph, F(49, 100))),
        ("non_ctx_perturb_3", _edge_perturbed_torus_prices(graph, F(52, 100), {0: F(-1, 100)})),
        ("ctx_revisit", _edge_perturbed_torus_prices(graph, F(99, 100), {0: F(-1, 500)})),
        ("structural_farkas", (F(1, 4),) * 3 + (F(1, 2),) + _edge_perturbed_torus_prices(graph, F(1))[4:]),
    ]

    session = PersistentContextualSession(graph)
    step_records: list[dict[str, object]] = []
    session_total = 0.0
    cold_total = 0.0
    cold_steps_measured = 0

    for label, nu in stream:
        t0 = time.perf_counter()
        cert = session.separate(nu)
        dt = time.perf_counter() - t0
        session_total += dt
        verify_certificate(graph, nu, cert)

        cold_dt: float | None = None
        if run_cold_every_step or label in ("cold_contextual", "non_ctx_seed", "structural_farkas"):
            c0 = time.perf_counter()
            cold_cert = separate(graph, nu)
            cold_dt = time.perf_counter() - c0
            cold_total += cold_dt
            cold_steps_measured += 1
            assert cold_cert.regime == cert.regime
            assert cold_cert.negativity == cert.negativity

        step_records.append({
            "label": label,
            "regime": cert.regime.value,
            "negativity": "inf" if cert.regime is ContextualRegime.AFFINELY_CONTEXTUAL else str(cert.negativity),
            "session_seconds": round(dt, 6),
            "cold_seconds": None if cold_dt is None else round(cold_dt, 6),
            "oracle_calls": cert.telemetry.oracle_calls,
            "master_solves": cert.telemetry.master_solves,
            "route": cert.telemetry.lp_routes[0] if cert.telemetry.lp_routes else "direct",
        })

    stats = session.statistics
    hit_times = [r["session_seconds"] for r in step_records if str(r["route"]).startswith("cached-basis-region")]
    return {
        "side": side,
        "variables": side * side,
        "cliques": graph.num_cliques,
        "stream_length": len(stream),
        "session_total_seconds": round(session_total, 6),
        "cold_measured_seconds": round(cold_total, 6),
        "cold_steps_measured": cold_steps_measured,
        "basis_region_hits": stats.basis_region_hits,
        "structural_farkas_hits": stats.structural_farkas_hits,
        "warm_cg_solves": stats.warm_cg_solves,
        "cached_regions": stats.cached_regions,
        "retained_worlds": stats.retained_worlds,
        "mean_basis_hit_ms": round(1000.0 * sum(hit_times) / len(hit_times), 4) if hit_times else None,
        "steps": step_records,
    }


def _benchmark_cycle_merge() -> list[dict[str, object]]:
    results = []
    for length in (3, 5):
        cliques = tuple((i, (i + 1) % length) for i in range(length))
        graph = SemanticFactorGraph.with_full_tables((2,) * length, cliques)
        # Anti-ferromagnetic odd cycle: min payoff over all worlds is 1, pairwise lower bound is 0!
        psi = (F(1), F(0), F(0), F(1)) * length
        base = graph.lower_bound(psi, max_updates=200)
        verify_pricing_bound(graph, psi, base)
        exact = graph.oracle().minimize(psi).value
        t0 = time.perf_counter()
        candidates = graph.propose_merges(psi, base, max_cycle_len=length, max_updates=200)
        dt = time.perf_counter() - t0
        best = candidates[0]
        verify_pricing_bound(best.merged_map.refined, best.merged_map.lift_objective(psi), best.refined_bound)
        results.append({
            "cycle_length": length,
            "exact_minimum": str(exact),
            "pairwise_lower_bound": str(base.lower_bound),
            "refined_lower_bound": str(best.refined_bound.lower_bound),
            "bound_gain": str(best.bound_gain),
            "merged_cliques": list(best.cliques),
            "merged_table_size": best.merged_table_size,
            "seconds": round(dt, 6),
        })
    return results


def _benchmark_dual_upper_pruning() -> dict[str, object]:
    """Compare zero-oracle DualUpperCertificate no-arb pruning vs. full solve_clash on a 5x5 torus."""
    graph = torus(5)
    # 10 binary edge-equality instruments quoted inside their fair no-arbitrage spread [0.45, 0.55].
    instruments = tuple(
        Instrument(
            f"e{k}",
            k,
            (PayoffInterval(1, 1), PayoffInterval(0, 0), PayoffInterval(0, 0), PayoffInterval(1, 1)),
            OrderBookLadder(
                asks=(PriceLevel(F(55, 100), 10),),
                bids=(PriceLevel(F(45, 100), 10),),
            ),
        )
        for k in range(10)
    )
    market = ClashMarket(graph, instruments)
    # Small deterministic pool of 16 globally admissible worlds spanning fair ~0.5 edge agreement.
    import random
    rng = random.Random(2026)
    pool = tuple(tuple(rng.randrange(2) for _ in range(25)) for _ in range(16))
    all_zero = (0,) * 25

    t0 = time.perf_counter()
    upper = build_dual_upper_certificate(market, pool)
    verify_dual_upper_certificate(market, upper)
    bracket = bracket_portfolio(market, (F(0),) * 10, upper_worlds=pool, max_updates=10)
    verify_primal_dual_bracket(market, bracket)
    prune_dt = time.perf_counter() - t0

    t1 = time.perf_counter()
    full_cert = solve_clash(market, initial_worlds=(all_zero,))
    full_dt = time.perf_counter() - t1

    assert upper.upper_bound == full_cert.surplus == F(0)
    assert bracket.decision() == "pruned"
    return {
        "variables": 25,
        "instruments": 10,
        "pool_size": len(pool),
        "upper_bound": str(upper.upper_bound),
        "bracket_decision": bracket.decision(),
        "zero_oracle_prune_ms": round(prune_dt * 1000.0, 4),
        "full_solve_clash_ms": round(full_dt * 1000.0, 4),
        "speedup": round(full_dt / max(prune_dt, 1e-9), 2),
        "full_oracle_calls": full_cert.telemetry.oracle_calls,
    }


def run() -> dict[str, object]:
    return {
        "torus_3x3_stream": _benchmark_torus_stream(3, run_cold_every_step=True),
        "torus_5x5_stream": _benchmark_torus_stream(5, run_cold_every_step=False),
        "odd_cycle_clique_merges": _benchmark_cycle_merge(),
        "dual_upper_pruning_5x5": _benchmark_dual_upper_pruning(),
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
