"""Deterministic train/val/test generators for Wave 2B primal-dual and refinement learning.

Generates diverse combinatorial ``ClashMarket`` instances (both arbitrage and true
no-arbitrage markets, spanning chains, cycles, and multi-clique graphs with normative
dispute bands and multi-level order books) as well as multi-cycle factor graphs with
local-polytope integrality gaps for training structural-refinement selectors.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
import random

from semarb.core.clash_duality import (
    ClashMarket,
    Instrument,
    OrderBookLadder,
    PriceLevel,
    PrimalDualBracket,
)
from semarb.core.epistemic import PayoffInterval
from semarb.core.factor_graph import SemanticFactorGraph, World


@dataclass(frozen=True, slots=True)
class BracketInstance:
    """One combinatorial clash-market problem with an explicit admissible candidate world pool."""

    instance_id: str
    market: ClashMarket
    candidate_worlds: tuple[World, ...]
    has_planted_arbitrage: bool


@dataclass(frozen=True, slots=True)
class RefinementInstance:
    """One cyclic factor-graph pricing problem where local-polytope refinement can close a gap."""

    instance_id: str
    graph: SemanticFactorGraph
    objective: tuple[F, ...]


def recorded_bracket_instance(record: dict) -> tuple[ClashMarket, tuple[World, ...]]:
    """Restore a training instance from a jointly priced, versioned scope."""
    rows = record["worlds"]
    graph = SemanticFactorGraph((len(rows),), ((0,),), (tuple((i,) for i in range(len(rows))),))
    instruments = []
    for contract in record["contracts"]:
        if not contract["executable"]:
            continue
        book = contract["book"]
        lower, upper = contract["payoffs"]
        instruments.append(Instrument(
            contract["key"], 0, tuple(PayoffInterval(F(lo), F(hi)) for lo, hi in zip(lower, upper, strict=True)),
            OrderBookLadder(
                asks=tuple(PriceLevel(F(p), F(q)) for p, q in book["asks"]),
                bids=tuple(PriceLevel(F(p), F(q)) for p, q in book["bids"]),
            ),
        ))
    if not instruments:
        raise ValueError("A priced training example requires an executable scope")
    bounds = record["bracket"]
    if not bounds:
        raise ValueError("A priced training example requires verified bounds")
    return ClashMarket(graph, tuple(instruments)), tuple((i,) for i in range(len(rows)))


def recorded_bracket_label(bracket: PrimalDualBracket) -> dict:
    """Retain the primal and dual witnesses with exact rational values."""
    return {
        "lower_bound": str(bracket.lower_bound),
        "upper_bound": str(bracket.upper_bound),
        "portfolio": tuple(str(q) for q in bracket.primal.portfolio),
        "fills": tuple(tuple(tuple(str(q) for q in side) for side in legs) for legs in bracket.primal.fills),
        "execution_cost": str(bracket.primal.execution_cost),
        "payoff_lower_bound": str(bracket.primal.payoff_lower_bound),
        "feasible_world": bracket.primal.feasible_world,
        "fair_price": tuple(str(v) for v in bracket.dual.fair_price),
        "mixture": tuple((world, str(weight)) for world, weight in bracket.dual.measure),
        "cash_completions": tuple((world, tuple(str(y) for y in ys)) for world, ys in bracket.dual.realizations),
    }


def _sample_admissible_worlds(
    graph: SemanticFactorGraph,
    rng: random.Random,
    target_count: int,
) -> tuple[World, ...]:
    """Generate a diverse pool of globally admissible worlds without enumerating Omega."""
    n_vars = len(graph.alphabet_sizes)
    worlds: list[World] = []
    seen: set[World] = set()
    # Always include deterministic structured corners if admissible.
    structured = [
        (0,) * n_vars,
        tuple(s - 1 for s in graph.alphabet_sizes),
        tuple(i % s for i, s in enumerate(graph.alphabet_sizes)),
        tuple((i + 1) % s for i, s in enumerate(graph.alphabet_sizes)),
    ]
    for w in structured:
        if graph.contains(w) and w not in seen:
            seen.add(w)
            worlds.append(w)
    # Random sampling for full/dense tables, backed by oracle world_through if needed.
    attempts = 0
    while len(worlds) < target_count and attempts < target_count * 12:
        attempts += 1
        w = tuple(rng.randrange(s) for s in graph.alphabet_sizes)
        if graph.contains(w) and w not in seen:
            seen.add(w)
            worlds.append(w)
    if len(worlds) < min(target_count, 4):
        oracle = graph.oracle()
        for state in range(graph.num_states):
            if len(worlds) >= target_count:
                break
            w = oracle.world_through(state)
            if w is not None and w not in seen:
                seen.add(w)
                worlds.append(w)
    return tuple(worlds)


def _random_graph(rng: random.Random, n_vars: int, cyclic: bool) -> SemanticFactorGraph:
    """Build a binary factor graph: either a chain/tree or a cyclic multi-edge graph."""
    cliques: list[tuple[int, ...]] = [(i, i + 1) for i in range(n_vars - 1)]
    if cyclic and n_vars >= 3:
        # Close outer cycle plus 1-2 chords for non-trivial cyclic structure.
        cliques.append((0, n_vars - 1))
        if n_vars >= 5:
            cliques.append((0, 2))
            if rng.random() < 0.5:
                cliques.append((2, n_vars - 1))
    cliques_t = tuple(sorted({tuple(sorted(c)) for c in cliques}))
    return SemanticFactorGraph.with_full_tables((2,) * n_vars, cliques_t)


def generate_clash_bracket_dataset(
    n_instances: int,
    *,
    seed: int,
    n_vars_range: tuple[int, int] = (4, 6),
    arb_fraction: float = 0.5,
    pool_size: int = 16,
    prefix: str = "inst",
) -> tuple[BracketInstance, ...]:
    """Generate a balanced mix of true no-arbitrage and arbitrage ``ClashMarket`` instances.

    - No-arbitrage instances start from a hidden simplex mixture ``p* in P_N`` over
      admissible worlds and quote non-crossed two-level ladders bracketing ``p*``.
    - Arbitrage instances start from a fair price ``p* in P_N`` and misprice 1-3
      correlated instruments (shifting bid/ask outside the normative credal hull,
      including dispute-band clash facet violations).
    """
    rng = random.Random(seed)
    instances: list[BracketInstance] = []
    for idx in range(n_instances):
        n_vars = rng.randint(n_vars_range[0], n_vars_range[1])
        cyclic = (idx % 2 == 1)
        graph = _random_graph(rng, n_vars, cyclic=cyclic)
        # Build one instrument per clique (plus occasionally a second venue on clique 0 with dispute band).
        n_cliques = graph.num_cliques
        raw_payoffs: list[tuple[int, tuple[PayoffInterval, ...]]] = []
        for k in range(n_cliques):
            pattern = rng.randrange(4)
            # Binary clique table rows are (0,0), (0,1), (1,0), (1,1).
            if pattern == 0:
                # Equality claim with optional dispute on (1,1).
                d_lo = F(rng.randint(3, 6), 10)
                d_hi = d_lo + F(rng.randint(1, 3), 10)
                dispute = PayoffInterval(d_lo, min(d_hi, F(1))) if rng.random() < 0.35 else PayoffInterval(1, 1)
                pay = (PayoffInterval(1, 1), PayoffInterval(0, 0), PayoffInterval(0, 0), dispute)
            elif pattern == 1:
                # XOR / anti-correlation claim.
                pay = (PayoffInterval(0, 0), PayoffInterval(1, 1), PayoffInterval(1, 1), PayoffInterval(0, 0))
            elif pattern == 2:
                # Implication / conjunction claim with dispute band on (0,1).
                d_lo = F(rng.randint(2, 5), 10)
                d_hi = d_lo + F(rng.randint(1, 3), 10)
                pay = (PayoffInterval(0, 0), PayoffInterval(d_lo, min(d_hi, F(1))), PayoffInterval(0, 0), PayoffInterval(1, 1))
            else:
                # First-variable indicator with optional dispute on (1,0).
                pay = (PayoffInterval(0, 0), PayoffInterval(0, 0), PayoffInterval(1, 1), PayoffInterval(1, 1))
            raw_payoffs.append((k, pay))
        # Add a second venue on clique 0 to create direct cross-venue normative clash structure.
        d_lo = F(rng.randint(4, 6), 10)
        d_hi = min(d_lo + F(rng.randint(1, 3), 10), F(95, 100))
        clash_pay = tuple(
            PayoffInterval(d_lo, d_hi) if p.lo == 1 and p.hi == 1 else p
            for p in raw_payoffs[0][1]
        )
        raw_payoffs.append((0, clash_pay))

        # Sample a diverse pool of globally admissible worlds.
        pool = _sample_admissible_worlds(graph, rng, target_count=pool_size)
        # Pick a true reference measure over a subset of pool worlds to anchor fair prices in P_N.
        support_k = min(len(pool), rng.randint(4, 8))
        sup_worlds = rng.sample(pool, support_k)
        raw_w = [rng.randint(1, 6) for _ in range(support_k)]
        tot_w = sum(raw_w)
        weights = [F(w, tot_w) for w in raw_w]

        fair_prices: list[F] = []
        for k, pay_tbl in raw_payoffs:
            lo_exp = F(0)
            hi_exp = F(0)
            for w_world, mass in zip(sup_worlds, weights):
                row = graph.project(w_world, k)
                local_idx = graph.state_index(k, row) - graph.state_range(k)[0]
                iv = pay_tbl[local_idx]
                lo_exp += mass * iv.lo
                hi_exp += mass * iv.hi
            # Pick a point inside [lo_exp, hi_exp].
            alpha = F(rng.randint(2, 8), 10)
            fair_prices.append(lo_exp + alpha * (hi_exp - lo_exp))

        planted_arb = rng.random() < arb_fraction
        mispriced_legs: set[int] = set()
        if planted_arb:
            # Misprice 1-2 instruments to create real executable combinatorial/clash arbitrage.
            n_shock = rng.randint(1, min(2, len(raw_payoffs)))
            mispriced_legs = set(rng.sample(range(len(raw_payoffs)), n_shock))

        instruments: list[Instrument] = []
        for leg_idx, (k, pay_tbl) in enumerate(raw_payoffs):
            p_fair = fair_prices[leg_idx]
            half_spread = F(rng.randint(2, 5), 100)
            ask1 = min(F(99, 100), p_fair + half_spread)
            bid1 = max(F(1, 100), p_fair - half_spread)
            if leg_idx in mispriced_legs:
                # Shift the entire ladder substantially below or above fair value.
                shift = F(rng.randint(14, 28), 100)
                if rng.random() < 0.5:
                    # Cheap ask (buy opportunity).
                    ask1 = max(F(2, 100), p_fair - shift)
                    bid1 = max(F(1, 100), ask1 - F(3, 100))
                else:
                    # Rich bid (sell opportunity).
                    bid1 = min(F(98, 100), p_fair + shift)
                    ask1 = min(F(99, 100), bid1 + F(3, 100))
            if bid1 > ask1:
                mid = (bid1 + ask1) / 2
                bid1, ask1 = mid, mid
            ask2 = min(F(1), ask1 + F(4, 100))
            bid2 = max(F(0), bid1 - F(4, 100))
            q1 = F(rng.randint(2, 6))
            q2 = F(rng.randint(2, 6))
            asks = (PriceLevel(ask1, q1), PriceLevel(ask2, q2)) if ask2 > ask1 else (PriceLevel(ask1, q1 + q2),)
            bids = (PriceLevel(bid1, q1), PriceLevel(bid2, q2)) if bid2 < bid1 else (PriceLevel(bid1, q1 + q2),)
            instruments.append(Instrument(f"leg_{leg_idx}", k, pay_tbl, OrderBookLadder(asks=asks, bids=bids)))

        market = ClashMarket(graph, tuple(instruments))
        instances.append(BracketInstance(
            instance_id=f"{prefix}_{idx:04d}",
            market=market,
            candidate_worlds=pool,
            has_planted_arbitrage=planted_arb,
        ))
    return tuple(instances)


def generate_refinement_dataset(
    n_instances: int,
    *,
    seed: int,
    prefix: str = "ref",
) -> tuple[RefinementInstance, ...]:
    """Generate multi-cycle graphs where only a subset of cycles are frustrated.

    Each graph has 6-8 binary variables containing multiple overlapping triangles
    and 4/5-cycles; 1-2 randomly chosen odd cycles carry frustrated anti-ferromagnetic
    potentials while other cycles carry consistent ferromagnetic potentials. This
    gives a realistic structural-refinement selection benchmark where blind merging
    wastes work on unfrustrated cycles while a learned selector targets frustrated ones.
    """
    rng = random.Random(seed)
    instances: list[RefinementInstance] = []
    for idx in range(n_instances):
        n_vars = rng.randint(6, 8)
        # Build a ring plus 3-4 chords creating several overlapping 3-cycles and 4-cycles.
        edges: set[tuple[int, int]] = {tuple(sorted((i, (i + 1) % n_vars))) for i in range(n_vars)}
        chords = [
            (0, 2),
            (2, 4),
            (0, 3),
            (3, 5),
        ]
        if n_vars >= 7:
            chords.append((4, 6))
        if n_vars >= 8:
            chords.append((5, 7))
        for u, v in chords:
            if u < n_vars and v < n_vars:
                edges.add(tuple(sorted((u, v))))
        cliques = tuple(sorted(edges))
        graph = SemanticFactorGraph.with_full_tables((2,) * n_vars, cliques)

        # Pick 1 frustrated triangle (a, b, c) present in cliques, and assign anti-ferromagnetic
        # cost (1, 0, 0, 1) * weight on its 3 edges; assign ferromagnetic/mild costs elsewhere.
        edge_set = set(cliques)
        triangles: list[tuple[tuple[int, int], tuple[int, int], tuple[int, int]]] = []
        for a in range(n_vars):
            for b in range(a + 1, n_vars):
                if (a, b) not in edge_set:
                    continue
                for c in range(b + 1, n_vars):
                    if (a, c) in edge_set and (b, c) in edge_set:
                        triangles.append(((a, b), (b, c), (a, c)))
        frustrated_edges: set[tuple[int, int]] = set()
        if triangles:
            chosen_tri = rng.choice(triangles)
            frustrated_edges.update(chosen_tri)

        psi: list[F] = []
        for edge in cliques:
            w = F(rng.randint(2, 6), 2)
            if edge in frustrated_edges:
                # Anti-ferromagnetic frustrated cycle edge: prefers (0,1) and (1,0).
                psi.extend((w, F(0), F(0), w))
            else:
                # Ferromagnetic / unfrustrated edge with mild random asymmetry.
                bias = F(rng.randint(0, 2), 4)
                psi.extend((F(0), w, w, bias))
        instances.append(RefinementInstance(
            instance_id=f"{prefix}_{idx:04d}",
            graph=graph,
            objective=tuple(psi),
        ))
    return tuple(instances)
