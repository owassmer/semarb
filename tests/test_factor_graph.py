"""Factor graphs: the operators P and P^T, fact collapse, and the pricing oracle against enumeration."""

from __future__ import annotations

import random
from fractions import Fraction as Fr

import pytest

from semarb.core.epistemic import FactualContradiction
from semarb.core.factor_graph import CliqueAdditiveOracle, SemanticFactorGraph

from .reference import enumerate_worlds, random_graph


def test_oracle_matches_enumeration_on_random_graphs():
    rng = random.Random(3)
    priced = empty = 0
    for _ in range(120):
        graph = random_graph(rng)
        worlds = enumerate_worlds(graph)
        oracle = CliqueAdditiveOracle(graph)
        if not worlds:
            assert oracle.any_world() is None
            with pytest.raises(FactualContradiction):
                oracle.minimize([Fr(0)] * graph.num_states)
            empty += 1
            continue
        assert oracle.any_world() in worlds
        for state in range(graph.num_states):
            through = oracle.world_through(state)
            hits = [w for w in worlds if state in graph.column(w)]
            assert (through is None) == (not hits)
            assert through is None or through in hits
        for _ in range(3):
            psi = [Fr(rng.randint(-9, 9), rng.randint(1, 7)) for _ in range(graph.num_states)]
            values = [oracle.value(psi, w) for w in worlds]
            low, high = oracle.minimize(psi), oracle.maximize(psi)
            assert low.value == min(values) and high.value == max(values)
            assert graph.contains(low.world) and oracle.value(psi, low.world) == low.value
            assert graph.contains(high.world) and oracle.value(psi, high.world) == high.value
            priced += 1
    assert priced > 200 and empty > 0


def test_marginalization_and_settlement_are_adjoint_and_normalize():
    rng = random.Random(11)
    checked = 0
    for _ in range(60):
        graph = random_graph(rng)
        worlds = enumerate_worlds(graph)
        if not worlds:
            continue
        measure = {w: Fr(rng.randint(-5, 5), rng.randint(1, 6)) for w in rng.sample(worlds, min(len(worlds), 6))}
        portfolio = [Fr(rng.randint(-5, 5), rng.randint(1, 6)) for _ in range(graph.num_states)]
        marginals = graph.marginalize(measure)
        # <P mu, u> == <mu, P^T u>
        left = sum(m * u for m, u in zip(marginals, portfolio))
        right = sum(mass * graph.settle(portfolio, w) for w, mass in measure.items())
        assert left == right
        # Lemma 9.1(1): every clique's marginal carries the total mass.
        total = sum(measure.values())
        for k in range(graph.num_cliques):
            assert sum(marginals[i] for i in graph.state_range(k)) == total
        checked += 1
    assert checked > 30


def test_restriction_only_removes_worlds_and_an_empty_table_is_k_fact():
    rng = random.Random(17)
    for _ in range(40):
        graph = random_graph(rng, keep=0.95)
        before = set(enumerate_worlds(graph))
        clique = rng.randrange(graph.num_cliques)
        banned = rng.choice(graph.tables[clique])
        if len(graph.tables[clique]) == 1:
            with pytest.raises(FactualContradiction):
                graph.restrict(clique, lambda row: row != banned)
            continue
        after = set(enumerate_worlds(graph.restrict(clique, lambda row: row != banned)))
        assert after <= before
        assert after == {w for w in before if graph.project(w, clique) != banned}


def test_structure_is_validated():
    with pytest.raises(ValueError):
        SemanticFactorGraph((2, 2), ((0,),), (((0,), (1,)),))  # variable 1 uncovered
    with pytest.raises(ValueError):
        SemanticFactorGraph((2,), ((0,),), (((2,),),))  # symbol out of range
    with pytest.raises(FactualContradiction):
        SemanticFactorGraph((2,), ((0,),), ((),))
    graph = SemanticFactorGraph.with_full_tables([2, 3], [(0, 1)])
    assert graph.num_states == 6 and len(enumerate_worlds(graph)) == 6
    with pytest.raises(ValueError):
        graph.column((0, 3))
