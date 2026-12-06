from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import random

import pytest

from semarb.core.epistemic import FactualContradiction
from semarb.core.factor_graph import SemanticFactorGraph, verify_pricing_bound


def worlds(graph):
    return [
        w for w in product(*(range(n) for n in graph.alphabet_sizes))
        if all(tuple(w[v] for v in c) in t for c, t in zip(graph.cliques, graph.tables))
    ]


def test_global_membership_and_immutable_pricing_ownership():
    graph = SemanticFactorGraph((2,), ((0,), (0,)), (((0,), (1,)), ((1,),)))
    assert not graph.contains((0,))
    assert graph.contains((1,))
    assert not graph.contains((True,))
    assert not graph.contains((1.0,))
    with pytest.raises(ValueError):
        graph.column((0,))
    oracle = graph.oracle()
    assert graph.oracle() is oracle
    assert graph.fresh_oracle() is not oracle
    with pytest.raises(AttributeError):
        oracle.graph = SemanticFactorGraph.with_full_tables((2,), ((0,),))
    with pytest.raises(TypeError):
        graph._row_index[0][(2,)] = 2
    restricted = SemanticFactorGraph.with_full_tables((2,), ((0,),)).restrict(0, lambda r: r[0] == 1)
    assert restricted.oracle().any_world() == (1,)


@pytest.mark.parametrize('bad', [True, 1.0])
def test_invalid_symbols_cannot_disappear_during_deduplication(bad):
    with pytest.raises(ValueError):
        SemanticFactorGraph((2,), ((0,),), (((1,), (bad,)),))


def test_pricing_and_relaxation_against_exhaustive_worlds():
    rng = random.Random(7121)
    for _ in range(18):
        cliques = ((0, 1), (1, 2), (0, 2), (2, 3))
        tables = tuple(tuple(r for r in product(range(2), repeat=2) if r == (0, 0) or rng.randrange(3)) for _ in cliques)
        graph = SemanticFactorGraph((2,) * 4, cliques, tables)
        objective = tuple(F(rng.randrange(-20, 21), rng.randrange(1, 8)) for _ in range(graph.num_states))
        costs = [sum((objective[graph.state_index(k, tuple(w[v] for v in c))] for k, c in enumerate(cliques)), F(0)) for w in worlds(graph)]
        exact = min(costs)
        assert graph.oracle().minimize(objective).value == exact
        assert graph.oracle().maximize(objective).value == max(costs)
        previous = graph.lower_bound(objective, max_updates=0)
        verify_pricing_bound(graph, objective, previous)
        for budget in (1, 4, 20):
            bound = graph.lower_bound(objective, max_updates=budget)
            assert previous.lower_bound <= bound.lower_bound <= exact
            assert bound.updates <= budget
            verify_pricing_bound(graph, objective, bound)
            previous = bound
        with pytest.raises(ValueError):
            verify_pricing_bound(graph, objective, replace(previous, lower_bound=previous.lower_bound + 1))


def test_empty_global_world_set_is_not_reported_as_a_model():
    graph = SemanticFactorGraph((2,) * 3, ((0, 1), (1, 2), (0, 2)), (((0, 1), (1, 0)),) * 3)
    assert worlds(graph) == []
    assert graph.oracle().any_world() is None
    with pytest.raises(FactualContradiction):
        graph.oracle().minimize((F(0),) * graph.num_states)


def test_bound_works_without_any_global_solver(monkeypatch):
    graph = SemanticFactorGraph.with_full_tables((2,) * 3, ((0, 1), (1, 2)))
    monkeypatch.setattr(type(graph), 'oracle', lambda self: pytest.fail('bound called global solver'))
    bound = graph.lower_bound(tuple(F(i % 3) for i in range(graph.num_states)), max_updates=8)
    verify_pricing_bound(graph, bound.objective, bound)
    assert bound.lower_bound == min(
        sum((bound.objective[i] for i in graph.column(w)), F(0)) for w in worlds(graph)
    )
