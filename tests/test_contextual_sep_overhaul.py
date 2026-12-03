from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import math

import pytest

from semarb.core.contextual_sep import (
    ContextualRegime, separate, verify_certificate,
    pairwise_relaxation_negativity, is_locally_consistent,
)
from semarb.core.factor_graph import SemanticFactorGraph


def test_coherent_marginals_have_probability_extensions():
    graph = SemanticFactorGraph.with_full_tables((2,) * 3, ((0, 1), (1, 2), (0, 2)))
    measure = {w: F(i + 1, 36) for i, w in enumerate(product(range(2), repeat=3))}
    prices = graph.marginalize(measure)
    result = separate(graph, prices, initial_worlds=((0, 0, 0),))
    assert result.regime is ContextualRegime.NON_CONTEXTUAL
    assert result.negativity == 0
    assert sum((m for _, m in result.extension_plus), F(0)) == 1
    verify_certificate(graph, prices, result)
    assert pairwise_relaxation_negativity(graph, prices) == 0


def test_cycle_contextuality_is_separated_globally():
    graph = SemanticFactorGraph.with_full_tables((2,) * 3, ((0, 1), (1, 2), (0, 2)))
    prices = (F(0), F(1, 2), F(1, 2), F(0)) * 3
    assert is_locally_consistent(graph, prices)
    assert pairwise_relaxation_negativity(graph, prices) == 0
    result = separate(graph, prices, initial_worlds=((0, 0, 0),))
    assert result.regime is ContextualRegime.PROBABILISTICALLY_CONTEXTUAL
    assert result.negativity == F(1, 2)
    assert result.bond_position == 0
    verify_certificate(graph, prices, result)
    with pytest.raises(ValueError):
        verify_certificate(graph, prices, replace(result, negativity=float(result.negativity)))


@pytest.mark.parametrize('prices', [(F(1), F(1)), (F(3, 10), F(3, 10)), (F(-1), F(1))])
def test_numeraire_detects_complete_set_mispricing(prices):
    graph = SemanticFactorGraph.with_full_tables((2,), ((0,),))
    result = separate(graph, prices)
    assert result.regime is ContextualRegime.AFFINELY_CONTEXTUAL
    assert result.negativity == math.inf
    assert result.payoff_min == result.payoff_max == 0
    assert result.price < 0
    verify_certificate(graph, prices, result)
    assert pairwise_relaxation_negativity(graph, prices) == math.inf


def test_bond_folds_into_the_clique_that_is_normalized():
    graph = SemanticFactorGraph.with_full_tables((2,), ((0,), (0,)))
    prices = (F(3, 5), F(3, 5), F(1, 2), F(1, 2))
    result = separate(graph, prices)
    assert result.regime is ContextualRegime.AFFINELY_CONTEXTUAL
    assert result.bond_position == 0
    verify_certificate(graph, prices, result)


def test_probability_certificate_rejects_inexact_mass_and_wrong_world():
    graph = SemanticFactorGraph((2,), ((0,), (0,)), (((0,), (1,)), ((1,),)))
    prices = (F(0), F(1), F(1))
    result = separate(graph, prices)
    verify_certificate(graph, prices, result)
    with pytest.raises(ValueError):
        verify_certificate(graph, prices, replace(result, extension_plus=(((1,), 1.0),)))
    with pytest.raises(ValueError):
        verify_certificate(graph, prices, replace(result, extension_plus=(((0,), F(1)),)))
    with pytest.raises(TypeError):
        separate(graph, prices, oracle=graph.fresh_oracle())
