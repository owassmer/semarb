"""Independent finite checks of pricing duals and resumable refinement."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product

import pytest

from semarb.core.clash_duality import (
    ClashMarket, Instrument, OrderBookLadder, PriceLevel,
    bound_portfolio, verify_portfolio_bound,
)
from semarb.core.epistemic import PayoffInterval
from semarb.core.factor_graph import SemanticFactorGraph, verify_pricing_bound


def test_every_two_clique_support_pair_and_small_integer_objective():
    # Exhaust the support asymmetries, rather than assuming every separator
    # assignment appears on both sides. One block update is exact here.
    symbols = range(3)
    supports = [tuple(i for i in symbols if mask & (1 << i)) for mask in range(1, 8)]
    checked = 0
    for left, right in product(supports, repeat=2):
        common = set(left) & set(right)
        if not common:
            continue
        graph = SemanticFactorGraph((3,), ((0,), (0,)),
                                    (tuple((i,) for i in left), tuple((i,) for i in right)))
        for coefficients in product((-2, 0, 3), repeat=len(left) + len(right)):
            objective = tuple(map(F, coefficients))
            exact = min(objective[left.index(i)] + objective[len(left) + right.index(i)] for i in common)
            bound = graph.lower_bound(objective, max_updates=1)
            verify_pricing_bound(graph, objective, bound)
            assert bound.lower_bound == exact
            checked += 1
    assert checked == 3753


def test_bounded_refinement_resumes_instead_of_revisiting_a_stationary_prefix():
    graph = SemanticFactorGraph((2,), ((0,), (0,), (0,)), (((0,), (1,)),) * 3)
    objective = tuple(map(F, (0, 2, 0, 2, 5, 0)))
    bounds = []
    previous = None
    for _ in range(6):
        previous = graph.lower_bound(objective, max_updates=1, warm_start=previous)
        bounds.append(previous)
    exact = min(sum(objective[2 * k + state] for k in range(3)) for state in range(2))
    assert bounds[-1].lower_bound > bounds[0].lower_bound
    assert all(a.lower_bound <= b.lower_bound <= exact for a, b in zip(bounds, bounds[1:]))
    for bound in bounds:
        verify_pricing_bound(graph, objective, bound)
    # Interleaving an unrelated objective without warm_start must not interfere with continuation.
    other = tuple(map(F, (3, 0, 0, 4, 1, 2)))
    other_bound = graph.lower_bound(other, max_updates=2)
    verify_pricing_bound(graph, other, other_bound)
    fresh_first = graph.lower_bound(objective, max_updates=1)
    assert fresh_first.lower_bound == bounds[0].lower_bound
    assert fresh_first.cursor == bounds[0].cursor


def test_pricing_dual_mutations_are_rejected_without_calling_a_solver(monkeypatch):
    graph = SemanticFactorGraph.with_full_tables((2,) * 3, ((0, 1), (1, 2), (0, 2)))
    objective = tuple(F(i % 4 - 2, 3) for i in range(graph.num_states))
    bound = graph.lower_bound(objective, max_updates=8)
    monkeypatch.setattr(type(graph), 'oracle', lambda self: pytest.fail('verification invoked a solver'))
    verify_pricing_bound(graph, objective, bound)
    mutations = [
        replace(bound, lower_bound=bound.lower_bound + F(1, 1000)),
        replace(bound, lower_bound=float(bound.lower_bound)),
        replace(bound, objective=tuple(float(v) for v in objective)),
        replace(bound, messages=bound.messages[:-1]),
        replace(bound, messages=((float(bound.messages[0][0]),) + bound.messages[0][1:],) + bound.messages[1:]),
    ]
    for mutated in mutations:
        with pytest.raises(ValueError):
            verify_pricing_bound(graph, objective, mutated)


def test_portfolio_bounds_require_global_feasibility_even_with_consistent_separators():
    graph = SemanticFactorGraph((2,) * 3, ((0, 1), (1, 2), (0, 2)), (((0, 1), (1, 0)),) * 3)
    market = ClashMarket(graph, (Instrument('claim', 0, (PayoffInterval(1, 1),) * 2,
                         OrderBookLadder((PriceLevel(F(1, 2), 1),))),))
    # The locally feasible relaxation alone cannot establish non-vacuity.
    dual = graph.lower_bound(market.pricing_objective((F(1),)), max_updates=3)
    verify_pricing_bound(graph, dual.objective, dual)
    for world in product(range(2), repeat=3):
        assert not graph.contains(world)
        with pytest.raises(ValueError, match='feasibility witness'):
            bound_portfolio(market, (F(1),), feasible_world=world)


def test_a_portfolio_bound_is_rechecked_against_the_current_factual_world_set():
    graph = SemanticFactorGraph((2,), ((0,), (0,)), (((0,), (1,)), ((1,),)))
    market = ClashMarket(graph, (Instrument('claim', 0,
                         (PayoffInterval(0, 0), PayoffInterval(1, 1)),
                         OrderBookLadder((PriceLevel(F(1, 2), 1),))),))
    certificate = bound_portfolio(market, (F(1),), feasible_world=(1,), max_updates=1)
    assert certificate.surplus > 0
    verify_portfolio_bound(market, certificate)
    with pytest.raises(ValueError):
        verify_portfolio_bound(market, replace(certificate, feasible_world=(0,)))
    widened = SemanticFactorGraph.with_full_tables((2,), ((0,), (0,)))
    wider_market = ClashMarket(widened, market.instruments)
    with pytest.raises(ValueError):
        verify_portfolio_bound(wider_market, certificate)
