from dataclasses import replace
from fractions import Fraction as F
from itertools import product

import pytest
import z3

from semarb.core.clash_duality import (
    PriceLevel, OrderBookLadder, Instrument, ClashMarket,
    PortfolioCertificate, solve_clash, verify_certificate, certify_portfolio,
    bound_portfolio, verify_portfolio_bound, caratheodory_reduce,
)
from semarb.core.epistemic import PayoffInterval
from semarb.core.factor_graph import SemanticFactorGraph


def test_fill_cash_flow_is_distinct_from_minimum_acquisition_cost():
    book = OrderBookLadder((PriceLevel(F(1, 4), 1), PriceLevel(F(3, 4), 1)), (PriceLevel(F(1, 10), 1),))
    position, cash = book.evaluate_fills((F(1), F(1)), (F(1),))
    assert position == 1 and cash == F(9, 10)
    assert book.cost(position) == F(1, 4)
    with pytest.raises(ValueError):
        book.evaluate_fills((F(1),), (F(0),))
    with pytest.raises(ValueError):
        book.evaluate_fills((1.0, F(0)), (F(0),))


def test_global_world_membership_is_enforced_in_payoff_evaluation():
    graph = SemanticFactorGraph((2,), ((0,), (0,)), (((0,), (1,)), ((1,),)))
    market = ClashMarket(graph, (Instrument('claim', 0, (PayoffInterval(0, 0), PayoffInterval(1, 1)), OrderBookLadder((PriceLevel(F(1, 2), 1),))),))
    with pytest.raises(ValueError):
        market.payoff_box((0,))
    result = solve_clash(market)
    assert result.surplus == F(1, 2)
    verify_certificate(market, result)
    with pytest.raises(ValueError):
        verify_certificate(market, replace(result, measure=(((0,), F(1)),), realizations=(((0,), (F(1),)),)))
    with pytest.raises(TypeError):
        certify_portfolio(market, (F(1),), oracle=graph.fresh_oracle())


def test_losing_fill_plan_cannot_borrow_a_cheaper_net_cost():
    graph = SemanticFactorGraph.with_full_tables((1,), ((0,),))
    book = OrderBookLadder((PriceLevel(F(1, 4), 1), PriceLevel(F(3, 4), 1)), (PriceLevel(F(1, 10), 1),))
    market = ClashMarket(graph, (Instrument('claim', 0, (PayoffInterval(F(1, 2), F(1, 2)),), book),))
    result = solve_clash(market)
    verify_certificate(market, result)
    forged = replace(result, fills=(((F(1), F(1)), (F(1),)),))
    with pytest.raises(ValueError, match='cash flow'):
        verify_certificate(market, forged)


def test_larger_dual_support_is_valid_and_compression_preserves_it():
    graph = SemanticFactorGraph.with_full_tables((5,), ((0,),))
    market = ClashMarket(graph, (Instrument('claim', 0, (PayoffInterval(F(1, 2), F(1, 2)),) * 5, OrderBookLadder((PriceLevel(F(3, 5), 1),), (PriceLevel(F(2, 5), 1),))),))
    result = solve_clash(market)
    measure = tuple(((i,), F(1, 5)) for i in range(5))
    result = replace(result, measure=measure, realizations=tuple((w, (F(1, 2),)) for w, _ in measure))
    verify_certificate(market, result)
    reduced = caratheodory_reduce([(F(1, 2),)] * 5, [F(1, 5)] * 5)
    assert len(reduced) <= 2 and sum((m for _, m in reduced), F(0)) == 1


def test_bound_certifies_executable_profit_without_global_optimization(monkeypatch):
    graph = SemanticFactorGraph.with_full_tables((2,), ((0,),))
    market = ClashMarket(graph, (Instrument('claim', 0, (PayoffInterval(1, 1),) * 2, OrderBookLadder((PriceLevel(F(3, 4), 2),))),))
    monkeypatch.setattr(type(graph), 'oracle', lambda self: pytest.fail('unexpected exact optimization'))
    result = bound_portfolio(market, (F(2),), feasible_world=(0,), max_updates=0)
    assert result.surplus == F(1, 2)
    verify_portfolio_bound(market, result)
    with pytest.raises(ValueError):
        verify_portfolio_bound(market, replace(result, execution_cost=F(0)))
    with pytest.raises(ValueError):
        bound_portfolio(market, (F(3),), feasible_world=(0,))


def test_fact_update_uses_one_selection_for_worlds_and_payoffs():
    graph = SemanticFactorGraph.with_full_tables((3,), ((0,),))
    market = ClashMarket(graph, (Instrument('claim', 0, tuple(PayoffInterval(i, i) for i in range(3)), OrderBookLadder()),))
    calls = []
    def keep(row):
        calls.append(row)
        return len(calls) <= 2
    updated = market.restrict(0, keep)
    assert calls == [(0,), (1,), (2,)]
    assert updated.graph.tables == (((0,), (1,)),)
    assert updated.payoff_box((1,))[0] == PayoffInterval(1, 1)


def test_clash_optimum_matches_independent_exhaustive_world_lp():
    graph = SemanticFactorGraph.with_full_tables((2,) * 3, ((0, 1), (1, 2), (0, 2)))
    intervals = tuple(PayoffInterval(int(a != b), int(a != b)) for a, b in product(range(2), repeat=2))
    market = ClashMarket(graph, tuple(Instrument(str(k), k, intervals, OrderBookLadder((PriceLevel(F(4, 5), 2),), (PriceLevel(F(7, 10), 3),))) for k in range(3)))
    result = solve_clash(market)
    verify_certificate(market, result)
    optimizer = z3.Optimize()
    buy = [z3.Real(f'buy_{i}') for i in range(3)]
    sell = [z3.Real(f'sell_{i}') for i in range(3)]
    guaranteed = z3.Real('guaranteed')
    for b, s in zip(buy, sell):
        optimizer.add(b >= 0, b <= 2, s >= 0, s <= 3)
    for world in product(range(2), repeat=3):
        payoff = sum((b - s) * int(world[c[0]] != world[c[1]]) for b, s, c in zip(buy, sell, graph.cliques))
        cost = sum(z3.RealVal('4/5') * b - z3.RealVal('7/10') * s for b, s in zip(buy, sell))
        optimizer.add(guaranteed <= payoff - cost)
    objective = optimizer.maximize(guaranteed)
    assert optimizer.check() == z3.sat
    value = objective.value()
    independent = F(value.numerator_as_long(), value.denominator_as_long())
    assert result.surplus == independent
