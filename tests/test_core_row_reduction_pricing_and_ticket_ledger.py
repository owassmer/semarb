"""Reconciled Wave 1 gates: row reduction, lazy inversion, VE pricing, B&B, fills, ticket ledger."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import product
import math
import random

import pytest

from semarb.core import contextual_sep
from semarb.core.clash_duality import (
    ClashMarket, Instrument, OrderBookLadder, PriceLevel,
    bound_portfolio, solve_clash, verify_certificate, verify_portfolio_bound,
    verify_primal_dual_bracket,
)
from semarb.core.epistemic import FactualContradiction, PayoffInterval
from semarb.core.exact_lp import IncrementalRationalLP, LPStatus
from semarb.core.execution_guards import (
    Channel, DualESRMonitor, FundedTicketLedger,
)
from semarb.core.factor_graph import (
    PricedWorld, SemanticFactorGraph, verify_branch_bound, verify_pricing_bound,
)
from benchmarks import graph_pricing


def test_structural_row_reduction_dimensions_and_immediate_farkas():
    g3 = graph_pricing.torus(3)
    red3 = contextual_sep._structural_reduction(g3)
    assert g3.num_states + 1 == 73
    assert len(red3.retained_rows) == 28  # 1 + 9 + 18

    g5 = graph_pricing.torus(5)
    red5 = contextual_sep._structural_reduction(g5)
    assert g5.num_states + 1 == 201
    assert len(red5.retained_rows) == 76  # 1 + 25 + 50

    # Immediate R b != 0 detection uses zero LP solves and produces a verified Farkas ray.
    g = SemanticFactorGraph.with_full_tables((2, 2), ((0, 1), (0, 1)))
    nu = (F(1, 2), F(0), F(0), F(1, 2), F(1, 4), F(1, 4), F(1, 4), F(1, 4))
    cert = contextual_sep.separate(g, nu)
    assert cert.regime is contextual_sep.ContextualRegime.AFFINELY_CONTEXTUAL
    assert cert.telemetry.master_solves == 0
    contextual_sep.verify_certificate(g, nu, cert)

    # Empty global world set still raises FactualContradiction even when R b != 0.
    empty_g = SemanticFactorGraph((2,) * 3, ((0, 1), (1, 2), (0, 2)), (((0, 1), (1, 0)),) * 3)
    with pytest.raises(FactualContradiction):
        contextual_sep.separate(empty_g, (F(1),) * empty_g.num_states)


def test_lazy_inversion_skips_inversions_on_highs_optimal_bases():
    master = IncrementalRationalLP(3, [1, 1, 1], [{0: 1}, {1: 1}, {2: 1}], [5, 5, 5])
    sol1 = master.solve()
    assert sol1.status is LPStatus.OPTIMAL and sol1.objective == 15
    assert master.statistics.basis_inversions == 0
    assert master.statistics.basis_solves >= 1

    # Appending an improving column that HiGHS solves cleanly still performs 0 exact inversions.
    master.add_column({0: 1, 1: 1, 2: 1}, 2)
    sol2 = master.solve()
    assert sol2.status is LPStatus.OPTIMAL and sol2.objective == 2
    assert master.statistics.basis_inversions == 0


def test_compiled_ve_matches_z3_and_enumeration_on_constrained_graphs():
    rng = random.Random(202612)
    checked = 0
    for _ in range(60):
        n_vars = rng.randint(2, 5)
        sizes = tuple(rng.randint(2, 3) for _ in range(n_vars))
        cliques = []
        covered = set()
        for _ in range(rng.randint(2, 5)):
            k = rng.randint(1, min(3, n_vars))
            cliques.append(tuple(sorted(rng.sample(range(n_vars), k))))
            covered.update(cliques[-1])
        for v in range(n_vars):
            if v not in covered:
                cliques.append((v,))
        tables = []
        for c in cliques:
            full = list(product(*(range(sizes[v]) for v in c)))
            keep = [r for r in full if rng.random() < 0.7] or [full[0]]
            tables.append(tuple(keep))
        graph = SemanticFactorGraph(sizes, tuple(cliques), tuple(tables))
        psi = tuple(F(rng.randint(-10, 10), rng.randint(1, 5)) for _ in range(graph.num_states))
        ve_o = graph.oracle()
        z3_o = graph.z3_oracle()
        assert ve_o.backend == "ve" and z3_o.backend == "z3"
        worlds = [
            w for w in product(*(range(s) for s in sizes))
            if graph.contains(w)
        ]
        if not worlds:
            assert ve_o.any_world() is None and z3_o.any_world() is None
            with pytest.raises(FactualContradiction):
                ve_o.minimize(psi)
            with pytest.raises(FactualContradiction):
                z3_o.minimize(psi)
        else:
            expected_min = min(graph.settle(psi, w) for w in worlds)
            expected_max = max(graph.settle(psi, w) for w in worlds)
            assert ve_o.minimize(psi).value == z3_o.minimize(psi).value == expected_min
            assert ve_o.maximize(psi).value == z3_o.maximize(psi).value == expected_max
            state = rng.randrange(graph.num_states)
            w_ve = ve_o.world_through(state)
            w_z3 = z3_o.world_through(state)
            assert (w_ve is None) == (w_z3 is None)
            if w_ve is not None:
                assert state in graph.column(w_ve)
        checked += 1
    assert checked == 60


def test_branch_and_bound_incumbent_safe_and_tightens_frustrated_cycle():
    # Frustrated triangle: pairwise relaxation leaves a gap, branching closes it to exact.
    graph = SemanticFactorGraph.with_full_tables((2,) * 3, ((0, 1), (1, 2), (0, 2)))
    # Cost 1 on equal edge endpoints, 0 on unequal; every world has >= 1 agreeing edge.
    psi = (F(1), F(0), F(0), F(1)) * 3
    pw = graph.lower_bound(psi, max_updates=30)
    verify_pricing_bound(graph, psi, pw)
    assert pw.lower_bound < 1  # Pairwise relaxation cannot see the odd-cycle frustration.

    bb = graph.branch_and_bound_lower_bound(psi, max_nodes=8, updates_per_node=10)
    verify_branch_bound(graph, psi, bb)
    assert bb.lower_bound == 1
    assert bb.incumbent_value == 1
    assert bb.incumbent_world is not None and graph.settle(psi, bb.incumbent_world) == 1

    # Verify incumbent safety: overstating lower_bound above incumbent is rejected.
    with pytest.raises(ValueError):
        verify_branch_bound(graph, psi, replace(bb, lower_bound=F(2)))
    # Partial expansion with open leaves still verifies cleanly and stays <= exact minimum.
    partial = graph.branch_and_bound_lower_bound(psi, max_nodes=1, updates_per_node=2)
    verify_branch_bound(graph, psi, partial)
    assert partial.lower_bound <= 1
    with pytest.raises(ValueError, match="complete frontier"):
        verify_branch_bound(graph, psi, replace(bb, leaves=bb.leaves[:1]))

    # An accurately priced incumbent can still hide a cheaper omitted region.
    with pytest.raises(ValueError):
        verify_branch_bound(graph, psi, replace(
            bb, lower_bound=F(3), incumbent_world=(0, 0, 0), incumbent_value=F(3), leaves=(),
        ))


def test_exact_fallback_preserves_the_clash_optimum_on_a_frustrated_cycle():
    graph = SemanticFactorGraph.with_full_tables((2,) * 3, ((0, 1), (1, 2), (0, 2)))
    edge_payouts = tuple(PayoffInterval(F(p), F(p)) for p in (1, 0, 0, 1))
    book = OrderBookLadder(asks=(PriceLevel(F(1, 4), 1),))
    market = ClashMarket(graph, tuple(Instrument(f"edge-{k}", k, edge_payouts, book) for k in range(3)))

    exact = solve_clash(market)
    local = bound_portfolio(market, exact.portfolio, feasible_world=exact.primal.worst_world)
    assert local.surplus < exact.surplus == F(1, 4)
    bracket = exact.to_primal_dual_bracket(market)
    verify_primal_dual_bracket(market, bracket)
    assert bracket.lower_bound == bracket.upper_bound == F(1, 4)

    with pytest.raises(ValueError, match="overstates the global minimum"):
        verify_portfolio_bound(market, replace(bracket.primal, pricing=PricedWorld((0, 0, 0), F(3))))


def test_canonical_one_sided_fills_and_portfolio_bound_fill_plan():
    graph = SemanticFactorGraph.with_full_tables((2,), ((0,),))
    # Zero-spread book where opposing fills would otherwise have zero net cost.
    book = OrderBookLadder((PriceLevel(F(1, 2), 10),), (PriceLevel(F(1, 2), 10),))
    market = ClashMarket(graph, (Instrument("X", 0, (PayoffInterval(F(1, 2), F(1, 2)),) * 2, book),))
    cert = solve_clash(market)
    verify_certificate(market, cert)
    assert cert.fills == (((F(0),), (F(0),)),)

    # Opposing fills on the same book are rejected by canonical certificate verification.
    with pytest.raises(ValueError, match="both sides of the same book"):
        verify_certificate(market, replace(cert, fills=(((F(5),), (F(5),)),)))

    # PortfolioBound carries complete verified canonical fills and rejects tampered fills.
    pb = bound_portfolio(market, (F(4),), feasible_world=(0,), max_updates=1)
    assert pb.fills == (((F(4),), (F(0),)),)
    assert pb.execution_cost == F(2)
    verify_portfolio_bound(market, pb)
    with pytest.raises(ValueError, match="net"):
        verify_portfolio_bound(market, replace(pb, fills=(((F(3),), (F(0),)),)))
    with pytest.raises(ValueError, match="both sides"):
        verify_portfolio_bound(market, replace(pb, fills=(((F(5),), (F(1),)),)))


def test_opening_time_ticket_ledger_exact_correlated_supermartingale_and_refunds():
    # Two simultaneously open tickets whose e-values are PERFECTLY CORRELATED (e1 == e2).
    # Under H0, P(e = 3/2) = 1/2, P(e = 1/2) = 1/2 (E[e] = 1).
    # Naive sequential compounding would multiply e^2 (mean 5/4 > 1, breaking supermartingale!).
    # Opening-time escrow divides settled wealth additively so E[V_T - G_T] == 0 identically.
    outcomes = [F(1, 2), F(3, 2)]
    # Start with one prior settled ticket (e0 in {1/2, 3/2}), then open a concurrent pair.
    total_martingale = F(0)
    alarm_prob = F(0)
    stopped_gross = F(0)
    threshold = 3.0
    for e0 in outcomes:
        for e_shared in outcomes:
            ledger = FundedTicketLedger(threshold)
            t0 = ledger.open_ticket(new_funding=1, reserve_fraction=1, channel=Channel.SEMANTIC_ABOVE)
            # Alarm cannot fire on unresolved committed value while pending.
            assert not ledger.alarmed and ledger.available_wealth == 0.0
            ledger.settle_ticket(t0.ticket_id, float(e0))
            t1, t2 = ledger.open_batch([
                (Channel.SEMANTIC_ABOVE, 1, F(1, 2)),
                (Channel.SEMANTIC_BELOW, 1, F(1, 2)),
            ])
            assert ledger.available_wealth == 0.0
            assert ledger.gross_funding == 3
            assert ledger.settled_stake == 1
            ledger.settle_batch([(t1.ticket_id, float(e_shared)), (t2.ticket_id, float(e_shared))])
            assert ledger.settled_stake == 3
            total_martingale += F(ledger.available_wealth) - ledger.gross_funding
            if ledger.alarmed:
                alarm_prob += F(1, 4)
                stopped_gross += F(1, 4) * ledger.alarm_gross_funding
            else:
                stopped_gross += F(1, 4) * ledger.gross_funding
    assert total_martingale == 0
    assert F(threshold) * alarm_prob <= stopped_gross

    # Verify refund accounting: reserved wealth returns, G stays fixed, S does not increase.
    ledger = FundedTicketLedger(10.0)
    t0 = ledger.open_ticket(new_funding=1, reserve_fraction=1)
    ledger.settle_ticket(t0.ticket_id, 2.0)  # available = 2, G = 1, S = 1
    t1 = ledger.open_ticket(new_funding=1, reserve_fraction=F(1, 2))  # r = 1, avail = 1, G = 2
    assert ledger.available_wealth == 1.0 and ledger.gross_funding == 2 and ledger.settled_stake == 1
    ledger.refund_ticket(t1.ticket_id)
    assert ledger.available_wealth == 2.0
    assert ledger.gross_funding == 2  # gross funding retained for A*P(tau<=T) <= E[G]
    assert ledger.settled_stake == 1  # refunded ticket not counted in completed stake S
    assert ledger.refunded_count == 1


def test_boundary_band_routing_preserves_inactive_direction_wealth():
    monitor = DualESRMonitor(100.0)
    monitor.channel(Channel.SEMANTIC_ABOVE).settled(4.0, stake=1)  # R_above = 4.0
    monitor.channel(Channel.SEMANTIC_BELOW).settled(2.0, stake=1)  # R_below = 2.0
    assert monitor.S == 2

    # When band_hi == 1.0, above-band is inactive: full stake routes to BELOW, ABOVE wealth stays 4.0!
    monitor.observe_resolution(outcome=0.0, band_lo=0.5, band_hi=1.0, bet_above=1.0, bet_below=1.0, stake=1)
    assert monitor.channel(Channel.SEMANTIC_ABOVE).R == 4.0
    assert monitor.channel(Channel.SEMANTIC_ABOVE).S == 1
    assert monitor.channel(Channel.SEMANTIC_BELOW).S == 2
    assert monitor.channel(Channel.SEMANTIC_BELOW).R == (2.0 + 1.0) * 1.5
    assert monitor.S == 3

    # When band is [0, 1], neither direction can produce evidence: zero new stake, both untouched.
    before = (monitor.R, monitor.S)
    monitor.observe_resolution(outcome=0.5, band_lo=0.0, band_hi=1.0, bet_above=1.0, bet_below=1.0, stake=1)
    assert (monitor.R, monitor.S) == before
