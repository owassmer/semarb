"""Latencies and exact residuals for the Wave 1 gates.

    python scripts/core_latencies.py

Each figure is the median of repeated runs after one warm-up run (the first
call loads HiGHS and Z3).  Residuals are exact rationals, printed as such.
"""

from __future__ import annotations

import math
import statistics
import time
from fractions import Fraction as Fr

from semarb.core.clash_duality import ClashMarket, Instrument, OrderBookLadder, PriceLevel, solve_clash
from semarb.core.contextual_sep import pairwise_relaxation_negativity, separate
from semarb.core.epistemic import B3, N4, Settlement, VenueDisputeMap, default_clause, guard
from semarb.core.execution_guards import (
    CredalBand,
    DualESRMonitor,
    FundedCredalRiskBudget,
    MonotoneQueueKernel,
    QueueCancelPolicy,
)
from semarb.core.factor_graph import SemanticFactorGraph


def median_ms(run, repeats: int = 7):
    run()
    samples, result = [], None
    for _ in range(repeats):
        start = time.perf_counter()
        result = run()
        samples.append((time.perf_counter() - start) * 1e3)
    return statistics.median(samples), result


def frustrated(graph: SemanticFactorGraph, strength: Fr) -> list[Fr]:
    last = graph.num_cliques - 1
    return [
        strength * (Fr(1, 2) if (a == b) == (k != last) else Fr(0)) + (1 - strength) * Fr(1, 4)
        for k, (a, b) in graph.states()
    ]


def contextual() -> None:
    print("contextual separation (Thm. 9.2-9.3)")
    print(f"  {'case':<22}{'N(nu)':>8}{'pairwise':>10}{'gap':>5}{'worlds':>16}{'masters':>9}{'ms':>9}{'lp ms':>8}{'oracle ms':>11}")
    chsh = SemanticFactorGraph.with_full_tables([2] * 4, [(0, 2), (0, 3), (1, 2), (1, 3)])
    cases = [("CHSH PR box", chsh, Fr(1)), ("CHSH 3/4 mixture", chsh, Fr(3, 4)), ("CHSH 1/2 (classical)", chsh, Fr(1, 2))]
    for n in (10, 14, 20):
        cycle = SemanticFactorGraph.with_full_tables([2] * n, [(i, (i + 1) % n) for i in range(n)])
        cases.append((f"{n}-cycle", cycle, Fr(1)))
    for name, graph, strength in cases:
        nu = frustrated(graph, strength)
        ms, cert = median_ms(lambda: separate(graph, nu), repeats=3 if graph.num_cliques > 12 else 7)
        gap = "-" if cert.price is None else str(cert.negativity + cert.price)
        total = math.prod(graph.alphabet_sizes)
        t = cert.telemetry
        print(
            f"  {name:<22}{str(cert.negativity):>8}{str(pairwise_relaxation_negativity(graph, nu)):>10}{gap:>5}"
            f"{f'{t.worlds_generated} of {total}':>16}{t.master_solves:>9}{ms:>9.1f}{t.lp_seconds * 1e3:>8.1f}{t.oracle_seconds * 1e3:>11.1f}"
        )


def clash() -> None:
    print("normative-clash duality (Thm. 10.5-10.8), two venues, dispute pays [1/2, 1/2]")
    graph = SemanticFactorGraph.with_full_tables([2, 2], [(0, 1)])
    rows = graph.tables[0]
    rho = VenueDisputeMap(B3.F)
    one = [N4.top if h else N4.bot for h, _ in rows]
    two = [default_clause([guard(bool(x), N4.top)] * 2, True, N4.top if h else N4.bot) for h, x in rows]

    def book(asks, bids):
        return OrderBookLadder([PriceLevel(p, q) for p, q in asks], [PriceLevel(p, q) for p, q in bids])

    def market(book_one, book_two, dispute):
        return ClashMarket(
            graph,
            (
                Instrument.from_rulebook("venue-1", 0, one, rho, Settlement.binary(0, 1), book_one),
                Instrument.from_rulebook("venue-2", 0, two, rho, dispute, book_two),
            ),
        )

    half, blind = Settlement.binary("1/2", "1/2"), Settlement.binary(0, 1)
    lower = (book([("0.62", 100)], [("0.60", 100)]), book([("0.25", 80), ("0.31", 50)], [("0.24", 70)]))
    upper = (book([("0.40", 100)], [("0.38", 100)]), book([("0.77", 80)], [("0.75", 60), ("0.69", 10)]))
    cases = [
        ("lower facet", market(*lower, half)),
        ("lower facet, post-V5", market(*lower, blind)),
        ("upper facet", market(*upper, half)),
        ("upper facet, post-V5", market(*upper, blind)),
        ("snipe after collapse", market(*lower, half).restrict(0, lambda row: row[1] == 1)),
    ]
    print(f"  {'case':<24}{'w*':>12}{'V_arb':>8}{'C*(p*)':>8}{'gap':>5}{'worlds':>8}{'masters':>9}{'ms':>8}{'lp ms':>8}{'oracle ms':>11}")
    for name, m in cases:
        ms, cert = median_ms(lambda: solve_clash(m))
        t = cert.telemetry
        w = "(" + ", ".join(str(x) for x in cert.portfolio) + ")"
        print(
            f"  {name:<24}{w:>12}{str(cert.surplus):>8}{str(cert.dual_value):>8}{str(cert.duality_gap):>5}"
            f"{t.worlds_generated:>8}{t.master_solves:>9}{ms:>8.1f}{t.lp_seconds * 1e3:>8.1f}{t.oracle_seconds * 1e3:>11.1f}"
        )


def execution() -> None:
    print("execution guards")
    sym, adv = CredalBand("0.49", "0.52"), CredalBand("0.50", "0.51")
    budget = FundedCredalRiskBudget(100, 1, sym, adv, "0.005")
    n = 20_000
    start = time.perf_counter()
    for _ in range(n):
        budget.quote("0.50", "0.51", 1, "0.01")
    print(f"  funded quote (both sides, exact rationals): {(time.perf_counter() - start) / n * 1e6:.1f} us")
    start = time.perf_counter()
    for _ in range(n):
        budget.bid_admissible("0.50", 1)
    print(f"  single admissibility check:                 {(time.perf_counter() - start) / n * 1e6:.1f} us")
    monitor = DualESRMonitor(1e12)
    n = 1_000_000
    start = time.perf_counter()
    for _ in range(n):
        monitor.settled(0.5)
    print(f"  E-SR settled():                             {(time.perf_counter() - start) / n * 1e9:.0f} ns")
    start = time.perf_counter()
    for _ in range(n):
        monitor.observe_depletion(36.0, 35.0, 0.1, 8.0)
    print(f"  E-SR observe_depletion():                   {(time.perf_counter() - start) / n * 1e9:.0f} ns")
    kernel = MonotoneQueueKernel(20, 40, "0.25", "0.05", "0.08", "0.08", [Fr(60 - l, 1000) for l in range(41)])
    start = time.perf_counter()
    policy = QueueCancelPolicy(kernel, 50, {0: ("0.01", "0.01")})
    build = time.perf_counter() - start
    n = 1_000_000
    start = time.perf_counter()
    for i in range(n):
        policy.should_cancel(0, i % 21, i % 41, i % 50)
    lookup = (time.perf_counter() - start) / n * 1e9
    print(f"  queue DP, 21 x 41 states x 50 steps, exact: {build:.2f} s to build, {lookup:.0f} ns per cancel lookup")


if __name__ == "__main__":
    contextual()
    print()
    clash()
    print()
    execution()
