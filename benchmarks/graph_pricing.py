"""Compare rebuilt and persistent exact masters on growing odd square tori.

Each edge quotes an anti-correlated binary marginal. Clique size stays fixed
while grid width and treewidth grow. The exact negativity is 1/(side - 1):
each row and column must contain an agreeing edge, and translation/bit-flip
averaging of maximum cuts attains the matching signed extension. The test
therefore checks an independently known value, not agreement between solvers.

Run from the source root with ``python -m benchmarks.graph_pricing``.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict
from fractions import Fraction as F
import json
import multiprocessing
import platform
import queue
import time

import highspy
import flint
import z3

from semarb.core import contextual_sep
from semarb.core.exact_lp import IncrementalRationalLP
from semarb.core.factor_graph import SemanticFactorGraph


class RebuiltMaster:
    def __init__(self, num_rows, rhs, columns=(), cost=()):
        self.num_rows, self.rhs = num_rows, tuple(rhs)
        self.columns, self.cost = list(columns), list(cost)

    def add_column(self, column, cost=0):
        index = len(self.columns)
        self.columns.append(dict(column))
        self.cost.append(cost)
        return index

    def solve(self):
        return IncrementalRationalLP(self.num_rows, self.rhs, self.columns, self.cost).solve()


def torus(side):
    if side < 3 or side % 2 == 0:
        raise ValueError("side must be odd and at least three")
    cliques = set()
    for row in range(side):
        for col in range(side):
            node = row * side + col
            for other in (row * side + (col + 1) % side, ((row + 1) % side) * side + col):
                cliques.add(tuple(sorted((node, other))))
    return SemanticFactorGraph.with_full_tables((2,) * (side * side), tuple(sorted(cliques)))


def measure(side, persistent):
    graph = torus(side)
    prices = (F(0), F(1, 2), F(1, 2), F(0)) * graph.num_cliques
    old = contextual_sep.IncrementalRationalLP
    contextual_sep.IncrementalRationalLP = IncrementalRationalLP if persistent else RebuiltMaster
    try:
        start = time.perf_counter()
        result = contextual_sep.separate(graph, prices, initial_worlds=((0,) * (side * side),))
        seconds = time.perf_counter() - start
    finally:
        contextual_sep.IncrementalRationalLP = old
    if result.negativity != F(1, side - 1):
        raise AssertionError("solver differs from the odd-torus signed-extension bound")
    check_start = time.perf_counter()
    contextual_sep.verify_certificate(graph, prices, result)
    verification_seconds = time.perf_counter() - check_start
    return {
        "side": side,
        "variables": side * side,
        "cliques": graph.num_cliques,
        "clique_states": graph.num_states,
        "master": "persistent" if persistent else "rebuilt",
        "total_seconds": seconds,
        "independent_verification_seconds": verification_seconds,
        "negativity": str(result.negativity),
        "telemetry": asdict(result.telemetry),
    }


def _worker(side, persistent, output):
    try:
        output.put({"status": "complete", **measure(side, persistent)})
    except Exception as error:
        import traceback
        output.put({"status": "error", "side": side,
                    "master": "persistent" if persistent else "rebuilt",
                    "error": str(error), "traceback": traceback.format_exc()})


def measure_with_deadline(side, persistent, seconds):
    context = multiprocessing.get_context('spawn')
    output = context.Queue()
    process = context.Process(target=_worker, args=(side, persistent, output))
    process.start()
    try:
        result = output.get(timeout=seconds)
        process.join(5)
        if process.is_alive():
            process.terminate()
            process.join()
        return result
    except queue.Empty:
        process.terminate()
        process.join()
        return {"status": "timeout", "side": side,
                "master": "persistent" if persistent else "rebuilt",
                "budget_seconds": seconds,
                "negativity": None}
    finally:
        output.close()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sizes', nargs='+', type=int, default=[3, 5])
    parser.add_argument('--output')
    parser.add_argument('--budget-seconds', type=float, default=60)
    args = parser.parse_args()
    report = {"python": platform.python_version(), "highs": highspy.Highs().version(),
              "flint": flint.__version__, "z3": z3.get_version_string(),
              "per_run_budget_seconds": args.budget_seconds, "runs": []}
    for side in args.sizes:
        for persistent in (False, True):
            print(json.dumps({"started": side, "persistent": persistent}), flush=True)
            result = measure_with_deadline(side, persistent, args.budget_seconds)
            report['runs'].append(result)
            print(json.dumps(result), flush=True)
            if args.output:
                from pathlib import Path
                Path(args.output).write_text(json.dumps(report, indent=2) + '\n')
    if args.output:
        from pathlib import Path
        Path(args.output).write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
