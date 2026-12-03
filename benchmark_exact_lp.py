"""Measure complete append/solve workloads against rebuilding the same solver.

Run with ``.venv/bin/python benchmark_exact_lp.py``.  Both paths include exact
model validation, scaling, backend work and certificate verification.  Every
intermediate objective/status is compared, outside the timed work.  Workload
sizes and repetition counts are explicit; these are local measurements, not
claims about live market throughput.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict
from fractions import Fraction as F
import json
import platform
import random
import statistics
import time

import flint
import highspy

from semarb.core.exact_lp import IncrementalRationalLP, LPStatistics


def workloads(rows: int, appends: int):
    rng = random.Random(912740)
    initial = [{row: 1} for row in range(rows)]
    rhs = [F(1)] * rows
    cached = []
    improving = []
    repairs = []
    scaled = []
    epsilon = F(1, 10**40)
    for step in range(appends):
        chosen = rng.sample(range(rows), min(4, rows))
        column = {row: rng.randrange(1, 4) for row in chosen}
        cached.append((column, F(sum(column.values()) + 1)))
        improving.append(({row: 1 for row in chosen}, F(rng.randrange(1, 12))))
        row = step % rows
        repairs.append(({row: 1}, 1 - (step // rows + 1) * epsilon))
        magnitude = 10 ** (350 + (step % 80))
        scaled.append(({row: magnitude}, F(1)))
    return {
        "compatible_columns": (rhs, initial, [F(1)] * rows, cached),
        "improving_columns": (rhs, initial, [F(10)] * rows, improving),
        "exact_repairs": (rhs, initial, [F(1)] * rows, repairs),
        "extreme_scaling": (rhs, initial, [F(1)] * rows, scaled),
    }


def measure(data, persistent: bool):
    rhs, initial, initial_cost, additions = data
    columns, costs = list(initial), list(initial_cost)
    constructor_seconds = append_seconds = solve_seconds = 0.0
    results = []
    counts = dict.fromkeys(asdict(LPStatistics()), 0)
    start = time.perf_counter()
    solver = None
    for index in range(len(additions) + 1):
        if index:
            column, cost = additions[index - 1]
            columns.append(column)
            costs.append(cost)
        if solver is None or not persistent:
            tick = time.perf_counter()
            solver = IncrementalRationalLP(len(rhs), rhs, columns, costs)
            constructor_seconds += time.perf_counter() - tick
        else:
            tick = time.perf_counter()
            solver.add_column(column, cost)
            append_seconds += time.perf_counter() - tick
        tick = time.perf_counter()
        result = solver.solve()
        solve_seconds += time.perf_counter() - tick
        results.append((result.status.value, result.objective))
        if not persistent:
            for name, value in asdict(solver.statistics).items():
                counts[name] += value
    elapsed = time.perf_counter() - start
    if persistent:
        counts = asdict(solver.statistics)
    return results, {
        "total_seconds": elapsed,
        "constructor_seconds": constructor_seconds,
        "append_seconds": append_seconds,
        "solve_seconds": solve_seconds,
        "counts": counts,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rows", type=int, default=32)
    parser.add_argument("--appends", type=int, default=120)
    parser.add_argument("--repeats", type=int, default=3)
    parser.add_argument("--output")
    args = parser.parse_args()
    if args.rows < 1 or args.appends < 1 or args.repeats < 1:
        parser.error("sizes and repetitions must be positive")
    report = {
        "python": platform.python_version(),
        "flint": flint.__version__,
        "highs": highspy.Highs().version(),
        "rows": args.rows,
        "appends": args.appends,
        "repeats": args.repeats,
        "workloads": {},
    }
    for name, data in workloads(args.rows, args.appends).items():
        measurements = {"persistent": [], "rebuilt": []}
        for repeat in range(args.repeats):
            # Alternate order to reduce systematic warm-cache bias.
            order = (True, False) if repeat % 2 == 0 else (False, True)
            runs = {}
            for persistent in order:
                runs[persistent] = measure(data, persistent)
                measurements["persistent" if persistent else "rebuilt"].append(runs[persistent][1])
            if runs[True][0] != runs[False][0]:
                raise AssertionError(f"certificate outcomes differ in {name}")
        summary = {}
        for path, samples in measurements.items():
            summary[path] = {
                field: statistics.median(sample[field] for sample in samples)
                for field in ("total_seconds", "constructor_seconds", "append_seconds", "solve_seconds")
            }
            summary[path]["counts"] = samples[-1]["counts"]
        summary["elapsed_ratio_rebuilt_over_persistent"] = summary["rebuilt"]["total_seconds"] / summary["persistent"]["total_seconds"]
        report["workloads"][name] = summary
        print(json.dumps({"completed": name, **summary}), flush=True)
    if args.output:
        from pathlib import Path
        Path(args.output).write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
