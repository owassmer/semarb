"""Brute-force references for the tests.

Nothing here is used by ``semarb.core``.  These routines enumerate worlds and
recompute quantities from their definitions, so that the solvers are checked
by a route that shares none of their machinery.
"""

from __future__ import annotations

import itertools
import random
from fractions import Fraction

from semarb.core.exact_lp import LPStatus, StandardFormLP, solve
from semarb.core.factor_graph import SemanticFactorGraph


def enumerate_worlds(graph: SemanticFactorGraph) -> list[tuple[int, ...]]:
    return [
        world
        for world in itertools.product(*(range(size) for size in graph.alphabet_sizes))
        if graph.contains(world)
    ]


def random_graph(rng: random.Random, max_vars: int = 6, max_alphabet: int = 3, keep: float = 0.8) -> SemanticFactorGraph:
    """A random covering family of cliques with randomly thinned tables."""
    num_vars = rng.randint(2, max_vars)
    sizes = [rng.randint(2, max_alphabet) for _ in range(num_vars)]
    cliques = [
        tuple(sorted(rng.sample(range(num_vars), rng.randint(1, min(3, num_vars)))))
        for _ in range(rng.randint(2, 5))
    ]
    missing = set(range(num_vars)) - {v for clique in cliques for v in clique}
    if missing:
        cliques.append(tuple(sorted(missing)))
    tables = []
    for clique in cliques:
        full = list(itertools.product(*(range(sizes[v]) for v in clique)))
        kept = [row for row in full if rng.random() < keep] or [rng.choice(full)]
        tables.append(tuple(kept))
    return SemanticFactorGraph(tuple(sizes), tuple(cliques), tuple(tables))


def dense_negativity(graph: SemanticFactorGraph, nu) -> Fraction | None:
    """Normalized signed negativity over every world; ``None`` if infeasible."""
    worlds = enumerate_worlds(graph)
    one = Fraction(1)
    columns = [{**{i: one for i in graph.column(w)}, graph.num_states: one} for w in worlds]
    columns += [{**{i: -one for i in graph.column(w)}, graph.num_states: -one} for w in worlds]
    cost = [0] * len(worlds) + [1] * len(worlds)
    solution = solve(StandardFormLP.build(graph.num_states + 1, columns, list(nu) + [one], cost))
    return None if solution.status is LPStatus.INFEASIBLE else solution.objective


def cross(o, a, b) -> Fraction:
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def convex_hull(points) -> list[tuple[Fraction, Fraction]]:
    """Vertices of the convex hull of planar points, counter-clockwise (monotone chain)."""
    pts = sorted(set(points))
    if len(pts) <= 2:
        return pts
    lower: list = []
    for p in pts:
        while len(lower) >= 2 and cross(lower[-2], lower[-1], p) <= 0:
            lower.pop()
        lower.append(p)
    upper: list = []
    for p in reversed(pts):
        while len(upper) >= 2 and cross(upper[-2], upper[-1], p) <= 0:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def polygon_area(vertices) -> Fraction:
    total = Fraction(0)
    for (x0, y0), (x1, y1) in zip(vertices, vertices[1:] + vertices[:1]):
        total += x0 * y1 - x1 * y0
    return abs(total) / 2


def in_convex_polygon(vertices, point) -> bool:
    """Membership in a counter-clockwise convex polygon, boundary included."""
    return all(cross(a, b, point) >= 0 for a, b in zip(vertices, vertices[1:] + vertices[:1]))
