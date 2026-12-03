"""Semantic factor graphs and exact clique-additive pricing over their worlds.

A ``SemanticFactorGraph`` (Def. 3.1, section 9.1) is a set of variables with
finite alphabets, a cover by cliques, and for each clique a non-empty table of
locally verified assignments.  A world is a full assignment whose projection
onto every clique is in that clique's table.  The set of worlds ``Omega`` is
never enumerated here: it is reached only through ``CliqueAdditiveOracle``.

Clique states ``(k, x)`` are numbered ``0 .. D-1`` clique by clique in table
order; vectors in ``R^K`` (price families ``nu``, portfolios ``u``) use that
numbering.
"""

from __future__ import annotations

import time
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Callable, Iterable, Mapping, Sequence

import z3

from .epistemic import FactualContradiction

__all__ = ["World", "SemanticFactorGraph", "PricedWorld", "CliqueAdditiveOracle"]

World = tuple[int, ...]
Row = tuple[int, ...]


@dataclass(frozen=True, slots=True)
class SemanticFactorGraph:
    alphabet_sizes: tuple[int, ...]
    cliques: tuple[tuple[int, ...], ...]
    tables: tuple[tuple[Row, ...], ...]
    _offsets: tuple[int, ...] = field(init=False, repr=False, compare=False)
    _row_index: tuple[dict[Row, int], ...] = field(init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        sizes = tuple(self.alphabet_sizes)
        cliques = tuple(tuple(c) for c in self.cliques)
        tables = tuple(tuple(sorted({tuple(r) for r in t})) for t in self.tables)
        if any(isinstance(s, bool) or not isinstance(s, int) or s < 1 for s in sizes):
            raise ValueError("every alphabet needs at least one symbol")
        if not cliques or len(cliques) != len(tables):
            raise ValueError("need one table per clique and at least one clique")
        covered: set[int] = set()
        for clique, table in zip(cliques, tables):
            if not clique or len(set(clique)) != len(clique):
                raise ValueError(f"clique {clique} must list distinct variables")
            if any(not 0 <= v < len(sizes) for v in clique):
                raise ValueError(f"clique {clique} names an unknown variable")
            covered.update(clique)
            if not table:
                raise FactualContradiction(f"clique {clique} has no admissible assignment (K_fact)")
            for row in table:
                if len(row) != len(clique) or any(
                    not 0 <= value < sizes[v] for v, value in zip(clique, row)
                ):
                    raise ValueError(f"row {row} is not an assignment of clique {clique}")
        if covered != set(range(len(sizes))):
            raise ValueError("the cliques must cover every variable")
        offsets, total = [], 0
        for table in tables:
            offsets.append(total)
            total += len(table)
        offsets.append(total)
        object.__setattr__(self, "alphabet_sizes", sizes)
        object.__setattr__(self, "cliques", cliques)
        object.__setattr__(self, "tables", tables)
        object.__setattr__(self, "_offsets", tuple(offsets))
        object.__setattr__(
            self, "_row_index", tuple({row: i for i, row in enumerate(t)} for t in tables)
        )

    @classmethod
    def with_full_tables(
        cls, alphabet_sizes: Sequence[int], cliques: Sequence[Sequence[int]]
    ) -> "SemanticFactorGraph":
        """Every local assignment admissible, so ``Omega`` is the full product space."""
        import itertools

        tables = [
            tuple(itertools.product(*(range(alphabet_sizes[v]) for v in clique))) for clique in cliques
        ]
        return cls(tuple(alphabet_sizes), tuple(tuple(c) for c in cliques), tuple(tables))

    # -- clique states ------------------------------------------------------ #

    @property
    def num_cliques(self) -> int:
        return len(self.cliques)

    @property
    def num_states(self) -> int:
        """``D = |K|``, the number of clique states."""
        return self._offsets[-1]

    def state_index(self, clique: int, row: Row) -> int:
        return self._offsets[clique] + self._row_index[clique][tuple(row)]

    def state_range(self, clique: int) -> range:
        return range(self._offsets[clique], self._offsets[clique + 1])

    def states(self) -> Iterable[tuple[int, Row]]:
        for k, table in enumerate(self.tables):
            for row in table:
                yield k, row

    # -- worlds ------------------------------------------------------------- #

    def project(self, world: World, clique: int) -> Row:
        return tuple(world[v] for v in self.cliques[clique])

    def contains(self, world: World) -> bool:
        if len(world) != len(self.alphabet_sizes):
            return False
        if any(not 0 <= value < size for value, size in zip(world, self.alphabet_sizes)):
            return False
        return all(self.project(world, k) in self._row_index[k] for k in range(self.num_cliques))

    def column(self, world: World) -> tuple[int, ...]:
        """The clique states ``world`` projects onto: the support of ``P e_world``."""
        if not self.contains(world):
            raise ValueError(f"{world} is not a world of this factor graph")
        return tuple(self.state_index(k, self.project(world, k)) for k in range(self.num_cliques))

    # -- the operators P and P^T -------------------------------------------- #

    def marginalize(self, measure: Mapping[World, Fraction]) -> tuple[Fraction, ...]:
        """``P mu``: clique marginals of a finitely supported signed measure on worlds."""
        out = [Fraction(0)] * self.num_states
        for world, mass in measure.items():
            for index in self.column(world):
                out[index] += mass
        return tuple(out)

    def settle(self, portfolio: Sequence[Fraction], world: World) -> Fraction:
        """``(P^T u)(world)``: the payoff of the clique-local portfolio ``u`` in ``world``."""
        return sum((portfolio[index] for index in self.column(world)), Fraction(0))

    # -- fact collapse ------------------------------------------------------ #

    def restrict(self, clique: int, keep: Callable[[Row], bool]) -> "SemanticFactorGraph":
        """Drop the rows of one clique table that an established fact rules out.

        The world set can only shrink.  An emptied table raises
        ``FactualContradiction``.
        """
        tables = list(self.tables)
        tables[clique] = tuple(row for row in self.tables[clique] if keep(row))
        return SemanticFactorGraph(self.alphabet_sizes, self.cliques, tuple(tables))


@dataclass(frozen=True, slots=True)
class PricedWorld:
    world: World
    value: Fraction


class CliqueAdditiveOracle:
    """Exact optimization of ``sum_k psi_k(proj_k(world))`` over all worlds.

    The problem is posed to Z3 as weighted MaxSMT with exact rational weights:
    one Boolean per (variable, symbol), one selector per clique row, and a soft
    clause per row whose weight is the row's excess over the cheapest row of
    its clique.  The optimum's value is recomputed from the returned world in
    ``Fraction`` arithmetic; Z3 is relied on for the optimality claim only.
    """

    def __init__(self, graph: SemanticFactorGraph) -> None:
        self.graph = graph
        self.calls = 0
        self.seconds = 0.0
        self._symbol = [
            [z3.Bool(f"x{v}_{a}") for a in range(size)] for v, size in enumerate(graph.alphabet_sizes)
        ]
        self._selector: list[z3.BoolRef] = []
        hard: list[z3.BoolRef] = []
        for symbols in self._symbol:
            hard.append(z3.PbEq([(s, 1) for s in symbols], 1))
        for k, table in enumerate(graph.tables):
            selectors = []
            for r, row in enumerate(table):
                selector = z3.Bool(f"s{k}_{r}")
                literals = [self._symbol[v][value] for v, value in zip(graph.cliques[k], row)]
                hard.append(selector == z3.And(*literals))
                selectors.append(selector)
            hard.append(z3.Or(*selectors))
            self._selector.extend(selectors)
        self._hard = hard
        solver = z3.Solver()
        solver.add(*hard)
        self._feasibility = solver

    def _world(self, model: z3.ModelRef) -> World:
        world = []
        for symbols in self._symbol:
            chosen = [a for a, s in enumerate(symbols) if z3.is_true(model.eval(s, model_completion=True))]
            if len(chosen) != 1:
                raise RuntimeError("Z3 model does not assign exactly one symbol per variable")
            world.append(chosen[0])
        result = tuple(world)
        if not self.graph.contains(result):
            raise RuntimeError("Z3 model is not a world of the factor graph")
        return result

    def any_world(self) -> World | None:
        """Some world of the graph, or ``None`` when the world set is empty."""
        start = time.perf_counter()
        try:
            if self._feasibility.check() != z3.sat:
                return None
            return self._world(self._feasibility.model())
        finally:
            self.calls += 1
            self.seconds += time.perf_counter() - start

    def world_through(self, state: int) -> World | None:
        """Some world that projects onto clique state ``state``, or ``None`` if none does."""
        start = time.perf_counter()
        try:
            if self._feasibility.check(self._selector[state]) != z3.sat:
                return None
            return self._world(self._feasibility.model())
        finally:
            self.calls += 1
            self.seconds += time.perf_counter() - start

    def value(self, psi: Sequence[Fraction], world: World) -> Fraction:
        return sum((psi[index] for index in self.graph.column(world)), Fraction(0))

    def minimize(self, psi: Sequence[Fraction]) -> PricedWorld:
        """A world attaining ``min over worlds of sum_k psi[state_k(world)]``."""
        if len(psi) != self.graph.num_states:
            raise ValueError("psi must have one entry per clique state")
        start = time.perf_counter()
        try:
            optimizer = z3.Optimize()
            optimizer.add(*self._hard)
            for k in range(self.graph.num_cliques):
                states = self.graph.state_range(k)
                cheapest = min(psi[i] for i in states)
                for i in states:
                    excess = psi[i] - cheapest
                    if excess > 0:
                        optimizer.add_soft(
                            z3.Not(self._selector[i]), f"{excess.numerator}/{excess.denominator}"
                        )
            if optimizer.check() != z3.sat:
                raise FactualContradiction("the factor graph has no world (K_fact)")
            world = self._world(optimizer.model())
            return PricedWorld(world, self.value(psi, world))
        finally:
            self.calls += 1
            self.seconds += time.perf_counter() - start

    def maximize(self, psi: Sequence[Fraction]) -> PricedWorld:
        """A world attaining the maximum."""
        best = self.minimize([-v for v in psi])
        return PricedWorld(best.world, -best.value)
