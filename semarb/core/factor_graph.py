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

import heapq
import time
import math
from dataclasses import dataclass, field
from fractions import Fraction
from types import MappingProxyType
from typing import Callable, Iterable, Mapping, Sequence

import z3

from .epistemic import FactualContradiction, Number, as_fraction

__all__ = [
    "World", "SemanticFactorGraph", "PricedWorld", "CliqueAdditiveOracle",
    "PricingBound", "verify_pricing_bound",
    "BranchLeaf", "BranchBoundCertificate", "verify_branch_bound",
    "MergedGraphMap", "RefinementCandidate",
]

World = tuple[int, ...]
Row = tuple[int, ...]
_UNSET = object()
_DEFAULT_VE_BUDGET = 65_536


@dataclass(frozen=True, slots=True)
class _Separator:
    """Rows grouped by one pair of cliques' shared assignment."""

    left: int
    right: int
    assignments: tuple[Row, ...]
    left_groups: tuple[tuple[int, ...], ...]
    right_groups: tuple[tuple[int, ...], ...]


@dataclass(frozen=True, slots=True)
class PricingBound:
    """An exact feasible dual of the pairwise local-polytope relaxation.

    Each separator message is added to its left clique and subtracted from
    its right clique. Messages cancel on every global world, so the sum of
    the reparameterized clique minima is a certified lower bound. It need
    not be the relaxation optimum or the global optimum. Verification needs
    only these rational messages and the immutable graph, never a solver.

    ``cursor`` records the next separator index so callers can continue
    bounded refinement explicitly via ``warm_start`` without mutating the graph.
    """

    objective: tuple[Fraction, ...]
    messages: tuple[tuple[Fraction, ...], ...]
    lower_bound: Fraction
    updates: int
    seconds: float
    cursor: int = 0


@dataclass(frozen=True, slots=True)
class _VEStep:
    """One compiled variable-elimination bucket step."""

    var: int
    out_scope: tuple[int, ...]
    out_index: Mapping[Row, int]
    input_ids: tuple[int, ...]
    groups: tuple[tuple[tuple, ...], ...]


@dataclass(frozen=True, slots=True)
class _VEPlan:
    """Precompiled structural min-sum variable-elimination plan for a graph."""

    unsatisfiable: bool
    steps: tuple[_VEStep, ...]
    scalar_steps: tuple[int, ...]
    sample_world: World | None
    max_bag_size: int
    total_entries: int


@dataclass(frozen=True, slots=True)
class BranchLeaf:
    """One unresolved subproblem in a branch-and-bound partition."""

    fixed: tuple[tuple[int, int], ...]
    bound: PricingBound


@dataclass(frozen=True, slots=True)
class BranchBoundCertificate:
    """Exact certified lower bound over a variable-branching partition.

    Once solved or pruned leaves leave the open queue, the global lower bound
    is ``min(incumbent_value, min(leaf.bound.lower_bound for leaf in open_leaves))``
    (or solely the open-leaf minimum when no incumbent has been recorded yet).
    """

    objective: tuple[Fraction, ...]
    lower_bound: Fraction
    incumbent_world: World | None
    incumbent_value: Fraction | None
    open_leaves: tuple[BranchLeaf, ...]
    pruned_infeasible: tuple[tuple[tuple[int, int], ...], ...]
    nodes_expanded: int
    seconds: float


@dataclass(frozen=True, slots=True)
class MergedGraphMap:
    """Exact world-preserving clique-merge refinement of a factor graph.

    Joining a subset of cliques into one exact joint table preserves the global
    world set ``Omega`` identically while strictly tightening the pairwise
    local-polytope relaxation whenever the merged cliques cover a frustrated
    cycle or higher-order interaction.
    """

    original: SemanticFactorGraph
    refined: SemanticFactorGraph
    merged_cliques: tuple[int, ...]
    merged_clique_index: int
    kept_clique_map: tuple[tuple[int, int], ...]
    _row_sources: tuple[tuple[int, ...], ...]

    def lift_objective(self, psi: Sequence[Number]) -> tuple[Fraction, ...]:
        """Map any clique-additive objective ``psi`` onto an exact equivalent on ``refined``."""
        objective = tuple(as_fraction(v) for v in psi)
        if len(objective) != self.original.num_states:
            raise ValueError("psi needs one value per clique state of the original graph")
        lifted: list[Fraction] = []
        for orig_k, _ in self.kept_clique_map:
            start, stop = self.original.state_range(orig_k).start, self.original.state_range(orig_k).stop
            lifted.extend(objective[start:stop])
        for sources in self._row_sources:
            lifted.append(sum((objective[idx] for idx in sources), Fraction(0)))
        return tuple(lifted)


@dataclass(frozen=True, slots=True)
class RefinementCandidate:
    """Evaluated higher-order clique-merge refinement candidate ranked by bound gain per time."""

    cliques: tuple[int, ...]
    merged_table_size: int
    bound_gain: Fraction
    refined_bound: PricingBound
    seconds: float
    merged_map: MergedGraphMap

    @property
    def gain_per_second(self) -> float:
        return float(self.bound_gain) / max(self.seconds, 1e-9)


@dataclass(frozen=True, slots=True)
class SemanticFactorGraph:
    alphabet_sizes: tuple[int, ...]
    cliques: tuple[tuple[int, ...], ...]
    tables: tuple[tuple[Row, ...], ...]
    _offsets: tuple[int, ...] = field(init=False, repr=False, compare=False)
    _row_index: tuple[Mapping[Row, int], ...] = field(init=False, repr=False, compare=False)
    _bound_oracle: CliqueAdditiveOracle | None = field(default=None, init=False, repr=False, compare=False)
    _separator_cache: tuple[_Separator, ...] | None = field(default=None, init=False, repr=False, compare=False)
    _ve_plan_cache: object = field(default=_UNSET, init=False, repr=False, compare=False)

    def __post_init__(self) -> None:
        sizes = tuple(self.alphabet_sizes)
        cliques = tuple(tuple(c) for c in self.cliques)
        tables = tuple(tuple(tuple(r) for r in t) for t in self.tables)
        if any(isinstance(s, bool) or not isinstance(s, int) or s < 1 for s in sizes):
            raise ValueError("every alphabet needs at least one symbol")
        if not cliques or len(cliques) != len(tables):
            raise ValueError("need one table per clique and at least one clique")
        covered: set[int] = set()
        for clique, table in zip(cliques, tables):
            if not clique or len(set(clique)) != len(clique):
                raise ValueError(f"clique {clique} must list distinct variables")
            if any(type(v) is not int or not 0 <= v < len(sizes) for v in clique):
                raise ValueError(f"clique {clique} names an unknown variable")
            covered.update(clique)
            if not table:
                raise FactualContradiction(f"clique {clique} has no admissible assignment (K_fact)")
            for row in table:
                if len(row) != len(clique) or any(
                    type(value) is not int or not 0 <= value < sizes[v] for v, value in zip(clique, row)
                ):
                    raise ValueError(f"row {row} is not an assignment of clique {clique}")
        if covered != set(range(len(sizes))):
            raise ValueError("the cliques must cover every variable")
        tables = tuple(tuple(sorted(set(table))) for table in tables)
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
            self, "_row_index", tuple(MappingProxyType({row: i for i, row in enumerate(t)}) for t in tables)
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
        self._validate_clique(clique)
        return self._offsets[clique] + self._row_index[clique][tuple(row)]

    def state_range(self, clique: int) -> range:
        self._validate_clique(clique)
        return range(self._offsets[clique], self._offsets[clique + 1])

    def _validate_clique(self, clique: int) -> None:
        if type(clique) is not int or not 0 <= clique < self.num_cliques:
            raise ValueError("unknown clique")

    def states(self) -> Iterable[tuple[int, Row]]:
        for k, table in enumerate(self.tables):
            for row in table:
                yield k, row

    # -- worlds ------------------------------------------------------------- #

    def project(self, world: World, clique: int) -> Row:
        self._validate_clique(clique)
        return tuple(world[v] for v in self.cliques[clique])

    def contains(self, world: World) -> bool:
        if len(world) != len(self.alphabet_sizes):
            return False
        if any(type(value) is not int or not 0 <= value < size for value, size in zip(world, self.alphabet_sizes)):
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
            if type(mass) is not Fraction:
                raise TypeError("measure masses must be exact Fractions")
            for index in self.column(world):
                out[index] += mass
        return tuple(out)

    def settle(self, portfolio: Sequence[Fraction], world: World) -> Fraction:
        """``(P^T u)(world)``: the payoff of the clique-local portfolio ``u`` in ``world``."""
        if len(portfolio) != self.num_states or any(type(v) is not Fraction for v in portfolio):
            raise ValueError("portfolio needs one exact Fraction per clique state")
        return sum((portfolio[index] for index in self.column(world)), Fraction(0))

    # -- structural region expansion (clique merging) ---------------------- #

    def merge_cliques(
        self, clique_indices: Sequence[int], *, max_table_size: int | None = None,
    ) -> MergedGraphMap:
        """Join ``clique_indices`` into one exact joint clique, preserving ``Omega`` identically."""
        chosen = tuple(dict.fromkeys(clique_indices))
        if len(chosen) < 2:
            raise ValueError("merge_cliques requires at least two distinct cliques")
        for k in chosen:
            self._validate_clique(k)
        chosen_set = set(chosen)

        # Sequentially hash-join the selected clique tables on shared variables.
        cur_vars: list[int] = []
        # Each entry tracks (row_tuple_in_cur_vars, tuple_of_original_global_state_indices).
        combined: list[tuple[Row, tuple[int, ...]]] = [((), ())]
        for k in chosen:
            sc = self.cliques[k]
            base = self._offsets[k]
            rows = self.tables[k]
            pos_existing = {u: i for i, u in enumerate(cur_vars)}
            shared = [(i, pos_existing[u]) for i, u in enumerate(sc) if u in pos_existing]
            new_indices = [i for i, u in enumerate(sc) if u not in pos_existing]
            next_vars = cur_vars + [sc[i] for i in new_indices]
            if not shared:
                if max_table_size is not None and len(combined) * len(rows) > max_table_size:
                    raise ValueError("merged clique table exceeds max_table_size")
                nxt = [
                    (r1 + r2, src1 + (base + r_idx,))
                    for r1, src1 in combined
                    for r_idx, r2 in enumerate(rows)
                ]
            else:
                by_sh: dict[Row, list[tuple[Row, int]]] = {}
                for r_idx, r2 in enumerate(rows):
                    skey = tuple(r2[i] for i, _ in shared)
                    by_sh.setdefault(skey, []).append((tuple(r2[i] for i in new_indices), base + r_idx))
                nxt = []
                for r1, src1 in combined:
                    skey = tuple(r1[j] for _, j in shared)
                    matches = by_sh.get(skey)
                    if matches:
                        if max_table_size is not None and len(nxt) + len(matches) > max_table_size:
                            raise ValueError("merged clique table exceeds max_table_size")
                        for tail, g_idx in matches:
                            nxt.append((r1 + tail, src1 + (g_idx,)))
            combined = nxt
            cur_vars = next_vars
            if not combined:
                raise FactualContradiction("merged clique region has no admissible assignment (K_fact)")

        # Canonicalize merged clique variable order and sort merged rows to match SemanticFactorGraph.
        merged_scope = tuple(sorted(cur_vars))
        perm = tuple(cur_vars.index(u) for u in merged_scope)
        reordered = sorted((tuple(row[p] for p in perm), src) for row, src in combined)
        merged_table = tuple(row for row, _ in reordered)
        row_sources = tuple(src for _, src in reordered)

        new_cliques: list[tuple[int, ...]] = []
        new_tables: list[tuple[Row, ...]] = []
        kept_map: list[tuple[int, int]] = []
        for k in range(self.num_cliques):
            if k not in chosen_set:
                kept_map.append((k, len(new_cliques)))
                new_cliques.append(self.cliques[k])
                new_tables.append(self.tables[k])
        merged_idx = len(new_cliques)
        new_cliques.append(merged_scope)
        new_tables.append(merged_table)
        refined = SemanticFactorGraph(self.alphabet_sizes, tuple(new_cliques), tuple(new_tables))
        return MergedGraphMap(
            original=self,
            refined=refined,
            merged_cliques=chosen,
            merged_clique_index=merged_idx,
            kept_clique_map=tuple(kept_map),
            _row_sources=row_sources,
        )

    def propose_merges(
        self,
        psi: Sequence[Number],
        base_bound: PricingBound | None = None,
        *,
        max_cycle_len: int = 5,
        max_candidates: int = 8,
        max_table_size: int = 2048,
        max_updates: int = 100,
    ) -> tuple[RefinementCandidate, ...]:
        """Discover small cyclic/overlapping clique regions and rank them by exact bound gain."""
        objective = tuple(as_fraction(v) for v in psi)
        if base_bound is None:
            base_bound = self.lower_bound(objective, max_updates=max_updates)

        # Build clique-overlap adjacency from separators.
        adj: list[set[int]] = [set() for _ in range(self.num_cliques)]
        for sep in self._separators():
            adj[sep.left].add(sep.right)
            adj[sep.right].add(sep.left)

        # Collect shortest chordless cycles (length 3..max_cycle_len) and overlapping pairs.
        candidate_sets: list[tuple[int, ...]] = []
        seen_sets: set[tuple[int, ...]] = set()
        for start in range(self.num_cliques):
            # BFS for short cycles rooted at start using cliques >= start.
            queue: list[tuple[int, tuple[int, ...]]] = [(start, (start,))]
            while queue and len(candidate_sets) < max_candidates * 4:
                node, path = queue.pop(0)
                for nxt in sorted(adj[node]):
                    if nxt == start and len(path) >= 3:
                        key = tuple(sorted(path))
                        if key not in seen_sets:
                            seen_sets.add(key)
                            candidate_sets.append(key)
                    elif len(path) < max_cycle_len and nxt > start and nxt not in path:
                        queue.append((nxt, path + (nxt,)))
        if len(candidate_sets) < max_candidates:
            for sep in self._separators():
                key = (sep.left, sep.right)
                if key not in seen_sets:
                    seen_sets.add(key)
                    candidate_sets.append(key)

        evaluated: list[RefinementCandidate] = []
        for cliques in candidate_sets[: max_candidates * 2]:
            t0 = time.perf_counter()
            try:
                merged_map = self.merge_cliques(cliques, max_table_size=max_table_size)
            except (ValueError, FactualContradiction):
                continue
            lifted = merged_map.lift_objective(objective)
            try:
                refined_bound = merged_map.refined.lower_bound(lifted, max_updates=max_updates)
            except FactualContradiction:
                continue
            elapsed = time.perf_counter() - t0
            gain = refined_bound.lower_bound - base_bound.lower_bound
            evaluated.append(RefinementCandidate(
                cliques=cliques,
                merged_table_size=len(merged_map.refined.tables[merged_map.merged_clique_index]),
                bound_gain=gain,
                refined_bound=refined_bound,
                seconds=elapsed,
                merged_map=merged_map,
            ))
        evaluated.sort(key=lambda c: (c.bound_gain, c.gain_per_second), reverse=True)
        return tuple(evaluated[:max_candidates])

    # -- graph-owned pricing ----------------------------------------------- #

    def oracle(self) -> CliqueAdditiveOracle:
        """The exact pricing state belonging to this immutable graph snapshot."""
        oracle = self._bound_oracle
        if oracle is None:
            oracle = CliqueAdditiveOracle(self)
            object.__setattr__(self, "_bound_oracle", oracle)
        return oracle

    def fresh_oracle(self) -> CliqueAdditiveOracle:
        """Independent pricing state for checking a submitted certificate."""
        return CliqueAdditiveOracle(self)

    def z3_oracle(self) -> CliqueAdditiveOracle:
        """Independent Z3 MaxSMT pricing state for cross-checking structural VE."""
        return CliqueAdditiveOracle(self, _force_z3=True)

    def _ve_plan(self, max_entries: int = _DEFAULT_VE_BUDGET) -> _VEPlan | None:
        """Compiled exact bucket-elimination plan, or ``None`` if induced work exceeds budget."""
        if max_entries == _DEFAULT_VE_BUDGET and self._ve_plan_cache is not _UNSET:
            return self._ve_plan_cache  # type: ignore[return-value]
        plan = _compile_ve_plan(self, max_entries)
        if max_entries == _DEFAULT_VE_BUDGET:
            object.__setattr__(self, "_ve_plan_cache", plan)
        return plan

    def _separators(self) -> tuple[_Separator, ...]:
        if self._separator_cache is not None:
            return self._separator_cache
        separators = []
        for left in range(self.num_cliques):
            for right in range(left + 1, self.num_cliques):
                shared = tuple(v for v in self.cliques[left] if v in self.cliques[right])
                if not shared:
                    continue
                grouped = []
                for clique in (left, right):
                    positions = tuple(self.cliques[clique].index(v) for v in shared)
                    groups: dict[Row, list[int]] = {}
                    for row in self.tables[clique]:
                        assignment = tuple(row[p] for p in positions)
                        groups.setdefault(assignment, []).append(self.state_index(clique, row))
                    grouped.append(groups)
                assignments = tuple(sorted(grouped[0].keys() | grouped[1].keys()))
                if not grouped[0].keys() & grouped[1].keys():
                    raise FactualContradiction("clique projections have no common assignment (K_fact)")
                separators.append(_Separator(
                    left, right, assignments,
                    tuple(tuple(grouped[0].get(a, ())) for a in assignments),
                    tuple(tuple(grouped[1].get(a, ())) for a in assignments),
                ))
        result = tuple(separators)
        object.__setattr__(self, "_separator_cache", result)
        return result

    def lower_bound(
        self, psi: Sequence[Number], *, max_updates: int = 100,
        time_limit_seconds: float | None = None,
        warm_start: PricingBound | None = None,
    ) -> PricingBound:
        """Refine an exact lower bound without waiting for global optimization.

        ``max_updates`` bounds the number of separator-coordinate updates;
        each touches only its two clique tables. The initial read of the
        objective and certificate construction are linear in their inputs.
        An optional elapsed-time budget is checked between atomic updates,
        not advertised as a hard real-time deadline for arbitrary rationals.

        Min-marginal averaging maximizes the two-clique dual block. A finite
        transfer also handles separator assignments absent on one side.
        Every completed update preserves a feasible dual and cannot lower
        the bound. Continuation state is passed explicitly via ``warm_start``,
        keeping this immutable graph free of cross-objective side effects.
        """
        if type(max_updates) is not int or max_updates < 0:
            raise ValueError("max_updates must be a non-negative integer")
        if time_limit_seconds is not None and (
            not math.isfinite(time_limit_seconds) or time_limit_seconds < 0
        ):
            raise ValueError("time limit must be finite and non-negative")
        started = time.perf_counter()
        objective = tuple(as_fraction(v) for v in psi)
        if len(objective) != self.num_states:
            raise ValueError("psi must have one entry per clique state")
        separators = self._separators()
        cursor = 0
        if warm_start is not None:
            if not isinstance(warm_start, PricingBound):
                raise TypeError("warm_start must be a PricingBound")
            if type(warm_start.cursor) is not int or warm_start.cursor < 0:
                raise ValueError("warm_start cursor must be a non-negative integer")
            if len(warm_start.messages) != len(separators):
                raise ValueError("warm_start messages do not match this graph's separators")
            messages = []
            for sep, msg in zip(separators, warm_start.messages):
                if len(msg) != len(sep.assignments) or any(type(v) is not Fraction for v in msg):
                    raise ValueError("warm_start messages must be exact vectors of the required length")
                messages.append(list(msg))
            if separators:
                cursor = warm_start.cursor % len(separators)
        else:
            messages = [[Fraction(0)] * len(s.assignments) for s in separators]
        adjusted = _reparameterize(self, objective, messages)
        minima = [min(adjusted[i] for i in self.state_range(k)) for k in range(self.num_cliques)]
        zero_minima = [min(objective[i] for i in self.state_range(k)) for k in range(self.num_cliques)]
        if sum(minima, Fraction(0)) < sum(zero_minima, Fraction(0)):
            messages = [[Fraction(0)] * len(s.assignments) for s in separators]
            adjusted, minima = list(objective), zero_minima
            cursor = 0
        updates = 0
        cycle_changed = False
        while separators and updates < max_updates:
            if time_limit_seconds is not None and time.perf_counter() - started >= time_limit_seconds:
                break
            e = cursor
            separator = separators[e]
            left_min = [min(adjusted[i] for i in group) if group else None for group in separator.left_groups]
            right_min = [min(adjusted[i] for i in group) if group else None for group in separator.right_groups]
            target = min(l + r for l, r in zip(left_min, right_min) if l is not None and r is not None) / 2
            for a, (left, right) in enumerate(zip(left_min, right_min)):
                delta = (right - left) / 2 if left is not None and right is not None else (
                    target - left if left is not None else right - target
                )
                if delta:
                    cycle_changed = True
                    messages[e][a] += delta
                    for i in separator.left_groups[a]:
                        adjusted[i] += delta
                    for i in separator.right_groups[a]:
                        adjusted[i] -= delta
            for k in (separator.left, separator.right):
                minima[k] = min(adjusted[i] for i in self.state_range(k))
            updates += 1
            cursor = (cursor + 1) % len(separators)
            if updates % len(separators) == 0:
                if not cycle_changed:
                    break
                cycle_changed = False
        frozen_messages = tuple(tuple(m) for m in messages)
        return PricingBound(
            objective, frozen_messages, sum(minima, Fraction(0)), updates,
            time.perf_counter() - started, cursor=cursor,
        )

    def branch_and_bound_lower_bound(
        self,
        psi: Sequence[Number],
        *,
        max_nodes: int = 32,
        updates_per_node: int = 20,
    ) -> BranchBoundCertificate:
        """Tighten a certified lower bound via variable branching with incumbent tracking.

        Every open leaf carries a verified ``PricingBound`` over its restricted
        subgraph; solved leaves update the global incumbent ``U``. The returned
        lower bound is ``min(U, min_{open b} L_b)`` so removing solved leaves
        can never overstate the global bound.
        """
        if type(max_nodes) is not int or max_nodes < 0:
            raise ValueError("max_nodes must be a non-negative integer")
        if type(updates_per_node) is not int or updates_per_node < 0:
            raise ValueError("updates_per_node must be a non-negative integer")
        started = time.perf_counter()
        objective = tuple(as_fraction(v) for v in psi)
        if len(objective) != self.num_states:
            raise ValueError("psi must have one entry per clique state")

        def restrict_for(fixed: tuple[tuple[int, int], ...]) -> tuple[SemanticFactorGraph, tuple[Fraction, ...]] | None:
            fixed_map = dict(fixed)
            new_tables = []
            sub_psi: list[Fraction] = []
            for k, (clique, table) in enumerate(zip(self.cliques, self.tables)):
                base = self.state_range(k)[0]
                kept_rows = []
                for idx, row in enumerate(table):
                    if all(row[p] == fixed_map[v] for p, v in enumerate(clique) if v in fixed_map):
                        kept_rows.append(row)
                        sub_psi.append(objective[base + idx])
                if not kept_rows:
                    return None
                new_tables.append(tuple(kept_rows))
            return SemanticFactorGraph(self.alphabet_sizes, self.cliques, tuple(new_tables)), tuple(sub_psi)

        def decode_candidate(sub_graph: SemanticFactorGraph, sub_bound: PricingBound) -> World | None:
            adjusted = _reparameterize(sub_graph, sub_bound.objective, sub_bound.messages)
            assigned: dict[int, int] = {}
            for k, (clique, table) in enumerate(zip(sub_graph.cliques, sub_graph.tables)):
                base = sub_graph.state_range(k)[0]
                best_idx = min(range(len(table)), key=lambda idx: adjusted[base + idx])
                row = table[best_idx]
                for p, v in enumerate(clique):
                    prev = assigned.get(v)
                    if prev is not None and prev != row[p]:
                        return None
                    assigned[v] = row[p]
            if len(assigned) != len(self.alphabet_sizes):
                return None
            world = tuple(assigned[v] for v in range(len(self.alphabet_sizes)))
            return world if self.contains(world) else None

        incumbent_world: World | None = None
        incumbent_value: Fraction | None = None
        pruned_infeasible: list[tuple[tuple[int, int], ...]] = []
        heap: list[tuple[Fraction, int, tuple[tuple[int, int], ...], SemanticFactorGraph, PricingBound]] = []
        counter = 0

        try:
            root_bound = self.lower_bound(objective, max_updates=updates_per_node)
        except FactualContradiction:
            raise FactualContradiction("the factor graph has no world (K_fact)")

        cand = decode_candidate(self, root_bound)
        if cand is not None:
            incumbent_world = cand
            incumbent_value = self.settle(objective, cand)

        if incumbent_value is None or root_bound.lower_bound < incumbent_value:
            heapq.heappush(heap, (root_bound.lower_bound, counter, (), self, root_bound))
            counter += 1

        expanded = 0
        while heap and expanded < max_nodes:
            lb, _, fixed, sub_graph, sub_bound = heapq.heappop(heap)
            if incumbent_value is not None and lb >= incumbent_value:
                break
            fixed_vars = {v for v, _ in fixed}
            unfixed = [v for v in range(len(self.alphabet_sizes)) if v not in fixed_vars]
            if not unfixed:
                world = tuple(dict(fixed)[v] for v in range(len(self.alphabet_sizes)))
                if self.contains(world):
                    val = self.settle(objective, world)
                    if incumbent_value is None or val < incumbent_value:
                        incumbent_world, incumbent_value = world, val
                else:
                    pruned_infeasible.append(fixed)
                continue
            # Pick unfixed variable appearing in the most cliques (tie-break smallest index).
            branch_var = max(unfixed, key=lambda v: (sum(1 for c in self.cliques if v in c), -v))
            expanded += 1
            for sym in range(self.alphabet_sizes[branch_var]):
                child_fixed = tuple(sorted(fixed + ((branch_var, sym),)))
                restricted = restrict_for(child_fixed)
                if restricted is None:
                    pruned_infeasible.append(child_fixed)
                    continue
                child_graph, child_psi = restricted
                try:
                    child_bound = child_graph.lower_bound(child_psi, max_updates=updates_per_node)
                except FactualContradiction:
                    pruned_infeasible.append(child_fixed)
                    continue
                cand = decode_candidate(child_graph, child_bound)
                if cand is not None:
                    val = self.settle(objective, cand)
                    if incumbent_value is None or val < incumbent_value:
                        incumbent_world, incumbent_value = cand, val
                if incumbent_value is not None and child_bound.lower_bound >= incumbent_value:
                    continue
                heapq.heappush(heap, (child_bound.lower_bound, counter, child_fixed, child_graph, child_bound))
                counter += 1

        open_leaves = tuple(
            BranchLeaf(fixed, bound)
            for _, _, fixed, _, bound in sorted(heap, key=lambda item: item[2])
        )
        if not open_leaves and incumbent_value is None:
            raise FactualContradiction("the factor graph has no world (K_fact)")
        candidates = [leaf.bound.lower_bound for leaf in open_leaves]
        if incumbent_value is not None:
            candidates.append(incumbent_value)
        global_lb = min(candidates)
        return BranchBoundCertificate(
            objective=objective,
            lower_bound=global_lb,
            incumbent_world=incumbent_world,
            incumbent_value=incumbent_value,
            open_leaves=open_leaves,
            pruned_infeasible=tuple(pruned_infeasible),
            nodes_expanded=expanded,
            seconds=time.perf_counter() - started,
        )

    # -- fact collapse ------------------------------------------------------ #

    def restrict(self, clique: int, keep: Callable[[Row], bool]) -> "SemanticFactorGraph":
        """Drop the rows of one clique table that an established fact rules out.

        The world set can only shrink.  An emptied table raises
        ``FactualContradiction``.
        """
        tables = list(self.tables)
        self._validate_clique(clique)
        tables[clique] = tuple(row for row in self.tables[clique] if keep(row))
        return SemanticFactorGraph(self.alphabet_sizes, self.cliques, tuple(tables))


def _reparameterize(
    graph: SemanticFactorGraph, objective: Sequence[Fraction], messages: Sequence[Sequence[Fraction]],
) -> list[Fraction]:
    separators = graph._separators()
    if len(messages) != len(separators):
        raise ValueError("one message vector is required per separator")
    adjusted = list(objective)
    for separator, message in zip(separators, messages):
        if len(message) != len(separator.assignments) or any(type(v) is not Fraction for v in message):
            raise ValueError("separator messages must be exact vectors of the required length")
        for amount, left, right in zip(message, separator.left_groups, separator.right_groups):
            for i in left:
                adjusted[i] += amount
            for i in right:
                adjusted[i] -= amount
    return adjusted


def verify_pricing_bound(graph: SemanticFactorGraph, psi: Sequence[Number], bound: PricingBound) -> None:
    """Check a relaxation dual directly, without a global optimization call."""
    objective = tuple(as_fraction(v) for v in psi)
    if len(objective) != graph.num_states or bound.objective != objective:
        raise ValueError("pricing bound is for a different objective")
    if any(type(v) is not Fraction for v in bound.objective) or type(bound.lower_bound) is not Fraction:
        raise ValueError("pricing bound must contain exact rational values")
    adjusted = _reparameterize(graph, objective, bound.messages)
    value = sum((min(adjusted[i] for i in graph.state_range(k)) for k in range(graph.num_cliques)), Fraction(0))
    if value != bound.lower_bound:
        raise ValueError("lower bound does not equal the dual objective")


def verify_branch_bound(
    graph: SemanticFactorGraph, psi: Sequence[Number], cert: BranchBoundCertificate,
) -> None:
    """Independently check an incumbent-aware branch-and-bound lower bound."""
    objective = tuple(as_fraction(v) for v in psi)
    if len(objective) != graph.num_states or cert.objective != objective:
        raise ValueError("branch-and-bound certificate is for a different objective")
    if type(cert.lower_bound) is not Fraction:
        raise ValueError("lower bound must be an exact Fraction")
    if cert.incumbent_world is not None:
        if type(cert.incumbent_value) is not Fraction:
            raise ValueError("incumbent value must be an exact Fraction")
        if not graph.contains(cert.incumbent_world):
            raise ValueError("incumbent world is globally inadmissible")
        if graph.settle(objective, cert.incumbent_world) != cert.incumbent_value:
            raise ValueError("incumbent value does not match global settlement")
        if cert.lower_bound > cert.incumbent_value:
            raise ValueError("global lower bound cannot exceed the incumbent")
    elif cert.incumbent_value is not None:
        raise ValueError("incumbent value supplied without a feasible world")
    if not cert.open_leaves and cert.incumbent_value is None:
        raise ValueError("certificate must contain at least one open leaf or feasible incumbent")

    def subproblem(fixed: tuple[tuple[int, int], ...]) -> tuple[SemanticFactorGraph, tuple[Fraction, ...]] | None:
        fixed_map = dict(fixed)
        if len(fixed_map) != len(fixed):
            raise ValueError("duplicate variable assignment in branch leaf")
        for v, sym in fixed:
            if type(v) is not int or not 0 <= v < len(graph.alphabet_sizes):
                raise ValueError("unknown variable in branch leaf")
            if type(sym) is not int or not 0 <= sym < graph.alphabet_sizes[v]:
                raise ValueError("invalid symbol in branch leaf")
        new_tables, sub_psi = [], []
        for k, (clique, table) in enumerate(zip(graph.cliques, graph.tables)):
            base = graph.state_range(k)[0]
            kept = []
            for idx, row in enumerate(table):
                if all(row[p] == fixed_map[v] for p, v in enumerate(clique) if v in fixed_map):
                    kept.append(row)
                    sub_psi.append(objective[base + idx])
            if not kept:
                return None
            new_tables.append(tuple(kept))
        return SemanticFactorGraph(graph.alphabet_sizes, graph.cliques, tuple(new_tables)), tuple(sub_psi)

    candidates: list[Fraction] = []
    if cert.incumbent_value is not None:
        candidates.append(cert.incumbent_value)
    for leaf in cert.open_leaves:
        sub = subproblem(leaf.fixed)
        if sub is None:
            raise ValueError("open leaf is locally empty")
        sub_graph, sub_psi = sub
        verify_pricing_bound(sub_graph, sub_psi, leaf.bound)
        candidates.append(leaf.bound.lower_bound)
    for fixed in cert.pruned_infeasible:
        sub = subproblem(fixed)
        if sub is not None:
            try:
                sub[0]._separators()
            except FactualContradiction:
                continue
            raise ValueError("pruned infeasible leaf is not locally contradictory")
    if cert.lower_bound > min(candidates):
        raise ValueError("lower bound exceeds min(incumbent, open leaves)")


def _compile_ve_plan(graph: SemanticFactorGraph, max_entries: int) -> _VEPlan | None:
    """Compile a sparse exact min-sum variable-elimination plan using min-fill ordering."""
    n_vars = len(graph.alphabet_sizes)
    adj: list[set[int]] = [set() for _ in range(n_vars)]
    for clique in graph.cliques:
        for u in clique:
            for w in clique:
                if u != w:
                    adj[u].add(w)
    remaining = set(range(n_vars))
    order: list[int] = []
    while remaining:
        best_v = min(
            remaining,
            key=lambda v: (
                sum(1 for a in adj[v] for b in adj[v] if a < b and b not in adj[a]),
                len(adj[v]),
                v,
            ),
        )
        order.append(best_v)
        nbrs = list(adj[best_v])
        for i in range(len(nbrs)):
            for j in range(i + 1, len(nbrs)):
                adj[nbrs[i]].add(nbrs[j])
                adj[nbrs[j]].add(nbrs[i])
        for u in nbrs:
            adj[u].discard(best_v)
        remaining.remove(best_v)

    # Each active factor is (factor_id, scope_tuple, list_of_valid_rows).
    active: list[tuple[int, tuple[int, ...], tuple[Row, ...]]] = [
        (k, graph.cliques[k], graph.tables[k]) for k in range(graph.num_cliques)
    ]
    next_id = graph.num_cliques
    steps: list[_VEStep] = []
    scalar_steps: list[int] = []
    max_bag = 0
    total_entries = 0

    for step_idx, v in enumerate(order):
        bucket = [f for f in active if v in f[1]]
        active = [f for f in active if v not in f[1]]
        if not bucket:
            return None
        scope_set: set[int] = set()
        for _, sc, _ in bucket:
            scope_set.update(sc)
        scope_set.discard(v)
        out_scope = tuple(sorted(scope_set))
        max_bag = max(max_bag, len(out_scope) + 1)

        # Sequentially join sparse valid rows across factors in this bucket.
        cur_vars: list[int] = []
        # Each entry in combined is (row_tuple, src_indices_list).
        combined: list[tuple[Row, tuple[int, ...]]] = [((), ())]
        input_ids = tuple(fid for fid, _, _ in bucket)
        for _, sc, rows in bucket:
            pos_existing = {u: i for i, u in enumerate(cur_vars)}
            shared = [(i, pos_existing[u]) for i, u in enumerate(sc) if u in pos_existing]
            new_indices = [i for i, u in enumerate(sc) if u not in pos_existing]
            next_vars = cur_vars + [sc[i] for i in new_indices]
            if not shared:
                if len(combined) * len(rows) > max_entries:
                    return None
                nxt = [
                    (k1 + r2, src1 + (r_idx,))
                    for k1, src1 in combined
                    for r_idx, r2 in enumerate(rows)
                ]
            else:
                by_sh: dict[Row, list[tuple[Row, int]]] = {}
                for r_idx, r2 in enumerate(rows):
                    skey = tuple(r2[i] for i, _ in shared)
                    by_sh.setdefault(skey, []).append((tuple(r2[i] for i in new_indices), r_idx))
                nxt = []
                for k1, src1 in combined:
                    skey = tuple(k1[j] for _, j in shared)
                    matches = by_sh.get(skey)
                    if matches:
                        if len(nxt) + len(matches) > max_entries:
                            return None
                        for tail, r_idx in matches:
                            nxt.append((k1 + tail, src1 + (r_idx,)))
            combined = nxt
            cur_vars = next_vars
            if not combined:
                return _VEPlan(True, (), (), None, max_bag, total_entries)

        total_entries += len(combined)
        if total_entries > max_entries:
            return None

        v_pos = cur_vars.index(v)
        out_pos = [cur_vars.index(u) for u in out_scope]
        out_rows_list: list[Row] = []
        out_index: dict[Row, int] = {}
        grouped: list[list[tuple]] = []
        arity = len(input_ids)
        for row, src_tuple in combined:
            okey = tuple(row[i] for i in out_pos)
            oidx = out_index.get(okey)
            if oidx is None:
                oidx = len(out_rows_list)
                out_index[okey] = oidx
                out_rows_list.append(okey)
                grouped.append([])
            v_val = row[v_pos]
            if arity == 1:
                grouped[oidx].append((v_val, src_tuple[0]))
            elif arity == 2:
                grouped[oidx].append((v_val, src_tuple[0], src_tuple[1]))
            elif arity == 3:
                grouped[oidx].append((v_val, src_tuple[0], src_tuple[1], src_tuple[2]))
            else:
                grouped[oidx].append((v_val, src_tuple))

        steps.append(_VEStep(
            var=v,
            out_scope=out_scope,
            out_index=MappingProxyType(out_index),
            input_ids=input_ids,
            groups=tuple(tuple(g) for g in grouped),
        ))
        if out_scope:
            active.append((next_id, out_scope, tuple(out_rows_list)))
        else:
            scalar_steps.append(step_idx)
        next_id += 1

    # Reconstruct one valid sample world directly from choice 0 at each step.
    assign: dict[int, int] = {}
    for step in reversed(steps):
        okey = tuple(assign[u] for u in step.out_scope)
        oidx = step.out_index[okey]
        assign[step.var] = step.groups[oidx][0][0]
    sample_world = tuple(assign[i] for i in range(n_vars))
    if not graph.contains(sample_world):
        raise RuntimeError("compiled VE sample world failed membership check")
    return _VEPlan(False, tuple(steps), tuple(scalar_steps), sample_world, max_bag, total_entries)


def _ve_minimize(graph: SemanticFactorGraph, plan: _VEPlan, psi: tuple[Fraction, ...]) -> PricedWorld:
    """Evaluate a compiled VE plan in exact arbitrary-precision integer arithmetic."""
    if plan.unsatisfiable:
        raise FactualContradiction("the factor graph has no world (K_fact)")
    denom = 1
    for value in psi:
        if value.denominator != 1:
            denom = math.lcm(denom, value.denominator)
    psi_int = [value.numerator * (denom // value.denominator) for value in psi]
    num_cliques = graph.num_cliques
    tables: list[list[int]] = [
        psi_int[graph._offsets[k]: graph._offsets[k + 1]] for k in range(num_cliques)
    ]
    choices: list[list[int]] = []

    for step in plan.steps:
        in_ids = step.input_ids
        arity = len(in_ids)
        groups = step.groups
        n_out = len(groups)
        msg = [0] * n_out
        chosen = [0] * n_out
        if arity == 1:
            t0 = tables[in_ids[0]]
            for oidx, grp in enumerate(groups):
                best_v, i0 = grp[0]
                best_val = t0[i0]
                for idx in range(1, len(grp)):
                    v_val, i0 = grp[idx]
                    val = t0[i0]
                    if val < best_val:
                        best_val, best_v = val, v_val
                msg[oidx] = best_val
                chosen[oidx] = best_v
        elif arity == 2:
            t0, t1 = tables[in_ids[0]], tables[in_ids[1]]
            for oidx, grp in enumerate(groups):
                best_v, i0, i1 = grp[0]
                best_val = t0[i0] + t1[i1]
                for idx in range(1, len(grp)):
                    v_val, i0, i1 = grp[idx]
                    val = t0[i0] + t1[i1]
                    if val < best_val:
                        best_val, best_v = val, v_val
                msg[oidx] = best_val
                chosen[oidx] = best_v
        elif arity == 3:
            t0, t1, t2 = tables[in_ids[0]], tables[in_ids[1]], tables[in_ids[2]]
            for oidx, grp in enumerate(groups):
                best_v, i0, i1, i2 = grp[0]
                best_val = t0[i0] + t1[i1] + t2[i2]
                for idx in range(1, len(grp)):
                    v_val, i0, i1, i2 = grp[idx]
                    val = t0[i0] + t1[i1] + t2[i2]
                    if val < best_val:
                        best_val, best_v = val, v_val
                msg[oidx] = best_val
                chosen[oidx] = best_v
        else:
            in_tables = [tables[fid] for fid in in_ids]
            for oidx, grp in enumerate(groups):
                best_v, idxs = grp[0]
                best_val = sum(t[i] for t, i in zip(in_tables, idxs))
                for idx in range(1, len(grp)):
                    v_val, idxs = grp[idx]
                    val = sum(t[i] for t, i in zip(in_tables, idxs))
                    if val < best_val:
                        best_val, best_v = val, v_val
                msg[oidx] = best_val
                chosen[oidx] = best_v
        tables.append(msg)
        choices.append(chosen)

    total_int = sum(tables[num_cliques + s][0] for s in plan.scalar_steps)
    assign: dict[int, int] = {}
    for step_idx in range(len(plan.steps) - 1, -1, -1):
        step = plan.steps[step_idx]
        okey = tuple(assign[u] for u in step.out_scope)
        assign[step.var] = choices[step_idx][step.out_index[okey]]
    world = tuple(assign[i] for i in range(len(graph.alphabet_sizes)))
    exact_val = graph.settle(psi, world)
    if exact_val != Fraction(total_int, denom):
        raise RuntimeError("compiled VE value disagrees with world settlement")
    return PricedWorld(world, exact_val)


@dataclass(frozen=True, slots=True)
class PricedWorld:
    world: World
    value: Fraction


class CliqueAdditiveOracle:
    """Exact optimization of ``sum_k psi_k(proj_k(world))`` over all worlds.

    Dispatches purely for performance between two mathematically identical
    exact algorithms:
    1. Compiled integer-scaled min-sum variable elimination when the graph's
       induced elimination work stays within budget.
    2. Z3 weighted MaxSMT with exact rational weights for arbitrary high-
       treewidth graphs.

    In both regimes the optimum's value is recomputed directly from the
    returned world in exact ``Fraction`` arithmetic.
    """

    def __init__(self, graph: SemanticFactorGraph, *, _force_z3: bool = False) -> None:
        self._graph = graph
        self.calls = 0
        self.seconds = 0.0
        self._plan = None if _force_z3 else graph._ve_plan()
        self._symbol: list[list[z3.BoolRef]] = []
        self._selector: list[z3.BoolRef] = []
        self._hard: tuple[z3.BoolRef, ...] = ()
        self._feasibility: z3.Solver | None = None
        if self._plan is None:
            self._init_z3()

    def _init_z3(self) -> None:
        graph = self._graph
        self._symbol = [
            [z3.Bool(f"x{v}_{a}") for a in range(size)] for v, size in enumerate(graph.alphabet_sizes)
        ]
        selectors_all: list[z3.BoolRef] = []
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
            selectors_all.extend(selectors)
        self._selector = selectors_all
        self._hard = tuple(hard)
        solver = z3.Solver()
        solver.add(*hard)
        self._feasibility = solver

    @property
    def backend(self) -> str:
        return "ve" if self._plan is not None else "z3"

    @property
    def graph(self) -> SemanticFactorGraph:
        """The immutable graph used to compile this pricing state."""
        return self._graph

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
            if self._plan is not None:
                return None if self._plan.unsatisfiable else self._plan.sample_world
            assert self._feasibility is not None
            status = self._feasibility.check()
            if status == z3.unsat:
                return None
            if status != z3.sat:
                raise RuntimeError(f"world feasibility is unknown: {self._feasibility.reason_unknown()}")
            return self._world(self._feasibility.model())
        finally:
            self.calls += 1
            self.seconds += time.perf_counter() - start

    def world_through(self, state: int) -> World | None:
        """Some world that projects onto clique state ``state``, or ``None`` if none does."""
        start = time.perf_counter()
        try:
            if type(state) is not int or not 0 <= state < self.graph.num_states:
                raise ValueError("unknown clique state")
            if self._plan is not None:
                if self._plan.unsatisfiable:
                    return None
                psi = tuple(Fraction(-1) if i == state else Fraction(0) for i in range(self.graph.num_states))
                best = _ve_minimize(self._graph, self._plan, psi)
                return best.world if best.value == -1 else None
            assert self._feasibility is not None
            status = self._feasibility.check(self._selector[state])
            if status == z3.unsat:
                return None
            if status != z3.sat:
                raise RuntimeError(f"world feasibility is unknown: {self._feasibility.reason_unknown()}")
            return self._world(self._feasibility.model())
        finally:
            self.calls += 1
            self.seconds += time.perf_counter() - start

    def value(self, psi: Sequence[Fraction], world: World) -> Fraction:
        return self.graph.settle(psi, world)

    def minimize(self, psi: Sequence[Fraction]) -> PricedWorld:
        """A world attaining ``min over worlds of sum_k psi[state_k(world)]``."""
        if len(psi) != self.graph.num_states:
            raise ValueError("psi must have one entry per clique state")
        psi_exact = tuple(as_fraction(v) for v in psi)
        start = time.perf_counter()
        try:
            if self._plan is not None:
                return _ve_minimize(self._graph, self._plan, psi_exact)
            optimizer = z3.Optimize()
            optimizer.add(*self._hard)
            for k in range(self.graph.num_cliques):
                states = self.graph.state_range(k)
                cheapest = min(psi_exact[i] for i in states)
                for i in states:
                    excess = psi_exact[i] - cheapest
                    if excess > 0:
                        optimizer.add_soft(
                            z3.Not(self._selector[i]), f"{excess.numerator}/{excess.denominator}"
                        )
            status = optimizer.check()
            if status == z3.unsat:
                raise FactualContradiction("the factor graph has no world (K_fact)")
            if status != z3.sat:
                raise RuntimeError(f"global pricing is unknown: {optimizer.reason_unknown()}")
            world = self._world(optimizer.model())
            return PricedWorld(world, self.value(psi_exact, world))
        finally:
            self.calls += 1
            self.seconds += time.perf_counter() - start

    def maximize(self, psi: Sequence[Fraction]) -> PricedWorld:
        """A world attaining the maximum."""
        best = self.minimize([-v for v in psi])
        return PricedWorld(best.world, -best.value)
