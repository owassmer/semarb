"""Grounded N4 Rulebook Compiler and Governance-Aware Amendment Workspace (Wave 2C).

Compiles universal ``ContractProgram`` specifications (spanning prediction markets,
ISDA credit events, SEC/M&A covenants, exchange settlement rules, and statutory
amendments) into exact ``N4`` clique verdict tables, ``SemanticFactorGraph``
admissible world spaces, and verified ``ClashMarket`` instances.

Also provides ``GovernanceWorkspace`` for incremental amendment invalidation:
patching one governing section recomputes ONLY contracts whose transitive
section dependency closure includes the modified section, reusing cached
compiled clique tables for every untouched contract.
"""

from __future__ import annotations

from dataclasses import dataclass
import itertools
import time
from typing import Mapping, Sequence

from semarb.core.clash_duality import ClashMarket, Instrument, OrderBookLadder
from semarb.core.epistemic import (
    FactualContradiction,
    N4,
    PayoffInterval,
    guard,
    op_norm,
    override,
    world_payoff,
)
from semarb.core.factor_graph import SemanticFactorGraph, World

from .ir import (
    AmendmentPatch,
    AtomPred,
    ClauseExpr,
    ClauseKind,
    ContractProgram,
    FactVar,
    FactVarKind,
)


@dataclass(frozen=True, slots=True)
class CompiledContract:
    """Exact compiled local N4 verdict and payoff table for one contract."""

    contract_id: str
    domain: str
    root_section_id: str
    dependency_sections: tuple[str, ...]
    dependency_hashes: tuple[tuple[str, str], ...]
    var_names: tuple[str, ...]
    table_rows: tuple[tuple[int, ...], ...]
    verdicts: tuple[N4, ...]
    payoffs: tuple[PayoffInterval, ...]
    k_rule_rows: int
    u_gap_rows: int
    compile_seconds: float
    compilation_key: tuple

    def verdict_map(self) -> dict[tuple[int, ...], N4]:
        return dict(zip(self.table_rows, self.verdicts))

    def payoff_map(self) -> dict[tuple[int, ...], PayoffInterval]:
        return dict(zip(self.table_rows, self.payoffs))


@dataclass(frozen=True, slots=True)
class CompilationReceipt:
    """Auditable receipt recording exact section hashes, dependencies, and feasibility witness."""

    contract_ids: tuple[str, ...]
    var_names: tuple[str, ...]
    var_schema: tuple[FactVar, ...]
    section_hashes: tuple[tuple[str, str], ...]
    contract_dependencies: tuple[tuple[str, tuple[str, ...]], ...]
    k_rule_counts: tuple[tuple[str, int], ...]
    feasible_world: World
    total_seconds: float

    def decode_world(self, world: World) -> dict[str, str]:
        """Map an integer factor-graph world tuple back to human-readable variable labels."""
        if len(world) != len(self.var_schema):
            raise ValueError(f"world length {len(world)} != schema length {len(self.var_schema)}")
        return {fv.name: fv.labels[sym] for fv, sym in zip(self.var_schema, world)}


@dataclass(frozen=True, slots=True)
class InvalidationReceipt:
    """Exact record of incremental contract invalidation caused by one governance amendment."""

    patch_id: str
    target_section_id: str
    invalidated_contracts: tuple[str, ...]
    reused_contracts: tuple[str, ...]
    verdict_changes: tuple[tuple[str, int], ...]
    payoff_changes: tuple[tuple[str, int], ...]
    world_space_effect: str
    recompiled_seconds: float

    @property
    def cache_hit_rate(self) -> float:
        total = len(self.invalidated_contracts) + len(self.reused_contracts)
        return 1.0 if total == 0 else len(self.reused_contracts) / total


class RulebookCompiler:
    """Exact algebraic compiler from typed ``ContractProgram``s to ``ClashMarket``s."""

    @staticmethod
    def dependency_closure(program: ContractProgram) -> tuple[tuple[str, ...], tuple[str, ...]]:
        """Return sorted ``(transitively_referenced_sections, referenced_fact_vars)``.

        Detects cyclic ``RefClause`` graphs and missing section/variable references.
        """
        visited: set[str] = set()
        active: list[str] = []
        ref_vars: set[str] = set()

        def visit(sec_id: str) -> None:
            if sec_id in active:
                cycle = " -> ".join(active[active.index(sec_id):] + [sec_id])
                raise ValueError(f"cyclic section reference in {program.contract_id}: {cycle}")
            if sec_id in visited:
                return
            if sec_id not in program._section_map:
                raise ValueError(f"unknown referenced section {sec_id!r} in {program.contract_id}")
            active.append(sec_id)
            sec = program.section(sec_id)
            ref_vars.update(sec.body.referenced_vars())
            for child_sec in sorted(sec.body.referenced_sections()):
                visit(child_sec)
            active.pop()
            visited.add(sec_id)

        visit(program.root_section_id)
        unknown_vars = ref_vars - set(program._var_map.keys())
        if unknown_vars:
            raise ValueError(
                f"contract {program.contract_id} references undeclared FactVars: {sorted(unknown_vars)}"
            )
        return tuple(sorted(visited)), tuple(sorted(ref_vars))

    @staticmethod
    def dependency_hashes(program: ContractProgram) -> tuple[tuple[str, str], ...]:
        dep_secs, _ = RulebookCompiler.dependency_closure(program)
        return tuple((sid, program.section(sid).content_hash()) for sid in dep_secs)

    @staticmethod
    def compilation_key(program: ContractProgram, constraints: Sequence[AtomPred] = ()) -> tuple:
        sections, variables = RulebookCompiler.dependency_closure(program)
        return (
            program.contract_id, program.domain, program.root_section_id,
            tuple((sid, program.section(sid).content_hash()) for sid in sections),
            tuple(program._var_map[name] for name in variables),
            program.venue_map, program.settlement, tuple(constraints),
        )

    @classmethod
    def eval_expr(
        cls,
        expr: ClauseExpr,
        program: ContractProgram,
        assignment: Mapping[str, int],
        _active: frozenset[str] = frozenset(),
    ) -> N4:
        """Exact Lean-aligned ``N4`` evaluation of one ``ClauseExpr`` in one world."""
        kind = expr.kind
        if kind is ClauseKind.CONST:
            assert expr.verdict is not None
            return expr.verdict
        if kind is ClauseKind.ASSERT_IF:
            assert expr.pred is not None and expr.verdict is not None
            return expr.verdict if expr.pred.evaluate(assignment, program._var_map) else N4.uGap
        if kind is ClauseKind.GUARD:
            assert expr.pred is not None and expr.left is not None
            fires = expr.pred.evaluate(assignment, program._var_map)
            return guard(fires, cls.eval_expr(expr.left, program, assignment, _active))
        if kind is ClauseKind.OP_NORM:
            assert expr.left is not None and expr.right is not None
            return op_norm(
                cls.eval_expr(expr.left, program, assignment, _active),
                cls.eval_expr(expr.right, program, assignment, _active),
            )
        if kind is ClauseKind.OVERRIDE:
            assert expr.left is not None and expr.right is not None
            return override(
                cls.eval_expr(expr.left, program, assignment, _active),
                cls.eval_expr(expr.right, program, assignment, _active),
            )
        if kind is ClauseKind.REF:
            assert expr.ref_section is not None
            if expr.ref_section in _active:
                raise ValueError(f"cyclic section reference to {expr.ref_section!r}")
            if expr.ref_section not in program._section_map:
                raise ValueError(f"unknown referenced section {expr.ref_section!r}")
            sec = program.section(expr.ref_section)
            return cls.eval_expr(sec.body, program, assignment, _active | {expr.ref_section})
        raise ValueError(f"unknown ClauseKind {kind}")

    @classmethod
    def eval_n4(cls, program: ContractProgram, assignment: Mapping[str, int]) -> N4:
        """Evaluate the root section of ``program`` under ``assignment``."""
        root = program.section(program.root_section_id)
        return cls.eval_expr(root.body, program, assignment, frozenset({program.root_section_id}))

    @classmethod
    def eval_payoff(cls, program: ContractProgram, assignment: Mapping[str, int]) -> PayoffInterval:
        """Evaluate pre-collapse ``phi(rho(R(world)))`` for ``program`` under ``assignment``."""
        return world_payoff(cls.eval_n4(program, assignment), program.venue_map, program.settlement)

    @classmethod
    def compile_contract(
        cls,
        program: ContractProgram,
        *,
        local_constraints: Sequence[AtomPred] = (),
    ) -> CompiledContract:
        """Compile one ``ContractProgram`` into its exact local clique verdict/payoff table."""
        t0 = time.perf_counter()
        dep_secs, var_names = cls.dependency_closure(program)
        dep_hashes = tuple((sid, program.section(sid).content_hash()) for sid in dep_secs)
        var_set = set(var_names)
        applicable_constraints = [c for c in local_constraints if c.referenced_vars() <= var_set]

        if not var_names:
            assign: dict[str, int] = {}
            if any(not c.evaluate(assign, program._var_map) for c in applicable_constraints):
                raise FactualContradiction(f"constraints eliminate all worlds for {program.contract_id}")
            v = cls.eval_n4(program, assign)
            p = world_payoff(v, program.venue_map, program.settlement)
            return CompiledContract(
                contract_id=program.contract_id,
                domain=program.domain,
                root_section_id=program.root_section_id,
                dependency_sections=dep_secs,
                dependency_hashes=dep_hashes,
                var_names=(),
                table_rows=((),),
                verdicts=(v,),
                payoffs=(p,),
                k_rule_rows=int(v is N4.kRule),
                u_gap_rows=int(v is N4.uGap),
                compile_seconds=time.perf_counter() - t0,
                compilation_key=cls.compilation_key(program, applicable_constraints),
            )

        alphabets = [range(program._var_map[name].alphabet_size) for name in var_names]
        rows: list[tuple[int, ...]] = []
        verdicts: list[N4] = []
        payoffs: list[PayoffInterval] = []
        k_rule_rows = 0
        u_gap_rows = 0

        for row in itertools.product(*alphabets):
            assign = dict(zip(var_names, row))
            if applicable_constraints and not all(
                c.evaluate(assign, program._var_map) for c in applicable_constraints
            ):
                continue
            v = cls.eval_n4(program, assign)
            rows.append(row)
            verdicts.append(v)
            payoffs.append(world_payoff(v, program.venue_map, program.settlement))
            if v is N4.kRule:
                k_rule_rows += 1
            elif v is N4.uGap:
                u_gap_rows += 1

        if not rows:
            raise FactualContradiction(
                f"local factual constraints eliminate all assignments for {program.contract_id}"
            )

        return CompiledContract(
            contract_id=program.contract_id,
            domain=program.domain,
            root_section_id=program.root_section_id,
            dependency_sections=dep_secs,
            dependency_hashes=dep_hashes,
            var_names=var_names,
            table_rows=tuple(rows),
            verdicts=tuple(verdicts),
            payoffs=tuple(payoffs),
            k_rule_rows=k_rule_rows,
            u_gap_rows=u_gap_rows,
            compile_seconds=time.perf_counter() - t0,
            compilation_key=cls.compilation_key(program, applicable_constraints),
        )

    @classmethod
    def compile_market(
        cls,
        programs: Sequence[ContractProgram],
        books: Sequence[OrderBookLadder],
        *,
        fact_constraints: Sequence[AtomPred] = (),
        compiled_cache: Mapping[str, CompiledContract] | None = None,
    ) -> tuple[ClashMarket, CompilationReceipt]:
        """Compile a multi-contract rulebook portfolio into an exact ``ClashMarket``.

        Shared ``FactVar`` names across contracts are checked for identical definitions,
        cross-contract factual constraints become exact clique filters / constraint
        cliques, and global feasibility is verified via the factor-graph oracle.
        """
        t0 = time.perf_counter()
        if not programs:
            raise ValueError("compile_market requires at least one ContractProgram")
        if len(programs) != len(books):
            raise ValueError("programs and books must have equal length")

        # 1. Merge and type-check unified variable schema across all contracts.
        seen_ids: set[str] = set()
        merged_schema: dict[str, FactVar] = {}
        compiled_list: list[CompiledContract] = []
        active_vars: set[str] = set()

        for prog in programs:
            if prog.contract_id in seen_ids:
                raise ValueError(f"duplicate contract_id {prog.contract_id!r}")
            seen_ids.add(prog.contract_id)
            for fv in prog.fact_vars:
                existing = merged_schema.get(fv.name)
                if existing is not None and existing != fv:
                    raise ValueError(
                        f"conflicting FactVar schema for {fv.name!r}: {existing} vs {fv}"
                    )
                merged_schema[fv.name] = fv
            cc = compiled_cache.get(prog.contract_id) if compiled_cache is not None else None
            if cc is None or cc.compilation_key != cls.compilation_key(prog):
                cc = cls.compile_contract(prog)
            compiled_list.append(cc)
            active_vars.update(cc.var_names)

        # Validate fact constraints against merged schema.
        for fc in fact_constraints:
            fc_vars = fc.referenced_vars()
            missing = fc_vars - set(merged_schema.keys())
            if missing:
                raise ValueError(f"fact_constraint references undeclared FactVars: {sorted(missing)}")
            active_vars.update(fc_vars)

        # Handle purely constant portfolios with a single unary dummy variable.
        if not active_vars:
            dummy = FactVar("__const__", FactVarKind.ENUM, ("const",))
            merged_schema[dummy.name] = dummy
            active_vars.add(dummy.name)

        var_names = tuple(sorted(active_vars))
        var_schema = tuple(merged_schema[name] for name in var_names)
        var_index = {name: idx for idx, name in enumerate(var_names)}
        alphabet_sizes = tuple(fv.alphabet_size for fv in var_schema)

        # 2. Construct cliques: deduplicate scopes across contracts and constraints.
        scope_to_clique: dict[tuple[int, ...], int] = {}
        clique_scopes: list[tuple[int, ...]] = []
        clique_tables: list[tuple[tuple[int, ...], ...]] = []

        def ensure_clique(scope_var_names: tuple[str, ...]) -> int:
            idx_scope = tuple(sorted(var_index[name] for name in scope_var_names))
            if idx_scope in scope_to_clique:
                return scope_to_clique[idx_scope]
            ordered_names = tuple(var_names[i] for i in idx_scope)
            # Filter local table by all fact_constraints whose scope lies inside this clique.
            scope_set = set(ordered_names)
            local_fcs = [fc for fc in fact_constraints if fc.referenced_vars() <= scope_set]
            full_rows = itertools.product(*(range(alphabet_sizes[i]) for i in idx_scope))
            kept_rows = tuple(
                row for row in full_rows
                if not local_fcs or all(fc.evaluate(dict(zip(ordered_names, row)), merged_schema) for fc in local_fcs)
            )
            if not kept_rows:
                raise FactualContradiction(f"fact constraints eliminate all rows on clique {ordered_names}")
            cid = len(clique_scopes)
            scope_to_clique[idx_scope] = cid
            clique_scopes.append(idx_scope)
            clique_tables.append(kept_rows)
            return cid

        contract_cliques: list[int] = []
        for cc in compiled_list:
            c_vars = cc.var_names if cc.var_names else (var_names[0],)
            contract_cliques.append(ensure_clique(c_vars))

        # Add dedicated cliques for cross-contract or remaining fact constraints.
        for fc in fact_constraints:
            fc_vars = tuple(sorted(fc.referenced_vars()))
            if not fc_vars:
                if not fc.evaluate({}, merged_schema):
                    raise FactualContradiction("constant fact constraint is false (K_fact)")
                continue
            ensure_clique(fc_vars)

        # Ensure every variable in var_names is covered.
        covered = set().union(*clique_scopes) if clique_scopes else set()
        for idx, name in enumerate(var_names):
            if idx not in covered:
                ensure_clique((name,))

        graph = SemanticFactorGraph(alphabet_sizes, tuple(clique_scopes), tuple(clique_tables))

        # 3. Verify global feasibility (detect K_fact across cliques).
        feasible = graph.oracle().any_world()
        if feasible is None:
            raise FactualContradiction("compiled factor graph admits no globally consistent world (K_fact)")

        # 4. Attach Instruments aligned precisely with SemanticFactorGraph's sorted clique tables.
        instruments: list[Instrument] = []
        all_sec_hashes: dict[str, str] = {}
        contract_deps: list[tuple[str, tuple[str, ...]]] = []
        k_rule_counts: list[tuple[str, int]] = []

        for prog, book, cc, cid in zip(programs, books, compiled_list, contract_cliques):
            for sid, h in cc.dependency_hashes:
                all_sec_hashes[f"{prog.contract_id}:{sid}"] = h
            contract_deps.append((prog.contract_id, cc.dependency_sections))

            table = graph.tables[cid]
            if not cc.var_names:
                # Constant contract broadcast across the attached clique's rows.
                const_verdict = cc.verdicts[0]
                verdicts_for_clique = tuple(const_verdict for _ in table)
            else:
                vmap = cc.verdict_map()
                # Note: cc.var_names is already sorted alphabetically, and idx_scope is sorted
                # by var_index which follows sorted var_names — verify order explicitly.
                clique_var_names = tuple(var_names[v] for v in graph.cliques[cid])
                if clique_var_names == cc.var_names:
                    verdicts_for_clique = tuple(vmap[row] for row in table)
                else:
                    pos = [clique_var_names.index(vn) for vn in cc.var_names]
                    verdicts_for_clique = tuple(vmap[tuple(row[p] for p in pos)] for row in table)

            k_rule_counts.append((prog.contract_id, sum(1 for v in verdicts_for_clique if v is N4.kRule)))
            instruments.append(
                Instrument.from_rulebook(
                    prog.contract_id,
                    cid,
                    verdicts_for_clique,
                    prog.venue_map,
                    prog.settlement,
                    book,
                )
            )

        market = ClashMarket(graph, tuple(instruments))
        receipt = CompilationReceipt(
            contract_ids=tuple(p.contract_id for p in programs),
            var_names=var_names,
            var_schema=var_schema,
            section_hashes=tuple(sorted(all_sec_hashes.items())),
            contract_dependencies=tuple(contract_deps),
            k_rule_counts=tuple(k_rule_counts),
            feasible_world=feasible,
            total_seconds=time.perf_counter() - t0,
        )
        return market, receipt


class GovernanceWorkspace:
    """Governance-aware rulebook repository with incremental amendment invalidation.

    Tracks registered contracts, their content-hashed section dependencies,
    cached compiled clique tables, and global factual constraints. Applying an
    ``AmendmentPatch`` recompiles ONLY the minimal invalidated contract set
    whose transitive dependency closure includes the amended section.
    """

    def __init__(self, fact_constraints: Sequence[AtomPred] = ()) -> None:
        self._programs: dict[str, ContractProgram] = {}
        self._books: dict[str, OrderBookLadder] = {}
        self._compiled: dict[str, CompiledContract] = {}
        self._cache_by_key: dict[tuple, CompiledContract] = {}
        self._section_index: dict[str, set[str]] = {}
        self._fact_constraints: list[AtomPred] = list(fact_constraints)
        self.total_compilations: int = 0
        self.total_cache_hits: int = 0

    @property
    def contract_ids(self) -> tuple[str, ...]:
        return tuple(self._programs.keys())

    @property
    def fact_constraints(self) -> tuple[AtomPred, ...]:
        return tuple(self._fact_constraints)

    def program(self, contract_id: str) -> ContractProgram:
        return self._programs[contract_id]

    def book(self, contract_id: str) -> OrderBookLadder:
        return self._books[contract_id]

    def compiled_contract(self, contract_id: str) -> CompiledContract:
        return self._compiled[contract_id]

    def _compile_or_reuse(self, program: ContractProgram) -> CompiledContract:
        key = RulebookCompiler.compilation_key(program)
        if key in self._cache_by_key:
            cc = self._cache_by_key[key]
            self.total_cache_hits += 1
        else:
            cc = RulebookCompiler.compile_contract(program)
            self._cache_by_key[key] = cc
            self.total_compilations += 1
        return cc

    def register_contract(self, program: ContractProgram, book: OrderBookLadder) -> CompiledContract:
        cc = self._compile_or_reuse(program)
        # Remove old reverse-index entries if replacing an existing contract.
        if program.contract_id in self._compiled:
            for sid in self._compiled[program.contract_id].dependency_sections:
                if sid in self._section_index:
                    self._section_index[sid].discard(program.contract_id)

        self._programs[program.contract_id] = program
        self._books[program.contract_id] = book
        self._compiled[program.contract_id] = cc
        for sid in cc.dependency_sections:
            self._section_index.setdefault(sid, set()).add(program.contract_id)
        return cc

    def update_book(self, contract_id: str, book: OrderBookLadder) -> None:
        if contract_id not in self._programs:
            raise KeyError(f"unknown contract_id {contract_id!r}")
        self._books[contract_id] = book

    def add_fact_constraint(self, constraint: AtomPred) -> None:
        self._fact_constraints.append(constraint)

    def remove_fact_constraint(self, index: int) -> AtomPred:
        """Retract an over-restrictive factual assumption, explicitly widening ``Omega``."""
        return self._fact_constraints.pop(index)

    def apply_amendment(self, patch: AmendmentPatch) -> InvalidationReceipt:
        """Apply a governance amendment and recompile ONLY invalidated contracts."""
        t0 = time.perf_counter()
        target = patch.target_section_id
        candidate_affected = set(self._section_index.get(target, set()))

        invalidated: list[str] = []
        reused: list[str] = []
        verdict_changes: list[tuple[str, int]] = []
        payoff_changes: list[tuple[str, int]] = []

        saw_widened = False
        saw_narrowed = False
        saw_shifted = False

        for cid in sorted(self._programs.keys()):
            old_prog = self._programs[cid]
            old_cc = self._compiled[cid]
            new_prog = old_prog.with_amendment(patch)
            self._programs[cid] = new_prog

            if cid not in candidate_affected:
                # Even if an unreferenced section changed, active dependency closure is untouched.
                reused.append(cid)
                self.total_cache_hits += 1
                continue

            if RulebookCompiler.compilation_key(new_prog) == old_cc.compilation_key:
                reused.append(cid)
                self.total_cache_hits += 1
                continue

            new_cc = self._compile_or_reuse(new_prog)

            # Update reverse index.
            for sid in old_cc.dependency_sections:
                if sid in self._section_index:
                    self._section_index[sid].discard(cid)
            for sid in new_cc.dependency_sections:
                self._section_index.setdefault(sid, set()).add(cid)
            self._compiled[cid] = new_cc
            invalidated.append(cid)

            # Classify row-level verdict and payoff-box changes (lifting across added/removed variables!).
            union_vars = tuple(sorted(set(old_cc.var_names) | set(new_cc.var_names)))
            old_vmap = old_cc.verdict_map()
            old_pmap = old_cc.payoff_map()
            new_vmap = new_cc.verdict_map()
            new_pmap = new_cc.payoff_map()
            old_idx = [union_vars.index(v) for v in old_cc.var_names]
            new_idx = [union_vars.index(v) for v in new_cc.var_names]

            v_diff = 0
            p_diff = 0
            if not union_vars:
                o_v, n_v = old_cc.verdicts[0], new_cc.verdicts[0]
                o_p, n_p = old_cc.payoffs[0], new_cc.payoffs[0]
                v_diff = int(o_v != n_v)
                p_diff = int(o_p != n_p)
                if o_p != n_p:
                    if o_p.issubset(n_p):
                        saw_widened = True
                    elif n_p.issubset(o_p):
                        saw_narrowed = True
                    else:
                        saw_shifted = True
            else:
                alphs = [range(new_prog._var_map[v].alphabet_size) for v in union_vars]
                for urow in itertools.product(*alphs):
                    orow = tuple(urow[i] for i in old_idx)
                    nrow = tuple(urow[i] for i in new_idx)
                    o_v = old_vmap[orow]
                    n_v = new_vmap[nrow]
                    o_p = old_pmap[orow]
                    n_p = new_pmap[nrow]
                    if o_v != n_v:
                        v_diff += 1
                    if o_p != n_p:
                        p_diff += 1
                        if o_p.issubset(n_p):
                            saw_widened = True
                        elif n_p.issubset(o_p):
                            saw_narrowed = True
                        else:
                            saw_shifted = True

            verdict_changes.append((cid, v_diff))
            payoff_changes.append((cid, p_diff))

        if saw_shifted or (saw_widened and saw_narrowed):
            effect = "payoff_shifted"
        elif saw_widened:
            effect = "payoff_widened"
        elif saw_narrowed:
            effect = "payoff_narrowed"
        else:
            effect = "unchanged"

        return InvalidationReceipt(
            patch_id=patch.patch_id,
            target_section_id=target,
            invalidated_contracts=tuple(invalidated),
            reused_contracts=tuple(reused),
            verdict_changes=tuple(verdict_changes),
            payoff_changes=tuple(payoff_changes),
            world_space_effect=effect,
            recompiled_seconds=time.perf_counter() - t0,
        )

    def compile_market(
        self,
        contract_ids: Sequence[str] | None = None,
    ) -> tuple[ClashMarket, CompilationReceipt]:
        """Assemble a ``ClashMarket`` using cached compiled contracts (0 verdict recomputation)."""
        ids = tuple(self._programs.keys()) if contract_ids is None else tuple(contract_ids)
        progs = [self._programs[cid] for cid in ids]
        books = [self._books[cid] for cid in ids]
        return RulebookCompiler.compile_market(
            progs,
            books,
            fact_constraints=self._fact_constraints,
            compiled_cache=self._compiled,
        )
