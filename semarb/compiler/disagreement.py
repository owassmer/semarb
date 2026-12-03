"""Exact Rulebook Equivalence Checking and Active Decision-Consequential Disagreement Loop (Wave 2C).

Implements GPT-6 Pro's semantic-grounding & active disagreement architecture:
1. ``check_program_equivalence``: checks exact world-by-world ``N4`` verdict and
   ``PayoffInterval`` equivalence between two competing interpretations of a
   contract, returning an exact distinguishing witness world whenever they diverge.
2. ``analyze_interpretation_disagreement``: compiles two competing multi-contract
   rulebook hypotheses ``(P_1, C_1)`` and ``(P_2, C_2)`` (including cases where
   ``P_2`` **widens** ``Omega`` by dropping an over-restrictive factual assumption
   or adds a dispute/override exception), solves exact ``V*(P_1)`` and ``V*(P_2)``,
   and cross-evaluates each hypothesis's optimal portfolio ``w_1*`` under ``P_2``
   (and ``w_2*`` under ``P_1``) to expose exact **phantom-profit traps**.
   Prioritized ``SourceInquiryTicket``s are emitted ONLY when the exact economic
   impact exceeds ``materiality_threshold``.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
import hashlib
import itertools
from typing import Sequence

from semarb.core.clash_duality import (
    OrderBookLadder,
    certify_portfolio,
    solve_clash,
)
from semarb.core.epistemic import N4, Number, PayoffInterval, as_fraction
from semarb.core.factor_graph import SemanticFactorGraph

from .compile import RulebookCompiler
from .ir import AtomPred, ContractProgram, FactVar


@dataclass(frozen=True, slots=True)
class EquivalenceResult:
    """Exact verification of whether two ``ContractProgram``s agree on every admissible world."""

    equivalent_n4: bool
    equivalent_payoffs: bool
    worlds_checked: int
    distinguishing_world: dict[str, str] | None
    verdict_1: N4 | None
    verdict_2: N4 | None
    payoff_1: PayoffInterval | None
    payoff_2: PayoffInterval | None
    payoff_relation: str  # "equal", "p1_subset_p2", "p2_subset_p1", "incomparable"


@dataclass(frozen=True, slots=True)
class SourceInquiryTicket:
    """Targeted human/oracle clarification request emitted ONLY for decision-consequential disagreements."""

    ticket_id: str
    contract_ids: tuple[str, ...]
    differing_sections: tuple[str, ...]
    distinguishing_world: dict[str, str]
    reason: str
    economic_impact: Fraction
    phantom_loss_exposure: Fraction
    priority: float


@dataclass(frozen=True, slots=True)
class DisagreementReport:
    """Exact cross-evaluation audit of two competing multi-contract interpretations."""

    arb_value_1: Fraction
    arb_value_2: Fraction
    portfolio_1: tuple[Fraction, ...]
    portfolio_2: tuple[Fraction, ...]
    cross_surplus_1_in_2: Fraction
    cross_surplus_2_in_1: Fraction
    phantom_loss_1_under_2: Fraction
    phantom_loss_2_under_1: Fraction
    surplus_erosion: Fraction
    economic_impact: Fraction
    world_set_relation: str
    differing_contracts: tuple[str, ...]
    differing_sections: tuple[str, ...]
    distinguishing_worlds: tuple[dict[str, str], ...]
    material: bool
    tickets: tuple[SourceInquiryTicket, ...]


def _merge_schemas(programs: Sequence[ContractProgram], constraints: Sequence[AtomPred] = ()) -> dict[str, FactVar]:
    merged: dict[str, FactVar] = {}
    for prog in programs:
        for fv in prog.fact_vars:
            existing = merged.get(fv.name)
            if existing is not None and existing != fv:
                raise ValueError(f"incompatible FactVar schema for {fv.name!r}: {existing} vs {fv}")
            merged[fv.name] = fv
    for fc in constraints:
        missing = fc.referenced_vars() - set(merged.keys())
        if missing:
            raise ValueError(f"constraint references undeclared FactVars: {sorted(missing)}")
    return merged


def check_program_equivalence(
    prog1: ContractProgram,
    prog2: ContractProgram,
    *,
    fact_constraints: Sequence[AtomPred] = (),
) -> EquivalenceResult:
    """Check whether ``prog1`` and ``prog2`` produce identical verdicts and payoff boxes on every admissible world.

    Returns exact distinguishing witness world and payoff containment relation
    (detecting whether one interpretation strictly widens payoff boxes).
    """
    merged = _merge_schemas((prog1, prog2), fact_constraints)
    _, vars1 = RulebookCompiler.dependency_closure(prog1)
    _, vars2 = RulebookCompiler.dependency_closure(prog2)

    scope_set = set(vars1) | set(vars2)
    for fc in fact_constraints:
        scope_set.update(fc.referenced_vars())
    scope_vars = tuple(sorted(scope_set))

    if not scope_vars:
        if any(not fc.evaluate({}, merged) for fc in fact_constraints):
            return EquivalenceResult(True, True, 0, None, None, None, None, None, "equal")
        v1, v2 = RulebookCompiler.eval_n4(prog1, {}), RulebookCompiler.eval_n4(prog2, {})
        p1, p2 = RulebookCompiler.eval_payoff(prog1, {}), RulebookCompiler.eval_payoff(prog2, {})
        if p1 == p2:
            rel = "equal"
        elif p1.issubset(p2):
            rel = "p1_subset_p2"
        elif p2.issubset(p1):
            rel = "p2_subset_p1"
        else:
            rel = "incomparable"
        return EquivalenceResult(
            equivalent_n4=(v1 is v2),
            equivalent_payoffs=(p1 == p2),
            worlds_checked=1,
            distinguishing_world=None if (v1 is v2 and p1 == p2) else {},
            verdict_1=None if (v1 is v2 and p1 == p2) else v1,
            verdict_2=None if (v1 is v2 and p1 == p2) else v2,
            payoff_1=None if (v1 is v2 and p1 == p2) else p1,
            payoff_2=None if (v1 is v2 and p1 == p2) else p2,
            payoff_relation=rel,
        )

    alphabets = [merged[v].alphabet_size for v in scope_vars]
    total_space = 1
    for sz in alphabets:
        total_space *= sz

    eq_n4 = True
    eq_pay = True
    all_p1_sub_p2 = True
    all_p2_sub_p1 = True
    checked = 0
    witness_world: dict[str, str] | None = None
    wit_v1: N4 | None = None
    wit_v2: N4 | None = None
    wit_p1: PayoffInterval | None = None
    wit_p2: PayoffInterval | None = None

    if total_space <= 8192:
        for row in itertools.product(*(range(sz) for sz in alphabets)):
            assign = dict(zip(scope_vars, row))
            if fact_constraints and not all(fc.evaluate(assign, merged) for fc in fact_constraints):
                continue
            checked += 1
            v1 = RulebookCompiler.eval_n4(prog1, assign)
            v2 = RulebookCompiler.eval_n4(prog2, assign)
            p1 = RulebookCompiler.eval_payoff(prog1, assign)
            p2 = RulebookCompiler.eval_payoff(prog2, assign)
            if v1 is not v2:
                eq_n4 = False
            if p1 != p2:
                eq_pay = False
                if not p1.issubset(p2):
                    all_p1_sub_p2 = False
                if not p2.issubset(p1):
                    all_p2_sub_p1 = False
            # Prefer a witness that exhibits payoff divergence; otherwise record first N4 divergence.
            if (p1 != p2 and (witness_world is None or wit_p1 == wit_p2)) or (
                v1 is not v2 and witness_world is None
            ):
                witness_world = {v: merged[v].labels[sym] for v, sym in zip(scope_vars, row)}
                wit_v1, wit_v2, wit_p1, wit_p2 = v1, v2, p1, p2
    else:
        # Factor-graph oracle exact check without full product enumeration when union scope is large.
        # Build cliques over (vars1 | vars2) plus each constraint clique, then search for a disagreeing world.
        idx_map = {v: i for i, v in enumerate(scope_vars)}
        union_prog_vars = tuple(sorted(set(vars1) | set(vars2)))
        prog_scope = tuple(idx_map[v] for v in union_prog_vars)
        prog_rows = tuple(
            itertools.product(*(range(merged[v].alphabet_size) for v in union_prog_vars))
        )
        cliques = [prog_scope]
        tables = [prog_rows]
        for fc in fact_constraints:
            fvars = tuple(sorted(fc.referenced_vars()))
            if not fvars:
                continue
            fscope = tuple(idx_map[v] for v in fvars)
            frows = tuple(
                r for r in itertools.product(*(range(merged[v].alphabet_size) for v in fvars))
                if fc.evaluate(dict(zip(fvars, r)), merged)
            )
            cliques.append(fscope)
            tables.append(frows)
        graph = SemanticFactorGraph(tuple(alphabets), tuple(cliques), tuple(tables))
        oracle = graph.oracle()
        psi_pay = [Fraction(0)] * graph.num_states
        psi_n4 = [Fraction(0)] * graph.num_states
        for local, r in enumerate(graph.tables[0]):
            assign = dict(zip(union_prog_vars, r))
            v1 = RulebookCompiler.eval_n4(prog1, assign)
            v2 = RulebookCompiler.eval_n4(prog2, assign)
            p1 = RulebookCompiler.eval_payoff(prog1, assign)
            p2 = RulebookCompiler.eval_payoff(prog2, assign)
            if p1 != p2:
                psi_pay[local] = Fraction(-1)
                if not p1.issubset(p2):
                    all_p1_sub_p2 = False
                if not p2.issubset(p1):
                    all_p2_sub_p1 = False
            if v1 is not v2:
                psi_n4[local] = Fraction(-1)
        checked = len(graph.tables[0])
        res_pay = oracle.minimize(psi_pay)
        if res_pay is not None and res_pay.value < 0:
            eq_pay = False
            eq_n4 = False
            w = res_pay.world
            assign = dict(zip(scope_vars, w))
            witness_world = {v: merged[v].labels[sym] for v, sym in zip(scope_vars, w)}
            wit_v1 = RulebookCompiler.eval_n4(prog1, assign)
            wit_v2 = RulebookCompiler.eval_n4(prog2, assign)
            wit_p1 = RulebookCompiler.eval_payoff(prog1, assign)
            wit_p2 = RulebookCompiler.eval_payoff(prog2, assign)
        else:
            res_n4 = oracle.minimize(psi_n4)
            if res_n4 is not None and res_n4.value < 0:
                eq_n4 = False
                w = res_n4.world
                assign = dict(zip(scope_vars, w))
                witness_world = {v: merged[v].labels[sym] for v, sym in zip(scope_vars, w)}
                wit_v1 = RulebookCompiler.eval_n4(prog1, assign)
                wit_v2 = RulebookCompiler.eval_n4(prog2, assign)
                wit_p1 = RulebookCompiler.eval_payoff(prog1, assign)
                wit_p2 = RulebookCompiler.eval_payoff(prog2, assign)

    if eq_pay:
        rel = "equal"
    elif all_p1_sub_p2:
        rel = "p1_subset_p2"
    elif all_p2_sub_p1:
        rel = "p2_subset_p1"
    else:
        rel = "incomparable"

    return EquivalenceResult(
        equivalent_n4=eq_n4,
        equivalent_payoffs=eq_pay,
        worlds_checked=checked,
        distinguishing_world=witness_world,
        verdict_1=wit_v1,
        verdict_2=wit_v2,
        payoff_1=wit_p1,
        payoff_2=wit_p2,
        payoff_relation=rel,
    )


def _classify_world_set_relation(
    merged_schema: dict[str, FactVar],
    constraints_1: Sequence[AtomPred],
    constraints_2: Sequence[AtomPred],
) -> tuple[str, dict[str, str] | None]:
    """Compare admissible world sets induced by ``constraints_1`` vs ``constraints_2``."""
    c_vars = sorted(
        set().union(*(c.referenced_vars() for c in constraints_1), *(c.referenced_vars() for c in constraints_2))
    )
    if not c_vars:
        ok1 = all(c.evaluate({}, merged_schema) for c in constraints_1)
        ok2 = all(c.evaluate({}, merged_schema) for c in constraints_2)
        if ok1 == ok2:
            return "identical", None
        return ("omega2_widens_omega1" if ok2 else "omega1_widens_omega2"), {}

    alphabets = [merged_schema[v].alphabet_size for v in c_vars]
    total = 1
    for sz in alphabets:
        total *= sz
    if total > 8192:
        return ("identical" if tuple(constraints_1) == tuple(constraints_2) else "overlapping_shift"), None

    in1_not2: dict[str, str] | None = None
    in2_not1: dict[str, str] | None = None
    for row in itertools.product(*(range(sz) for sz in alphabets)):
        assign = dict(zip(c_vars, row))
        ok1 = all(c.evaluate(assign, merged_schema) for c in constraints_1)
        ok2 = all(c.evaluate(assign, merged_schema) for c in constraints_2)
        if ok1 and not ok2 and in1_not2 is None:
            in1_not2 = {v: merged_schema[v].labels[sym] for v, sym in zip(c_vars, row)}
        elif ok2 and not ok1 and in2_not1 is None:
            in2_not1 = {v: merged_schema[v].labels[sym] for v, sym in zip(c_vars, row)}
        if in1_not2 is not None and in2_not1 is not None:
            break

    if in1_not2 is None and in2_not1 is None:
        return "identical", None
    if in1_not2 is None and in2_not1 is not None:
        return "omega2_widens_omega1", in2_not1
    if in1_not2 is not None and in2_not1 is None:
        return "omega1_widens_omega2", in1_not2
    return "overlapping_shift", in2_not1


def analyze_interpretation_disagreement(
    programs_1: Sequence[ContractProgram],
    programs_2: Sequence[ContractProgram],
    books: Sequence[OrderBookLadder],
    *,
    constraints_1: Sequence[AtomPred] = (),
    constraints_2: Sequence[AtomPred] = (),
    materiality_threshold: Number = Fraction(1, 1000),
) -> DisagreementReport:
    """Measure the exact decision-consequential economic impact between two competing rulebook models.

    Compiles both candidate models into ``ClashMarket``s, solves exact ``V*(P_1)``
    and ``V*(P_2)``, and cross-certifies each model's optimal portfolio under the
    opposing model to detect phantom-profit traps (including traps caused by
    over-restrictive factual assumptions when ``constraints_2`` widens ``Omega``).

    Emits prioritized ``SourceInquiryTicket``s ONLY when ``economic_impact > materiality_threshold``.
    """
    if len(programs_1) != len(programs_2) or len(programs_1) != len(books):
        raise ValueError("programs_1, programs_2, and books must have matching lengths")
    thresh = as_fraction(materiality_threshold)

    market_1, receipt_1 = RulebookCompiler.compile_market(programs_1, books, fact_constraints=constraints_1)
    market_2, receipt_2 = RulebookCompiler.compile_market(programs_2, books, fact_constraints=constraints_2)

    cert_1 = solve_clash(market_1)
    cert_2 = solve_clash(market_2)

    w1 = cert_1.portfolio
    w2 = cert_2.portfolio
    v1 = cert_1.surplus
    v2 = cert_2.surplus

    # Exact cross-evaluation: what is the true worst-case surplus of w1 if model 2 governs (and vice versa)?
    cross_1_in_2 = certify_portfolio(market_2, w1)
    cross_2_in_1 = certify_portfolio(market_1, w2)

    cs_1_in_2 = cross_1_in_2.surplus
    cs_2_in_1 = cross_2_in_1.surplus

    phantom_loss_1_under_2 = max(Fraction(0), -cs_1_in_2)
    phantom_loss_2_under_1 = max(Fraction(0), -cs_2_in_1)
    surplus_erosion = max(Fraction(0), v1 - cs_1_in_2, v2 - cs_2_in_1)
    economic_impact = max(abs(v1 - v2), surplus_erosion)

    # Identify exact differing contracts, sections, and witness worlds.
    merged_schema = _merge_schemas((*programs_1, *programs_2), (*constraints_1, *constraints_2))
    world_rel, constraint_witness = _classify_world_set_relation(merged_schema, constraints_1, constraints_2)

    differing_contracts: list[str] = []
    differing_sections: list[str] = []
    distinguishing_worlds: list[dict[str, str]] = []

    shared_constraints = tuple(c for c in constraints_1 if c in constraints_2)
    for p1, p2 in zip(programs_1, programs_2):
        eq = check_program_equivalence(p1, p2, fact_constraints=shared_constraints)
        if not eq.equivalent_payoffs or not eq.equivalent_n4:
            differing_contracts.append(p1.contract_id)
            h1 = dict(RulebookCompiler.dependency_hashes(p1))
            h2 = dict(RulebookCompiler.dependency_hashes(p2))
            for sid in sorted(set(h1) | set(h2)):
                if h1.get(sid) != h2.get(sid):
                    differing_sections.append(f"{p1.contract_id}:{sid}")
            if eq.distinguishing_world is not None:
                distinguishing_worlds.append(eq.distinguishing_world)

    # Always include the worst-case adversarial cross-evaluation witness world if it exposes surplus erosion!
    if v1 - cs_1_in_2 > 0:
        w_adv = receipt_2.decode_world(cross_1_in_2.worst_world)
        if w_adv not in distinguishing_worlds:
            distinguishing_worlds.insert(0, w_adv)
    elif v2 - cs_2_in_1 > 0:
        w_adv = receipt_1.decode_world(cross_2_in_1.worst_world)
        if w_adv not in distinguishing_worlds:
            distinguishing_worlds.insert(0, w_adv)
    if constraint_witness is not None and constraint_witness not in distinguishing_worlds:
        distinguishing_worlds.append(constraint_witness)

    material = economic_impact > thresh
    tickets: list[SourceInquiryTicket] = []
    if material:
        max_phantom = max(phantom_loss_1_under_2, phantom_loss_2_under_1)
        if max_phantom > 0:
            reason = "phantom_profit_trap"
        elif world_rel in ("omega2_widens_omega1", "omega1_widens_omega2"):
            reason = "world_widening_exposure"
        elif abs(v1 - v2) > thresh:
            reason = "arb_value_shift"
        else:
            reason = "payoff_box_divergence"

        witness = distinguishing_worlds[0] if distinguishing_worlds else {}
        cids = tuple(differing_contracts) if differing_contracts else tuple(p.contract_id for p in programs_1)
        secs = tuple(sorted(set(differing_sections))) if differing_sections else ("factual_constraints",)
        sig = hashlib.sha256(f"{cids}|{secs}|{witness}|{reason}".encode()).hexdigest()[:12]
        tickets.append(
            SourceInquiryTicket(
                ticket_id=f"inq-{sig}",
                contract_ids=cids,
                differing_sections=secs,
                distinguishing_world=witness,
                reason=reason,
                economic_impact=economic_impact,
                phantom_loss_exposure=max_phantom,
                priority=float(economic_impact + max_phantom),
            )
        )

    return DisagreementReport(
        arb_value_1=v1,
        arb_value_2=v2,
        portfolio_1=w1,
        portfolio_2=w2,
        cross_surplus_1_in_2=cs_1_in_2,
        cross_surplus_2_in_1=cs_2_in_1,
        phantom_loss_1_under_2=phantom_loss_1_under_2,
        phantom_loss_2_under_1=phantom_loss_2_under_1,
        surplus_erosion=surplus_erosion,
        economic_impact=economic_impact,
        world_set_relation=world_rel,
        differing_contracts=tuple(differing_contracts),
        differing_sections=tuple(sorted(set(differing_sections))),
        distinguishing_worlds=tuple(distinguishing_worlds),
        material=material,
        tickets=tuple(tickets),
    )


@dataclass(frozen=True, slots=True)
class CredibleSetAudit:
    """Result of screening a ranked candidate beam against exact decision-consequential disagreement."""

    top_probability: float
    rivals_checked: int
    material_disagreement: bool
    max_economic_impact: Fraction
    max_phantom_loss: Fraction
    reports: tuple[DisagreementReport, ...]
    tickets: tuple[SourceInquiryTicket, ...]


def screen_candidate_beam(
    base_programs: Sequence[ContractProgram],
    target_index: int,
    candidate_programs: Sequence[tuple[float, ContractProgram]],
    books: Sequence[OrderBookLadder],
    *,
    min_rival_prob: float = 0.12,
    fact_constraints: Sequence[AtomPred] = (),
    materiality_threshold: Number = Fraction(1, 1000),
) -> CredibleSetAudit:
    """Screen every plausible rival interpretation in the posterior credible set.

    Compares the top-1 interpretation at ``target_index`` against each rival
    hypothesis whose posterior probability satisfies ``prob >= min_rival_prob``,
    running exact ``analyze_interpretation_disagreement`` on each pair. Emits
    prioritized ``SourceInquiryTicket``s ONLY when at least one plausible rival
    creates material economic impact or phantom-profit risk; skips inquiry
    whenever all plausible rivals are proven economically immaterial.
    """
    if not candidate_programs:
        raise ValueError("screen_candidate_beam requires at least one candidate program")
    if not 0 <= target_index < len(base_programs):
        raise IndexError(f"target_index {target_index} out of range for {len(base_programs)} programs")

    top_prob, top_prog = candidate_programs[0]
    p1 = list(base_programs)
    p1[target_index] = top_prog

    reports: list[DisagreementReport] = []
    tickets: list[SourceInquiryTicket] = []
    max_impact = Fraction(0)
    max_phantom = Fraction(0)

    for prob, rival_prog in candidate_programs[1:]:
        if prob < min_rival_prob:
            continue
        p2 = list(base_programs)
        p2[target_index] = rival_prog
        rep = analyze_interpretation_disagreement(
            p1,
            p2,
            books,
            constraints_1=fact_constraints,
            constraints_2=fact_constraints,
            materiality_threshold=materiality_threshold,
        )
        reports.append(rep)
        if rep.economic_impact > max_impact:
            max_impact = rep.economic_impact
        mp = max(rep.phantom_loss_1_under_2, rep.phantom_loss_2_under_1)
        if mp > max_phantom:
            max_phantom = mp
        if rep.material:
            tickets.extend(rep.tickets)

    tickets.sort(key=lambda t: -t.priority)
    return CredibleSetAudit(
        top_probability=float(top_prob),
        rivals_checked=len(reports),
        material_disagreement=bool(tickets),
        max_economic_impact=max_impact,
        max_phantom_loss=max_phantom,
        reports=tuple(reports),
        tickets=tuple(tickets),
    )
