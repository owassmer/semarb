"""What the desk holds: the order among strata, and what a statement means.

These are `Stratum.flowsTo`, `Basis.stratum`, `Bound.admits`, `inJoint`, `Proposition.holds`,
`Constraint.inEffect`, `Constraint.admits`, `Weights.IsLaw`, `Weights.atMost` and `boxHolds` of
lean/SemArb/Ontology.lean. The strata tables are held to what Lean computes. Lean states the
meaning of a proposition as a proposition of its own, so the functions here that decide one are
its reading in Python, exercised on the recorded cases of tests/test_ontology_cases.py.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction

from semarb.ontology import law
from semarb.ontology.amounts import evaluate
from semarb.ontology.types import Basis, Bound, Instant, Proposition, Relation, Stratum
from semarb.ontology.world import World

RANK = {Stratum.recordObs: 0, Stratum.corpusDecl: 0, Stratum.defEq: 1, Stratum.normConseq: 2, Stratum.queryHyp: 3}


def flows_to(a: Stratum, b: Stratum) -> bool:
    """A statement of stratum `a` may be a premise of a statement of stratum `b`."""
    return a is b or RANK[a] < RANK[b]


def stratum_of(basis) -> Stratum:
    """The stratum a basis rests on."""
    match basis:
        case Basis.record():
            return Stratum.recordObs
        case Basis.declaration():
            return Stratum.corpusDecl
        case Basis.definition():
            return Stratum.defEq
        case Basis.consequence():
            return Stratum.normConseq
    return Stratum.queryHyp


def bound_admits(bound, x: Fraction) -> bool:
    """The bound admits the amount."""
    match bound:
        case Bound.exactly(value):
            return x == value
        case Bound.within(interval):
            return interval.lo <= x <= interval.hi
    return x in bound.values


def in_joint(pieces: Sequence[Sequence[object]], ys: Sequence[Fraction]) -> bool:
    """A joint completion lies in a union of pieces: in one of them, every expression is at most zero."""

    def at_most_zero(expr) -> bool:
        value = evaluate(expr, lambda i: ys[i] if i < len(ys) else None)
        return value is not None and value <= 0

    return any(all(at_most_zero(expr) for expr in piece) for piece in pieces)


def proposition_holds(w: World, now: Instant, proposition) -> bool:
    """The proposition holds in a world at an instant."""
    match proposition:
        case Proposition.fact(fact):
            return w.stated.value(fact.relation, fact.subject) == fact.value
        case Proposition.amount(of, bound):
            value = law.read(w, now, of)
            return value is None or bound_admits(bound, value)
        case Proposition.state(listing, interest, state):
            at = law.state_at(w, now, listing, interest)
            return at is not None and at[0] == state
    completions = [law.completion(w, now, instrument) for instrument in proposition.instruments]
    return any(y is None for y in completions) or in_joint(proposition.pieces, completions)


def in_effect(w: World, constraint, now: Instant) -> bool:
    """A constraint is in effect at an instant: within its valid interval."""
    after_start = constraint.valid_from is None or law.not_after(w, constraint.valid_from, now) is True
    before_end = constraint.valid_until is None or law.not_after(w, now, constraint.valid_until) is True
    return after_start and before_end


def constraint_admits_at(w: World, constraint, now: Instant) -> bool:
    """The constraint admits the world at an instant: out of effect, or one of its alternatives holds."""
    return not in_effect(w, constraint, now) or any(proposition_holds(w, now, p) for p in constraint.alternatives)


def is_law(weights: Sequence[tuple[Fraction, Fraction]]) -> bool:
    """The weights are a law: each is at least zero and they sum to one."""
    return all(weight >= 0 for _, weight in weights) and sum((weight for _, weight in weights), Fraction(0)) == 1


def at_most(weights: Sequence[tuple[Fraction, Fraction]], threshold: Fraction) -> Fraction:
    """The weight a law gives to amounts at most a threshold."""
    return sum((weight for value, weight in weights if value <= threshold), Fraction(0))


def box_holds(points, weights: Sequence[tuple[Fraction, Fraction]]) -> bool:
    """A p-box holds a law of its amount."""
    return is_law(weights) and all(p.lower <= at_most(weights, p.threshold) <= p.upper for p in points)


def grounded(w: World, constraint) -> bool:
    """A constraint that states a fact of a term or of a protocol cites the passage that states it."""
    for proposition in constraint.alternatives:
        if not isinstance(proposition, Proposition.fact):
            continue
        fact = proposition.fact
        relation = {"term": Relation.statedAt, "protocol": Relation.fixedBy}.get(fact.subject.kind.name)
        if relation is None:
            continue
        passage = w.stated.value(relation, fact.subject)
        if passage is None or passage not in constraint.evidence.passages:
            return False
    return True
