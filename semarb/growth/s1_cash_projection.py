"""Exact cash queries on S1-lab's published, linked semantic programs."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from time import perf_counter
from typing import Any, Mapping, Sequence

from semarb.core.clash_duality import ClashMarket, DualUpperCertificate, Instrument, OrderBookLadder, solve_clash
from semarb.core.epistemic import PayoffInterval
from semarb.core.factor_graph import SemanticFactorGraph


def _literal(value: Fraction) -> str:
    return f"({value.numerator} / {value.denominator})" if value.denominator != 1 else str(value.numerator)


@dataclass(frozen=True, slots=True)
class CashWitness:
    cash: tuple[Fraction, ...]
    completion: Mapping[str, Any]


@dataclass(frozen=True, slots=True)
class CashRead:
    status: str
    witness: CashWitness | None = None


@dataclass(frozen=True, slots=True)
class S1CashRelation:
    """One shared, linked S1 relation over the named cash outputs of a scope.

    `bindings` are S1's own typed observations. The conditions of the original
    linked program, including its domain and guarded publications, travel with
    every query. A settlement witness records the shared assignment and cash.
    """

    program: Mapping[str, Any]
    bindings: Mapping[str, Any]
    cash_coordinates: tuple[str, ...]

    def __post_init__(self) -> None:
        slots = {slot["id"]: slot for slot in self.program.get("raw_inputs", ())}
        if not self.cash_coordinates or len(set(self.cash_coordinates)) != len(self.cash_coordinates):
            raise ValueError("A cash relation requires distinct payout coordinates")
        if any(key not in slots or slots[key].get("domain") != "number" or slots[key].get("unit") != "USD"
               for key in self.cash_coordinates):
            raise ValueError("The linked cash coordinates must be numeric USD quantities")

    def _find(self, predicate: str, timeout_ms: int) -> CashRead:
        from s1lab.smt_eval import find_program_disagreement

        gid = "__semarb_cash_query"
        query = {**self.program, "formula": {"gate": gid}, "code_gates": [{"id": gid, "expr": predicate}]}
        result = find_program_disagreement(
            query, {"formula": {"const": "no"}}, values1=dict(self.bindings),
            max_witnesses=1, solver_timeout_ms=timeout_ms,
        )
        if result["status"] == "disagree":
            read, = result["witnesses"]
            assignment = {**read["assignment"], **read["p1_bindings"]}
            return CashRead("witness", CashWitness(tuple(Fraction(assignment[key]) for key in self.cash_coordinates),
                                                    assignment))
        return CashRead("exhausted" if result["status"] == "equivalent" else "solver_timeout")

    def counterexample(
        self, portfolio: Sequence[Fraction], payout_floor: Fraction, *, timeout_ms: int,
    ) -> CashRead:
        """Find a joint cash completion that falls below a portfolio's payout target."""
        terms = [f"{_literal(Fraction(position))} * {key}"
                 for key, position in zip(self.cash_coordinates, portfolio, strict=True)]
        return self._find(f"({' + '.join(terms)}) < {_literal(Fraction(payout_floor))}", timeout_ms)

    def witness(self, *, timeout_ms: int) -> CashRead:
        # A self-comparison asks for a world where each payout coordinate is defined.
        return self._find(" and ".join(f"{key} == {key}" for key in self.cash_coordinates), timeout_ms)


@dataclass(frozen=True, slots=True)
class CashProgramBracket:
    """Surplus bracket conditional on the S1 program and the supplied observations."""

    lower: Fraction
    upper: Fraction | None
    portfolio: tuple[Fraction, ...]
    witnesses: tuple[CashWitness, ...]
    status: str
    dual: DualUpperCertificate | None = None


def price_cash_relation(
    relation: S1CashRelation,
    books: Sequence[OrderBookLadder],
    *,
    valuation_seconds: float,
    total_cash: bool,
) -> CashProgramBracket:
    """Separate the optimal displayed-book policy with genuine joint cash witnesses.

    Each restricted book solve supplies a dual upper bound from attainable
    completions. Its portfolio reaches that bound when a search over the
    original relation excludes a violating completion and totality of the cash
    coordinates has been proved. The zero portfolio gives a lower bound through
    a timeout or a partial cash relation.
    """
    if len(books) != len(relation.cash_coordinates):
        raise ValueError("Books and cash coordinates must have the same order and width")
    deadline = perf_counter() + valuation_seconds
    flat = (Fraction(0),) * len(books)
    result = CashProgramBracket(Fraction(0), None, flat, (), "valuation_deadline")
    remaining_ms = int((deadline - perf_counter()) * 1000)
    if remaining_ms <= 0:
        return result
    read = relation.witness(timeout_ms=remaining_ms)
    if read.witness is None:
        return CashProgramBracket(Fraction(0), None, flat, (), read.status)
    witnesses = [read.witness]
    while True:
        rows = tuple(w.cash for w in witnesses)
        graph = SemanticFactorGraph((len(rows),), ((0,),), (tuple((i,) for i in range(len(rows))),))
        market = ClashMarket(graph, tuple(
            Instrument(key, 0, tuple(PayoffInterval(row[i], row[i]) for row in rows), book)
            for i, (key, book) in enumerate(zip(relation.cash_coordinates, books, strict=True))
        ))
        bracket = solve_clash(market).to_primal_dual_bracket(market)
        upper = bracket.upper_bound
        if upper == 0:
            return CashProgramBracket(Fraction(0), upper, flat, tuple(witnesses), "certified", bracket.dual)
        result = CashProgramBracket(Fraction(0), upper, flat, tuple(witnesses), "valuation_deadline", bracket.dual)
        remaining_ms = int((deadline - perf_counter()) * 1000)
        if remaining_ms <= 0:
            return result
        policy = bracket.primal.portfolio
        read = relation.counterexample(policy, bracket.lower_bound + bracket.primal.execution_cost,
                                          timeout_ms=remaining_ms)
        if read.witness is None:
            if total_cash and read.status == "exhausted":
                return CashProgramBracket(bracket.lower_bound, upper, policy, tuple(witnesses), "certified", bracket.dual)
            status = "cash_definedness" if read.status == "exhausted" else read.status
            return CashProgramBracket(Fraction(0), upper, flat, tuple(witnesses), status, bracket.dual)
        if read.witness.cash in rows:
            raise ValueError("S1 cash witness did not separate the restricted market portfolio")
        witnesses.append(read.witness)
