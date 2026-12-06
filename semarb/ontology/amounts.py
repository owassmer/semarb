"""Amounts: rounding to a quantum, the value of an expression, and what an expression reads.

These are `Rounding.steps`, `Rounding.apply`, `Expr.eval` and `Expr.reads` of
lean/SemArb/Ontology.lean. An expression has a value or it has none: `None` when an input it
reads has none, when a divisor is zero, or when a quantum is at most zero. All arithmetic is
exact, on `Fraction`. tests/test_ontology_schema.py holds these functions to the values Lean
computes.
"""

from __future__ import annotations

import math
from collections.abc import Callable
from fractions import Fraction

from semarb.ontology.types import Expr, Rounding

HALF = Fraction(1, 2)


def steps(mode: Rounding, x: Fraction) -> int:
    """The whole number of quanta that `x` quanta round to."""
    if mode is Rounding.down:
        return math.floor(x)
    if mode is Rounding.up:
        return math.ceil(x)
    if mode is Rounding.halfUp:
        return math.floor(x + HALF)
    below = math.floor(x)
    rest = x - below
    if rest < HALF:
        return below
    if rest > HALF:
        return below + 1
    return below if below % 2 == 0 else below + 1


def round_to(mode: Rounding, quantum: Fraction, x: Fraction) -> Fraction | None:
    """Round `x` to a multiple of a positive `quantum`."""
    return quantum * steps(mode, x / quantum) if quantum > 0 else None


def evaluate(expr, env: Callable[[object], Fraction | None]) -> Fraction | None:
    """The amount an expression takes, given what each input is bound to."""
    match expr:
        case Expr.const(value):
            return value
        case Expr.input(name):
            return env(name)
        case Expr.neg(a):
            x = evaluate(a, env)
            return None if x is None else -x
        case Expr.round(mode, quantum, a):
            x = evaluate(a, env)
            return None if x is None else round_to(mode, quantum, x)
        case Expr.ifLe(a, b, when_le, otherwise):
            x = evaluate(a, env)
            if x is None:
                return None
            y = evaluate(b, env)
            if y is None:
                return None
            return evaluate(when_le, env) if x <= y else evaluate(otherwise, env)
    x = evaluate(expr.a, env)
    if x is None:
        return None
    y = evaluate(expr.b, env)
    if y is None:
        return None
    match expr:
        case Expr.add():
            return x + y
        case Expr.mul():
            return x * y
        case Expr.div():
            return None if y == 0 else x / y
        case Expr.least():
            return min(x, y)
        case Expr.greatest():
            return max(x, y)
    raise TypeError(f"an amount expression is one of Expr's constructors, and this is {expr!r}")


def reads(expr, target) -> bool:
    """The expression reads an input."""
    match expr:
        case Expr.const():
            return False
        case Expr.input(name):
            return name == target
        case Expr.neg(a) | Expr.round(_, _, a):
            return reads(a, target)
        case Expr.ifLe(a, b, when_le, otherwise):
            return reads(a, target) or reads(b, target) or reads(when_le, target) or reads(otherwise, target)
    return reads(expr.a, target) or reads(expr.b, target)
