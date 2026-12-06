"""Amount expressions: what a term owes, as a function of named inputs.

The constructors, the rounding rule, and the evaluator are those of `Expr`, `Rounding.apply`, and
`Expr.eval` in lean/SemArb/Ontology.lean. tests/test_ontology_schema.py checks the constructors
field by field against Lean's own printout and the evaluator against 440 values Lean computed.
All arithmetic is exact, on `Fraction`.
"""

from __future__ import annotations

import enum
import math
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction


class Rounding(enum.Enum):
    """How an amount is rounded to a multiple of a quantum."""

    down = "down"
    up = "up"
    halfUp = "halfUp"


@dataclass(frozen=True, slots=True)
class Const:
    value: Fraction


@dataclass(frozen=True, slots=True)
class Input:
    name: str


@dataclass(frozen=True, slots=True)
class Add:
    a: Expr
    b: Expr


@dataclass(frozen=True, slots=True)
class Mul:
    a: Expr
    b: Expr


@dataclass(frozen=True, slots=True)
class Neg:
    a: Expr


@dataclass(frozen=True, slots=True)
class Div:
    """Division, with division by zero giving zero."""

    a: Expr
    b: Expr


@dataclass(frozen=True, slots=True)
class Least:
    a: Expr
    b: Expr


@dataclass(frozen=True, slots=True)
class Greatest:
    a: Expr
    b: Expr


@dataclass(frozen=True, slots=True)
class IfLe:
    """`when_le` if `a` is at most `b`, and `otherwise` if it is greater."""

    a: Expr
    b: Expr
    when_le: Expr
    otherwise: Expr


@dataclass(frozen=True, slots=True)
class Round:
    mode: Rounding
    quantum: Fraction
    a: Expr


Expr = Const | Input | Add | Mul | Neg | Div | Least | Greatest | IfLe | Round


def apply_rounding(mode: Rounding, quantum: Fraction, x: Fraction) -> Fraction:
    """Round `x` to a multiple of `quantum`. A zero quantum leaves `x` as it is."""
    if quantum == 0:
        return x
    if mode is Rounding.down:
        return quantum * math.floor(x / quantum)
    if mode is Rounding.up:
        return quantum * math.ceil(x / quantum)
    return quantum * math.floor(x / quantum + Fraction(1, 2))


def evaluate(expr: Expr, env: Mapping[str, Fraction]) -> Fraction:
    """The amount an expression takes on given inputs."""
    match expr:
        case Const(value):
            return value
        case Input(name):
            return env[name]
        case Add(a, b):
            return evaluate(a, env) + evaluate(b, env)
        case Mul(a, b):
            return evaluate(a, env) * evaluate(b, env)
        case Neg(a):
            return -evaluate(a, env)
        case Div(a, b):
            divisor = evaluate(b, env)
            return Fraction(0) if divisor == 0 else evaluate(a, env) / divisor
        case Least(a, b):
            return min(evaluate(a, env), evaluate(b, env))
        case Greatest(a, b):
            return max(evaluate(a, env), evaluate(b, env))
        case IfLe(a, b, when_le, otherwise):
            return evaluate(when_le, env) if evaluate(a, env) <= evaluate(b, env) else evaluate(otherwise, env)
        case Round(mode, quantum, a):
            return apply_rounding(mode, quantum, evaluate(a, env))
    raise TypeError(f"an amount expression is one of the ten constructors, and this is {expr!r}")
