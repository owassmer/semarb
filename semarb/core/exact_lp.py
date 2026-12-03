"""Exact rational linear programming in standard form, seeded by HiGHS.

    minimize  c.x   subject to   A x = b,   x >= 0

Every variable has bounds ``(0, +inf)``: a capacity is written as a row with
its own slack column, so each constraint has exactly one multiplier and no
upper-bound dual exists to corrupt reduced costs.

HiGHS solves the float model and proposes a basis.  The basis is then solved
in exact rationals.  If that exact basic solution is primal and dual feasible
it is optimal; if it is only primal feasible an exact primal simplex (Bland's
rule) continues from it; otherwise an exact two-phase simplex starts over.
The float solution is never read for values or for support: a float ``0.0``
is not evidence that an exact value is zero.

Whatever route produced it, every returned solution has passed
``check_solution``, which re-derives optimality, infeasibility or
unboundedness from the problem data alone.
"""

from __future__ import annotations

import enum
import time
from dataclasses import dataclass
from fractions import Fraction
from typing import Callable, Mapping, Sequence

import highspy
import numpy as np
from flint import fmpq, fmpq_mat

from .epistemic import Number, as_fraction

__all__ = [
    "LPStatus",
    "StandardFormLP",
    "LPSolution",
    "LPCertificateError",
    "highs_model",
    "solve",
    "check_solution",
]


class LPStatus(enum.Enum):
    OPTIMAL = "optimal"
    INFEASIBLE = "infeasible"
    UNBOUNDED = "unbounded"


class LPCertificateError(RuntimeError):
    """A claimed solution failed exact verification."""


@dataclass(frozen=True, slots=True)
class StandardFormLP:
    """``min c.x`` subject to ``A x = b``, ``x >= 0`` with exact rational data.

    ``columns[j]`` lists the non-zero entries ``(row, value)`` of column ``j``.
    """

    num_rows: int
    columns: tuple[tuple[tuple[int, Fraction], ...], ...]
    rhs: tuple[Fraction, ...]
    cost: tuple[Fraction, ...]

    @classmethod
    def build(
        cls,
        num_rows: int,
        columns: Sequence[Mapping[int, Number]],
        rhs: Sequence[Number],
        cost: Sequence[Number],
    ) -> "StandardFormLP":
        if len(rhs) != num_rows:
            raise ValueError("rhs length must equal num_rows")
        if len(cost) != len(columns):
            raise ValueError("cost length must equal the number of columns")
        cols = []
        for column in columns:
            entries = []
            for row, value in sorted(column.items()):
                if not 0 <= row < num_rows:
                    raise ValueError(f"row index {row} out of range")
                exact = as_fraction(value)
                if exact != 0:
                    entries.append((row, exact))
            cols.append(tuple(entries))
        return cls(
            num_rows,
            tuple(cols),
            tuple(as_fraction(v) for v in rhs),
            tuple(as_fraction(v) for v in cost),
        )

    @property
    def num_cols(self) -> int:
        return len(self.columns)


@dataclass(frozen=True, slots=True)
class LPSolution:
    """An exactly verified outcome.

    ``OPTIMAL``: ``x`` and ``y`` are optimal primal and dual solutions with
    ``c.x == b.y == objective``.
    ``INFEASIBLE``: ``y`` is a Farkas certificate, ``A^T y <= 0`` and ``b.y > 0``.
    ``UNBOUNDED``: ``x`` is feasible and ``ray`` satisfies ``A ray = 0``,
    ``ray >= 0``, ``c.ray < 0``.
    """

    status: LPStatus
    objective: Fraction | None
    x: tuple[Fraction, ...] | None
    y: tuple[Fraction, ...] | None
    ray: tuple[Fraction, ...] | None
    route: str
    highs_status: str
    highs_objective: float | None
    highs_seconds: float
    exact_seconds: float

    def support(self) -> tuple[int, ...]:
        """Columns that are strictly positive in the exact primal solution."""
        if self.x is None:
            return ()
        return tuple(j for j, v in enumerate(self.x) if v > 0)


# --------------------------------------------------------------------------- #
# Exact verification (depends only on the problem data and the claimed vectors)
# --------------------------------------------------------------------------- #


def _dot_column(column: tuple[tuple[int, Fraction], ...], y: Sequence[Fraction]) -> Fraction:
    return sum((value * y[row] for row, value in column), Fraction(0))


def _row_activity(lp: StandardFormLP, x: Sequence[Fraction]) -> list[Fraction]:
    activity = [Fraction(0)] * lp.num_rows
    for j, column in enumerate(lp.columns):
        if x[j] != 0:
            for row, value in column:
                activity[row] += value * x[j]
    return activity


def check_solution(lp: StandardFormLP, solution: LPSolution) -> None:
    """Raise ``LPCertificateError`` unless ``solution`` proves its own status."""

    def fail(message: str) -> None:
        raise LPCertificateError(f"{solution.status.value}: {message}")

    def check_primal_feasible(x: Sequence[Fraction]) -> None:
        if len(x) != lp.num_cols:
            fail("primal vector has the wrong length")
        if any(v < 0 for v in x):
            fail("negative primal entry")
        if _row_activity(lp, x) != list(lp.rhs):
            fail("A x != b")

    if solution.status is LPStatus.OPTIMAL:
        if solution.x is None or solution.y is None or solution.objective is None:
            fail("missing vectors")
        check_primal_feasible(solution.x)
        if len(solution.y) != lp.num_rows:
            fail("dual vector has the wrong length")
        for j, column in enumerate(lp.columns):
            if lp.cost[j] - _dot_column(column, solution.y) < 0:
                fail(f"negative reduced cost on column {j}")
        primal = sum((c * v for c, v in zip(lp.cost, solution.x)), Fraction(0))
        dual = sum((b * v for b, v in zip(lp.rhs, solution.y)), Fraction(0))
        if not primal == dual == solution.objective:
            fail("primal and dual objectives differ")
    elif solution.status is LPStatus.INFEASIBLE:
        if solution.y is None or len(solution.y) != lp.num_rows:
            fail("missing Farkas certificate")
        for j, column in enumerate(lp.columns):
            if _dot_column(column, solution.y) > 0:
                fail(f"Farkas certificate violated on column {j}")
        if sum((b * v for b, v in zip(lp.rhs, solution.y)), Fraction(0)) <= 0:
            fail("Farkas certificate has b.y <= 0")
    else:
        if solution.x is None or solution.ray is None:
            fail("missing ray")
        check_primal_feasible(solution.x)
        if len(solution.ray) != lp.num_cols or any(v < 0 for v in solution.ray):
            fail("ray is not non-negative")
        if any(v != 0 for v in _row_activity(lp, solution.ray)):
            fail("A ray != 0")
        if sum((c * v for c, v in zip(lp.cost, solution.ray)), Fraction(0)) >= 0:
            fail("ray does not improve the objective")


# --------------------------------------------------------------------------- #
# HiGHS: float solve, used only for its basis and its status
# --------------------------------------------------------------------------- #


@dataclass(frozen=True, slots=True)
class _Hint:
    status: str
    optimal: bool
    infeasible: bool
    basic_columns: tuple[int, ...]
    basic_rows: tuple[int, ...]
    objective: float | None
    seconds: float


def highs_model(lp: StandardFormLP) -> highspy.HighsLp:
    """The float model handed to HiGHS: equality rows, every column in ``[0, +inf)``."""
    m, n = lp.num_rows, lp.num_cols
    model = highspy.HighsLp()
    model.num_col_ = n
    model.num_row_ = m
    model.col_cost_ = np.array([float(c) for c in lp.cost], dtype=np.float64)
    model.col_lower_ = np.zeros(n, dtype=np.float64)
    model.col_upper_ = np.full(n, highspy.kHighsInf, dtype=np.float64)
    rhs = np.array([float(b) for b in lp.rhs], dtype=np.float64)
    model.row_lower_ = rhs
    model.row_upper_ = rhs.copy()
    starts, index, value = [0], [], []
    for column in lp.columns:
        for row, entry in column:
            index.append(row)
            value.append(float(entry))
        starts.append(len(index))
    model.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    model.a_matrix_.start_ = np.array(starts, dtype=np.int32)
    model.a_matrix_.index_ = np.array(index, dtype=np.int32)
    model.a_matrix_.value_ = np.array(value, dtype=np.float64)
    return model


def _highs_hint(lp: StandardFormLP) -> _Hint:
    start = time.perf_counter()
    model = highs_model(lp)

    highs = highspy.Highs()
    highs.setOptionValue("output_flag", False)
    highs.setOptionValue("solver", "simplex")
    highs.setOptionValue("threads", 1)
    highs.passModel(model)
    highs.run()
    status = highs.getModelStatus()
    optimal = status == highspy.HighsModelStatus.kOptimal
    basic_columns: tuple[int, ...] = ()
    basic_rows: tuple[int, ...] = ()
    objective = None
    if optimal:
        basis = highs.getBasis()
        if basis.valid:
            basic = highspy.HighsBasisStatus.kBasic
            basic_columns = tuple(j for j, s in enumerate(basis.col_status) if s == basic)
            basic_rows = tuple(i for i, s in enumerate(basis.row_status) if s == basic)
        objective = highs.getInfo().objective_function_value
    return _Hint(
        status=highs.modelStatusToString(status),
        optimal=optimal,
        infeasible=status == highspy.HighsModelStatus.kInfeasible,
        basic_columns=basic_columns,
        basic_rows=basic_rows,
        objective=objective,
        seconds=time.perf_counter() - start,
    )


# --------------------------------------------------------------------------- #
# Exact basis arithmetic
# --------------------------------------------------------------------------- #


def _q(value: Fraction) -> fmpq:
    return fmpq(value.numerator, value.denominator)


def _fr(value: fmpq) -> Fraction:
    return Fraction(int(value.p), int(value.q))


_ZERO = fmpq(0)


class _Model:
    """The LP in ``fmpq`` with one artificial column per row.

    Column ``n + i`` is the artificial of row ``i``; its single entry is
    ``+1`` or ``-1`` so that the all-artificial basis is primal feasible.
    """

    def __init__(self, lp: StandardFormLP) -> None:
        self.m = lp.num_rows
        self.n = lp.num_cols
        self.columns = [tuple((row, _q(value)) for row, value in column) for column in lp.columns]
        self.rhs = [_q(v) for v in lp.rhs]
        self.cost = [_q(v) for v in lp.cost]
        self.sign = [fmpq(1) if v >= 0 else fmpq(-1) for v in self.rhs]

    def column(self, j: int) -> tuple[tuple[int, fmpq], ...]:
        if j < self.n:
            return self.columns[j]
        return ((j - self.n, self.sign[j - self.n]),)

    def factor(self, basis: Sequence[int]) -> fmpq_mat:
        rows = [[_ZERO] * self.m for _ in range(self.m)]
        for position, j in enumerate(basis):
            for row, value in self.column(j):
                rows[row][position] = value
        return fmpq_mat(rows)

    def reduced_cost(self, j: int, cost: Callable[[int], fmpq], y: Sequence[fmpq]) -> fmpq:
        out = cost(j)
        for row, value in self.columns[j]:
            out -= value * y[row]
        return out


def _solve_columns(matrix: fmpq_mat, rhs: Sequence[fmpq]) -> list[fmpq] | None:
    try:
        solution = matrix.solve(fmpq_mat(len(rhs), 1, list(rhs)))
    except ZeroDivisionError:
        return None
    return [solution[i, 0] for i in range(len(rhs))]


@dataclass(slots=True)
class _BasisState:
    basis: list[int]
    x_basic: list[fmpq]
    y: list[fmpq]


def _basis_state(model: _Model, basis: Sequence[int], cost: Callable[[int], fmpq]) -> _BasisState | None:
    matrix = model.factor(basis)
    x_basic = _solve_columns(matrix, model.rhs)
    if x_basic is None:
        return None
    y = _solve_columns(matrix.transpose(), [cost(j) for j in basis])
    if y is None:
        return None
    return _BasisState(list(basis), x_basic, y)


def _simplex(
    model: _Model,
    basis: Sequence[int],
    cost: Callable[[int], fmpq],
    pin_artificials: bool,
) -> tuple[str, _BasisState, int, list[fmpq]]:
    """Exact primal simplex with Bland's rule from a primal-feasible basis.

    Only structural columns may enter.  With ``pin_artificials`` every basic
    artificial sits at zero and is pivoted out as soon as the entering column
    has a non-zero entry in its row, so it never becomes positive.

    Returns ``("optimal", state, -1, [])`` or ``("unbounded", state, q, d)``
    where ``d`` is the entering column ``q`` expressed in the basis.
    """
    current = list(basis)
    while True:
        state = _basis_state(model, current, cost)
        if state is None:
            raise LPCertificateError("singular basis inside the exact simplex")
        in_basis = set(current)
        entering = -1
        for j in range(model.n):
            if j not in in_basis and model.reduced_cost(j, cost, state.y) < 0:
                entering = j
                break
        if entering < 0:
            return "optimal", state, -1, []
        dense = [_ZERO] * model.m
        for row, value in model.columns[entering]:
            dense[row] = value
        direction = _solve_columns(model.factor(current), dense)
        assert direction is not None
        leaving = -1
        if pin_artificials:
            pinned = [
                position
                for position, j in enumerate(current)
                if j >= model.n and direction[position] != 0
            ]
            if pinned:
                leaving = min(pinned, key=lambda position: current[position])
        if leaving < 0:
            best = None
            for position, j in enumerate(current):
                if direction[position] > 0:
                    ratio = state.x_basic[position] / direction[position]
                    if best is None or ratio < best or (ratio == best and j < current[leaving]):
                        best, leaving = ratio, position
        if leaving < 0:
            return "unbounded", state, entering, direction
        current[leaving] = entering


# --------------------------------------------------------------------------- #
# Solve
# --------------------------------------------------------------------------- #


def _phase_two_cost(model: _Model) -> Callable[[int], fmpq]:
    return lambda j: model.cost[j] if j < model.n else _ZERO


def _phase_one_cost(model: _Model) -> Callable[[int], fmpq]:
    return lambda j: _ZERO if j < model.n else fmpq(1)


def _primal_vector(model: _Model, state: _BasisState) -> list[Fraction]:
    x = [Fraction(0)] * model.n
    for position, j in enumerate(state.basis):
        if j < model.n:
            x[j] = _fr(state.x_basic[position])
    return x


def _artificials_at_zero(model: _Model, state: _BasisState) -> bool:
    return all(state.x_basic[p] == 0 for p, j in enumerate(state.basis) if j >= model.n)


def _finish_phase_two(
    lp: StandardFormLP, model: _Model, basis: Sequence[int]
) -> tuple[LPStatus, Fraction | None, list[Fraction] | None, list[Fraction] | None, list[Fraction] | None]:
    outcome, state, entering, direction = _simplex(model, basis, _phase_two_cost(model), True)
    x = _primal_vector(model, state)
    if outcome == "optimal":
        objective = sum((c * v for c, v in zip(lp.cost, x)), Fraction(0))
        return LPStatus.OPTIMAL, objective, x, [_fr(v) for v in state.y], None
    ray = [Fraction(0)] * model.n
    ray[entering] = Fraction(1)
    for position, j in enumerate(state.basis):
        if j < model.n:
            ray[j] = -_fr(direction[position])
    return LPStatus.UNBOUNDED, None, x, None, ray


def _exact_from_scratch(
    lp: StandardFormLP, model: _Model
) -> tuple[LPStatus, Fraction | None, list[Fraction] | None, list[Fraction] | None, list[Fraction] | None]:
    artificial_basis = [model.n + i for i in range(model.m)]
    outcome, state, _, _ = _simplex(model, artificial_basis, _phase_one_cost(model), False)
    assert outcome == "optimal"  # phase one is bounded below by zero
    if not _artificials_at_zero(model, state):
        return LPStatus.INFEASIBLE, None, None, [_fr(v) for v in state.y], None
    return _finish_phase_two(lp, model, state.basis)


def _phase_one_lp(lp: StandardFormLP) -> StandardFormLP:
    """``min 1.(s+ + s-)`` subject to ``A x + s+ - s- = b``: feasible and bounded below."""
    one = Fraction(1)
    plus = tuple(((i, one),) for i in range(lp.num_rows))
    minus = tuple(((i, -one),) for i in range(lp.num_rows))
    cost = (Fraction(0),) * lp.num_cols + (one,) * (2 * lp.num_rows)
    return StandardFormLP(lp.num_rows, lp.columns + plus + minus, lp.rhs, cost)


def solve(lp: StandardFormLP) -> LPSolution:
    """Solve ``lp`` exactly and return a verified ``LPSolution``."""
    return _solve(lp, try_phase_one_basis=True)


def _solve(lp: StandardFormLP, try_phase_one_basis: bool) -> LPSolution:
    m, n = lp.num_rows, lp.num_cols
    hint = _highs_hint(lp) if m and n else _Hint("not run", False, False, (), (), None, 0.0)
    start = time.perf_counter()
    model = _Model(lp)
    route = "exact-simplex"
    result = None

    if hint.optimal and len(hint.basic_columns) + len(hint.basic_rows) == m:
        basis = list(hint.basic_columns) + [n + i for i in hint.basic_rows]
        state = _basis_state(model, basis, _phase_two_cost(model))
        if (
            state is not None
            and all(v >= 0 for v in state.x_basic)
            and _artificials_at_zero(model, state)
        ):
            in_basis = set(basis)
            cost = _phase_two_cost(model)
            if all(
                model.reduced_cost(j, cost, state.y) >= 0 for j in range(n) if j not in in_basis
            ):
                x = _primal_vector(model, state)
                objective = sum((c * v for c, v in zip(lp.cost, x)), Fraction(0))
                result = (LPStatus.OPTIMAL, objective, x, [_fr(v) for v in state.y], None)
                route = "highs-basis"
            else:
                result = _finish_phase_two(lp, model, basis)
                route = "highs-basis+exact-simplex"
    if result is None and hint.infeasible and try_phase_one_basis:
        # The phase-one optimum is positive exactly when the LP is infeasible,
        # and its optimal dual is then a Farkas certificate.
        phase_one = _solve(_phase_one_lp(lp), try_phase_one_basis=False)
        if phase_one.status is LPStatus.OPTIMAL and phase_one.objective > 0:
            result = (LPStatus.INFEASIBLE, None, None, list(phase_one.y), None)
            route = "phase-one:" + phase_one.route
    if result is None:
        result = _exact_from_scratch(lp, model)

    status, objective, x, y, ray = result
    solution = LPSolution(
        status=status,
        objective=objective,
        x=None if x is None else tuple(x),
        y=None if y is None else tuple(y),
        ray=None if ray is None else tuple(ray),
        route=route,
        highs_status=hint.status,
        highs_objective=hint.objective,
        highs_seconds=hint.seconds,
        exact_seconds=time.perf_counter() - start,
    )
    check_solution(lp, solution)
    return solution
