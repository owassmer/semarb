"""Exact rational linear programming in standard form, seeded by HiGHS.

    minimize  c.x   subject to   A x = b,   x >= 0

Every variable has bounds ``(0, +inf)``: a capacity is written as a row with
its own slack column, so each constraint has exactly one multiplier and no
upper-bound dual exists to corrupt reduced costs.

``IncrementalRationalLP`` owns one live HiGHS model and one exact basis.  A
floating basis is only a proposal: primal values, dual values and pivot
choices are computed in FLINT rationals.  The retained inverse supplies all
basis computations and receives exact rank-one updates when simplex pivots.
Phase I and its artificial columns survive appends just as phase II does.

Whatever route produced it, every new returned solution passes
``check_solution``, which re-derives optimality, infeasibility or
unboundedness from canonical exact problem data alone.
"""

from __future__ import annotations

import enum
import math
import operator
import time
from dataclasses import dataclass, replace
from fractions import Fraction
from typing import Mapping, Sequence

import highspy
import numpy as np
from flint import fmpq, fmpq_mat

from .epistemic import Number, as_fraction

__all__ = [
    "LPStatus",
    "StandardFormLP",
    "LPSolution",
    "LPStatistics",
    "LPCertificateError",
    "IncrementalRationalLP",
    "highs_model",
    "solve",
    "check_solution",
]

Column = Mapping[int, Number] | Sequence[tuple[int, Number]]
ExactColumn = tuple[tuple[int, Fraction], ...]


class LPStatus(enum.Enum):
    OPTIMAL = "optimal"
    INFEASIBLE = "infeasible"
    UNBOUNDED = "unbounded"


class LPCertificateError(RuntimeError):
    """A claimed solution failed exact verification."""


def _integer(value: object, label: str) -> int:
    if isinstance(value, bool):
        raise TypeError(f"{label} must be an integer, not bool")
    try:
        return int(operator.index(value))
    except TypeError as error:
        raise TypeError(f"{label} must be an integer") from error


def _fraction(value: Number) -> Fraction:
    if type(value) is Fraction:
        return value
    exact = as_fraction(value)
    # Do not retain a subclass with overloaded arithmetic at the proof boundary.
    return Fraction(exact.numerator, exact.denominator)


def _canonical_column(num_rows: int, column: Column) -> ExactColumn:
    # Immutable, already canonical columns can be shared by later snapshots.
    # Still validate the public constructor's input; no trusted bypass exists.
    if type(column) is tuple:
        previous = -1
        for entry in column:
            if type(entry) is not tuple or len(entry) != 2:
                break
            row, value = entry
            if type(row) is not int or not previous < row < num_rows or type(value) is not Fraction or not value:
                break
            previous = row
        else:
            return column
    entries = column.items() if isinstance(column, Mapping) else column
    totals: dict[int, Fraction] = {}
    for row, value in entries:
        row = _integer(row, "row index")
        if not 0 <= row < num_rows:
            raise ValueError(f"row index {row} out of range for {num_rows} rows")
        totals[row] = totals.get(row, Fraction(0)) + _fraction(value)
    return tuple((row, value) for row, value in sorted(totals.items()) if value)


@dataclass(frozen=True, slots=True)
class StandardFormLP:
    """``min c.x`` subject to ``A x = b``, ``x >= 0`` with exact rational data.

    Every construction route validates dimensions and row indices, converts
    scalars to ``Fraction``, combines repeated entries and removes zeroes.
    ``columns[j]`` is the sorted sparse column ``((row, value), ...)``.
    A float input denotes its exact binary value, as in ``as_fraction``.
    """

    num_rows: int
    columns: tuple[ExactColumn, ...]
    rhs: tuple[Fraction, ...]
    cost: tuple[Fraction, ...]

    def __post_init__(self) -> None:
        num_rows = _integer(self.num_rows, "num_rows")
        if num_rows < 0:
            raise ValueError("num_rows must be non-negative")
        rhs = tuple(_fraction(value) for value in self.rhs)
        cost = tuple(_fraction(value) for value in self.cost)
        if len(rhs) != num_rows:
            raise ValueError("rhs length must equal num_rows")
        columns = tuple(_canonical_column(num_rows, column) for column in self.columns)
        if len(cost) != len(columns):
            raise ValueError("cost length must equal the number of columns")
        object.__setattr__(self, "num_rows", num_rows)
        object.__setattr__(self, "columns", columns)
        object.__setattr__(self, "rhs", rhs)
        object.__setattr__(self, "cost", cost)

    @classmethod
    def build(
        cls,
        num_rows: int,
        columns: Sequence[Column],
        rhs: Sequence[Number],
        cost: Sequence[Number],
    ) -> StandardFormLP:
        return cls(num_rows, columns, rhs, cost)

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

    ``highs_objective`` is diagnostic, in the original objective's units.  It
    is ``None`` for phase I or when those units exceed finite float range.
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
        return () if self.x is None else tuple(j for j, value in enumerate(self.x) if value > 0)


@dataclass(frozen=True, slots=True)
class LPStatistics:
    """Cumulative work counts; elapsed performance must be measured separately."""

    highs_runs: int = 0
    basis_inversions: int = 0
    exact_pivots: int = 0
    cached_solves: int = 0
    basis_solves: int = 0


# --------------------------------------------------------------------------- #
# Exact verification
# --------------------------------------------------------------------------- #


def _dot_column(column: ExactColumn, y: Sequence[Fraction]) -> Fraction:
    return sum((value * y[row] for row, value in column), Fraction(0))


def _row_activity(lp: StandardFormLP, x: Sequence[Fraction]) -> list[Fraction]:
    activity = [Fraction(0)] * lp.num_rows
    for j, column in enumerate(lp.columns):
        if x[j]:
            for row, value in column:
                activity[row] += value * x[j]
    return activity


def check_solution(lp: StandardFormLP, solution: LPSolution) -> None:
    """Raise ``LPCertificateError`` unless exact vectors prove the claimed status.

    The model owns canonical exact scalars.  Certificate scalars must already
    be plain ``Fraction`` objects; silently converting rounded certificates
    would erase the distinction this checker is meant to enforce.
    """
    if not isinstance(lp, StandardFormLP):
        raise TypeError("lp must be a StandardFormLP")
    if not isinstance(solution.status, LPStatus):
        raise LPCertificateError("unknown LP status")

    def fail(message: str) -> None:
        raise LPCertificateError(f"{solution.status.value}: {message}")

    if solution.objective is not None and type(solution.objective) is not Fraction:
        fail("objective must be an exact Fraction")
    for name in ("x", "y", "ray"):
        vector = getattr(solution, name)
        if vector is not None:
            for index, value in enumerate(vector):
                if type(value) is not Fraction:
                    fail(f"{name}[{index}] must be an exact Fraction")

    def check_primal_feasible(x: Sequence[Fraction]) -> None:
        if len(x) != lp.num_cols:
            fail("primal vector has the wrong length")
        if any(value < 0 for value in x):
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
        primal = sum((c * value for c, value in zip(lp.cost, solution.x)), Fraction(0))
        dual = sum((b * value for b, value in zip(lp.rhs, solution.y)), Fraction(0))
        if not primal == dual == solution.objective:
            fail("primal and dual objectives differ")
    elif solution.status is LPStatus.INFEASIBLE:
        if solution.y is None or len(solution.y) != lp.num_rows:
            fail("missing Farkas certificate")
        if any(_dot_column(column, solution.y) > 0 for column in lp.columns):
            fail("Farkas certificate violated on a column")
        if sum((b * value for b, value in zip(lp.rhs, solution.y)), Fraction(0)) <= 0:
            fail("Farkas certificate has b.y <= 0")
    elif solution.status is LPStatus.UNBOUNDED:
        if solution.x is None or solution.ray is None:
            fail("missing ray")
        check_primal_feasible(solution.x)
        if len(solution.ray) != lp.num_cols or any(value < 0 for value in solution.ray):
            fail("ray is not non-negative")
        if any(_row_activity(lp, solution.ray)):
            fail("A ray != 0")
        if sum((c * value for c, value in zip(lp.cost, solution.ray)), Fraction(0)) >= 0:
            fail("ray does not improve the objective")


# --------------------------------------------------------------------------- #
# Floating equilibration and the retained HiGHS model
# --------------------------------------------------------------------------- #


def _log2_abs(value: Fraction) -> int:
    """Exact floor(log2(abs(value))) without conversion to float."""
    numerator, denominator = abs(value.numerator), value.denominator
    exponent = numerator.bit_length() - denominator.bit_length()
    below_power = numerator < denominator << exponent if exponent >= 0 else numerator << -exponent < denominator
    if below_power:
        exponent -= 1
    return exponent


def _scaled_float(value: Fraction, shift: int) -> float:
    """Round a rational times a power of two without intermediate overflow."""
    if not value:
        return 0.0
    exponent = _log2_abs(value) + shift
    if exponent < -1075:
        return 0.0
    numerator = value.numerator << max(shift, 0)
    denominator = value.denominator << max(-shift, 0)
    return float(Fraction(numerator, denominator))


def _restore_objective(value: float, shift: int) -> float | None:
    if not math.isfinite(value):
        return None
    try:
        restored = math.ldexp(value, -shift)
    except OverflowError:
        return None
    return restored if math.isfinite(restored) and (restored != 0 or value == 0) else None


class _Equilibration:
    """Power-of-two row, column and objective changes of units.

    ``x_j = 2**column_shift[j] * z_j`` and row i is multiplied by
    ``2**row_shift[i]``.  Row units stay fixed as columns arrive.  Each new
    column chooses its own units, so even enormous new coefficients never
    require rebuilding existing rows or their numerical basis.
    """

    def __init__(self, lp: StandardFormLP) -> None:
        largest = [_log2_abs(value) if value else None for value in lp.rhs]
        for column in lp.columns:
            for row, value in column:
                exponent = _log2_abs(value)
                largest[row] = exponent if largest[row] is None else max(largest[row], exponent)
        self.row_shift = tuple(-value if value is not None else 0 for value in largest)
        self.column_shift: list[int] = []
        self.cost_exponent: int | None = None
        for column, cost in zip(lp.columns, lp.cost):
            self.append(column, cost)

    def append(self, column: ExactColumn, cost: Fraction) -> None:
        exponent = max((_log2_abs(value) + self.row_shift[row] for row, value in column), default=0)
        shift = -exponent
        self.column_shift.append(shift)
        if cost:
            cost_exponent = _log2_abs(cost) + shift
            self.cost_exponent = cost_exponent if self.cost_exponent is None else max(self.cost_exponent, cost_exponent)

    def objective_shift(self, phase: int) -> int:
        if phase == 1:
            return -max((-shift for shift in self.row_shift), default=0)
        return -self.cost_exponent if self.cost_exponent is not None else 0

    def column(self, column: ExactColumn, j: int) -> tuple[list[int], list[float]]:
        indices, values = [], []
        for row, value in column:
            rounded = _scaled_float(value, self.row_shift[row] + self.column_shift[j])
            if rounded:
                indices.append(row)
                values.append(rounded)
        return indices, values


def _highs_lp(
    lp: StandardFormLP, scale: _Equilibration, *, artificials: bool
) -> highspy.HighsLp:
    m = lp.num_rows
    extra = m if artificials else 0
    n = lp.num_cols + extra
    model = highspy.HighsLp()
    model.num_col_, model.num_row_ = n, m
    shift = scale.objective_shift(2)
    model.col_cost_ = np.array(
        [0.0] * extra + [_scaled_float(cost, shift + scale.column_shift[j]) for j, cost in enumerate(lp.cost)],
        dtype=np.float64,
    )
    model.col_lower_ = np.zeros(n, dtype=np.float64)
    model.col_upper_ = np.array([0.0] * extra + [highspy.kHighsInf] * lp.num_cols, dtype=np.float64)
    rhs = np.array([_scaled_float(value, scale.row_shift[i]) for i, value in enumerate(lp.rhs)], dtype=np.float64)
    model.row_lower_, model.row_upper_ = rhs, rhs.copy()
    starts, indices, values = [0], [], []
    if artificials:
        for row, value in enumerate(lp.rhs):
            indices.append(row)
            values.append(1.0 if value >= 0 else -1.0)
            starts.append(len(indices))
    for j, column in enumerate(lp.columns):
        index, data = scale.column(column, j)
        indices.extend(index)
        values.extend(data)
        starts.append(len(indices))
    model.a_matrix_.format_ = highspy.MatrixFormat.kColwise
    model.a_matrix_.start_ = np.array(starts, dtype=np.int32)
    model.a_matrix_.index_ = np.array(indices, dtype=np.int32)
    model.a_matrix_.value_ = np.array(values, dtype=np.float64)
    return model


def highs_model(lp: StandardFormLP) -> highspy.HighsLp:
    """An equilibrated floating LP with equality rows and non-negative columns.

    Positive changes of row, column and objective units preserve the exact
    problem before rounding.  This model is a numerical proposal only;
    ``solve`` returns certificates and objective values in original units.
    """
    return _highs_lp(lp, _Equilibration(lp), artificials=False)


@dataclass(frozen=True, slots=True)
class _Hint:
    status: str
    basic_columns: tuple[int, ...]
    basic_rows: tuple[int, ...]
    objective: float | None
    seconds: float


def _highs_ok(status: highspy.HighsStatus, operation: str) -> None:
    if status == highspy.HighsStatus.kError:
        raise RuntimeError(f"HiGHS rejected {operation}")


class _FloatMaster:
    """One numerical model, with stable artificial and structural columns.

    Physical columns 0..m-1 are artificials.  Structural column j is m+j.
    Phase II fixes artificials to zero; phase I releases them and minimizes
    their sum.  Cost and bound changes retain the existing HiGHS instance.
    """

    def __init__(self, lp: StandardFormLP) -> None:
        self.m = lp.num_rows
        self.cost = list(lp.cost)
        self.scale = _Equilibration(lp)
        self.phase = 2
        self.highs = highspy.Highs()
        for name, value in (("output_flag", False), ("solver", "simplex"), ("threads", 1)):
            _highs_ok(self.highs.setOptionValue(name, value), f"option {name}")
        _highs_ok(self.highs.passModel(_highs_lp(lp, self.scale, artificials=True)), "initial model")

    def _costs(self) -> np.ndarray:
        shift = self.scale.objective_shift(self.phase)
        if self.phase == 1:
            values = [_scaled_float(Fraction(1), shift - row_shift) for row_shift in self.scale.row_shift]
            values.extend([0.0] * len(self.cost))
        else:
            values = [0.0] * self.m
            values.extend(_scaled_float(cost, shift + self.scale.column_shift[j]) for j, cost in enumerate(self.cost))
        return np.array(values, dtype=np.float64)

    def set_phase(self, phase: int) -> None:
        if phase == self.phase:
            return
        self.phase = phase
        if self.m:
            _highs_ok(self.highs.changeColsBounds(
                self.m,
                np.arange(self.m, dtype=np.int32),
                np.zeros(self.m, dtype=np.float64),
                np.full(self.m, highspy.kHighsInf if phase == 1 else 0.0, dtype=np.float64),
            ), "artificial bounds")
        count = self.m + len(self.cost)
        if count:
            _highs_ok(self.highs.changeColsCost(count, np.arange(count, dtype=np.int32), self._costs()), "phase costs")

    def append(self, column: ExactColumn, cost: Fraction) -> None:
        old_shift = self.scale.objective_shift(self.phase)
        j = len(self.cost)
        self.scale.append(column, cost)
        new_shift = self.scale.objective_shift(self.phase)
        # Update old costs before appending; their basis columns stay in place.
        if new_shift != old_shift and self.m + j:
            count = self.m + j
            _highs_ok(self.highs.changeColsCost(count, np.arange(count, dtype=np.int32), self._costs()), "objective units")
        self.cost.append(cost)
        index, values = self.scale.column(column, j)
        rounded_cost = _scaled_float(cost, new_shift + self.scale.column_shift[j]) if self.phase == 2 else 0.0
        _highs_ok(self.highs.addCol(
            rounded_cost, 0.0, highspy.kHighsInf, len(index),
            np.array(index, dtype=np.int32), np.array(values, dtype=np.float64),
        ), "appended column")

    def set_basis(self, state: _BasisState) -> None:
        basic = highspy.HighsBasisStatus.kBasic
        lower = highspy.HighsBasisStatus.kLower
        columns = [lower] * (self.m + len(self.cost))
        for j in state.basis:
            columns[self.m + j if j >= 0 else -1 - j] = basic
        rows = [lower] * self.m
        current = self.highs.getBasis()
        if current.valid and list(current.col_status) == columns and list(current.row_status) == rows:
            return
        basis = highspy.HighsBasis()
        basis.col_status, basis.row_status = columns, rows
        _highs_ok(self.highs.setBasis(basis), "exact basis")

    def hint(self) -> _Hint:
        start = time.perf_counter()
        # A numerical failure supplies no authority.  Exact simplex can still
        # continue from the retained feasible basis below.
        self.highs.run()
        status = self.highs.getModelStatus()
        basis = self.highs.getBasis()
        columns: tuple[int, ...] = ()
        rows: tuple[int, ...] = ()
        if basis.valid:
            basic = highspy.HighsBasisStatus.kBasic
            columns = tuple(j - self.m if j >= self.m else -1 - j for j, value in enumerate(basis.col_status) if value == basic)
            rows = tuple(i for i, value in enumerate(basis.row_status) if value == basic)
        objective = None
        if self.phase == 2 and status == highspy.HighsModelStatus.kOptimal:
            objective = _restore_objective(self.highs.getInfo().objective_function_value, self.scale.objective_shift(2))
        label = self.highs.modelStatusToString(status)
        if self.phase == 1:
            label = "phase I: " + label
        return _Hint(label, columns, rows, objective, time.perf_counter() - start)


# --------------------------------------------------------------------------- #
# Exact revised simplex with an updated FLINT inverse
# --------------------------------------------------------------------------- #


def _q(value: Fraction) -> fmpq:
    return fmpq(value.numerator, value.denominator)


def _fr(value: fmpq) -> Fraction:
    return Fraction(int(value.p), int(value.q))


_ZERO = fmpq(0)
_ONE = fmpq(1)


class _Model:
    """Exact columns; artificial i has the stable identifier ``-1-i``."""

    def __init__(self, lp: StandardFormLP) -> None:
        self.m = lp.num_rows
        self.columns = [tuple((row, _q(value)) for row, value in column) for column in lp.columns]
        self.cost = [_q(value) for value in lp.cost]
        self.rhs = [_q(value) for value in lp.rhs]
        self.rhs_matrix = fmpq_mat(self.m, 1, self.rhs)
        self.sign = [_ONE if value >= 0 else -_ONE for value in self.rhs]

    @property
    def n(self) -> int:
        return len(self.columns)

    def append(self, column: ExactColumn, cost: Fraction) -> None:
        self.columns.append(tuple((row, _q(value)) for row, value in column))
        self.cost.append(_q(cost))

    def column(self, j: int) -> tuple[tuple[int, fmpq], ...]:
        return self.columns[j] if j >= 0 else ((-1 - j, self.sign[-1 - j]),)

    def objective(self, j: int, phase: int) -> fmpq:
        return (_ZERO if j >= 0 else _ONE) if phase == 1 else (self.cost[j] if j >= 0 else _ZERO)

    def reduced_cost(self, j: int, phase: int, dual: Sequence[fmpq]) -> fmpq:
        value = self.objective(j, phase)
        for row, coefficient in self.columns[j]:
            value -= coefficient * dual[row]
        return value


def _assemble_basis(model: _Model, basis: Sequence[int]) -> fmpq_mat:
    rows = [[_ZERO] * model.m for _ in range(model.m)]
    for position, j in enumerate(basis):
        for row, value in model.column(j):
            rows[row][position] = value
    return fmpq_mat(model.m, model.m, [value for row in rows for value in row])


@dataclass(slots=True)
class _BasisState:
    basis: list[int]
    inverse: fmpq_mat | None
    matrix: fmpq_mat | None
    x_basic: list[fmpq]
    y: list[fmpq]
    phase: int

    def _basis_matrix(self, model: _Model) -> fmpq_mat:
        if self.matrix is None:
            self.matrix = _assemble_basis(model, self.basis)
        return self.matrix

    def ensure_inverse(self, model: _Model) -> bool:
        """Materialize ``B^-1`` only when exact pivoting or rays need it."""
        if self.inverse is not None:
            return False
        if model.m == 0:
            self.inverse = fmpq_mat(0, 0)
            self.matrix = None
            return False
        self.inverse = self._basis_matrix(model).inv()
        self.matrix = None
        return True

    def set_phase(self, model: _Model, phase: int) -> None:
        if phase != self.phase:
            self.phase = phase
            if model.m == 0:
                self.y = []
                return
            if self.inverse is not None:
                costs = fmpq_mat(1, model.m, [model.objective(j, phase) for j in self.basis])
                dual = costs * self.inverse
                self.y = [dual[0, row] for row in range(model.m)]
            else:
                costs_col = fmpq_mat(model.m, 1, [model.objective(j, phase) for j in self.basis])
                dual_col = self._basis_matrix(model).transpose().solve(costs_col)
                self.y = [dual_col[row, 0] for row in range(model.m)]

    def direction(self, model: _Model, entering: int) -> list[fmpq]:
        assert self.inverse is not None
        values = [_ZERO] * model.m
        for row, coefficient in model.column(entering):
            values[row] = coefficient
        result = self.inverse * fmpq_mat(model.m, 1, values)
        return [result[row, 0] for row in range(model.m)]

    def pivot(self, model: _Model, entering: int, leaving: int, direction: list[fmpq]) -> fmpq:
        """Replace a basis column using the exact inverse's rank-one update."""
        assert self.inverse is not None
        pivot = direction[leaving]
        step = self.x_basic[leaving] / pivot
        reduced_cost = model.reduced_cost(entering, self.phase, self.y)
        row = [self.inverse[leaving, j] for j in range(model.m)]
        update = [(value - (_ONE if i == leaving else _ZERO)) / pivot for i, value in enumerate(direction)]
        self.inverse = self.inverse - fmpq_mat(model.m, 1, update) * fmpq_mat(1, model.m, row)
        self.matrix = None
        self.x_basic = [step if i == leaving else value - step * direction[i] for i, value in enumerate(self.x_basic)]
        multiplier = reduced_cost / pivot
        self.y = [value + multiplier * row[i] for i, value in enumerate(self.y)]
        self.basis[leaving] = entering
        return step


def _basis_state(model: _Model, basis: Sequence[int], phase: int) -> _BasisState | None:
    if model.m == 0:
        return _BasisState([], fmpq_mat(0, 0), None, [], [], phase)
    matrix = _assemble_basis(model, basis)
    try:
        primal = matrix.solve(model.rhs_matrix)
    except ZeroDivisionError:
        return None
    costs_col = fmpq_mat(model.m, 1, [model.objective(j, phase) for j in basis])
    dual = matrix.transpose().solve(costs_col)
    return _BasisState(
        list(basis), None, matrix,
        [primal[i, 0] for i in range(model.m)],
        [dual[i, 0] for i in range(model.m)],
        phase,
    )


def _artificial_basis(model: _Model) -> _BasisState:
    inverse = fmpq_mat(model.m, model.m)
    for row, sign in enumerate(model.sign):
        inverse[row, row] = sign
    return _BasisState(
        [-1 - row for row in range(model.m)], inverse, None,
        [abs(value) for value in model.rhs], list(model.sign), 1,
    )


def _artificials_at_zero(state: _BasisState) -> bool:
    return all(state.x_basic[position] == 0 for position, j in enumerate(state.basis) if j < 0)


def _variable_order(j: int) -> tuple[int, int]:
    return (0, j) if j >= 0 else (1, -1 - j)


def _simplex(model: _Model, state: _BasisState) -> tuple[str, int, list[fmpq], int, int]:
    """Optimize from a feasible exact basis, retaining all linear algebra.

    Dantzig pricing makes improving moves; after a run of degenerate pivots,
    Bland's ordering is used for the rest of this solve, so cycling cannot
    prevent termination.  Nonbasic artificials never re-enter.  In phase II,
    zero basic artificials leave before any move could make them nonzero.
    """
    pivots, inversions, degenerate = 0, 0, 0
    bland = False
    while True:
        in_basis = set(state.basis)
        entering, best_cost = -1, _ZERO
        for j in range(model.n):
            if j in in_basis:
                continue
            reduced_cost = model.reduced_cost(j, state.phase, state.y)
            if reduced_cost < best_cost:
                entering, best_cost = j, reduced_cost
                if bland:
                    break
        if entering < 0:
            return "optimal", -1, [], pivots, inversions
        if state.ensure_inverse(model):
            inversions += 1
        direction = state.direction(model, entering)
        leaving = -1
        if state.phase == 2:
            pinned = [position for position, j in enumerate(state.basis) if j < 0 and direction[position] != 0]
            if pinned:
                leaving = min(pinned, key=lambda position: _variable_order(state.basis[position]))
        if leaving < 0:
            candidates = [position for position, value in enumerate(direction) if value > 0]
            if not candidates:
                return "unbounded", entering, direction, pivots, inversions
            leaving = min(candidates, key=lambda position: (state.x_basic[position] / direction[position], _variable_order(state.basis[position])))
        step = state.pivot(model, entering, leaving, direction)
        pivots += 1
        degenerate = degenerate + 1 if step == 0 else 0
        if degenerate >= max(1, model.m):
            bland = True


# --------------------------------------------------------------------------- #
# Persistent public solver
# --------------------------------------------------------------------------- #


class IncrementalRationalLP:
    """A fixed-row LP to which non-negative columns can be appended.

    ``add_column`` returns the new structural index.  Existing indices, the
    live HiGHS model, and the terminal exact basis all remain stable.  The
    retained phase-I dual also certifies subsequent infeasible masters until
    an arriving column violates it.  An exact repair becomes the next warm
    basis, regardless of which route originally supplied its columns.
    """

    def __init__(
        self,
        num_rows: int,
        rhs: Sequence[Number],
        columns: Sequence[Column] = (),
        cost: Sequence[Number] = (),
    ) -> None:
        lp = StandardFormLP.build(num_rows, columns, rhs, cost)
        self._num_rows, self._rhs = lp.num_rows, lp.rhs
        self._columns, self._cost = list(lp.columns), list(lp.cost)
        self._snapshot: StandardFormLP | None = lp
        self._model = _Model(lp)
        self._float = _FloatMaster(lp)
        self._state: _BasisState | None = None
        self._last_solution: LPSolution | None = None
        self._checked_columns = 0
        self._statistics = LPStatistics()

    @property
    def num_rows(self) -> int:
        return self._num_rows

    @property
    def num_cols(self) -> int:
        return len(self._columns)

    @property
    def statistics(self) -> LPStatistics:
        return self._statistics

    def basis_snapshot(self) -> tuple[tuple[int, ...], fmpq_mat, fmpq_mat | None, tuple[Fraction, ...]] | None:
        """Return ``(basis_columns, B_matrix, B_inverse_or_None, y)`` for the current optimal basis."""
        if self._state is None or self._last_solution is None or self._last_solution.status is not LPStatus.OPTIMAL:
            return None
        state = self._state
        basis_mat = state._basis_matrix(self._model) if state.inverse is None else _assemble_basis(self._model, state.basis)
        return tuple(state.basis), basis_mat, state.inverse, tuple(_fr(v) for v in state.y)

    def snapshot(self) -> StandardFormLP:
        if self._snapshot is None:
            self._snapshot = StandardFormLP(self.num_rows, tuple(self._columns), self._rhs, tuple(self._cost))
        return self._snapshot

    def add_column(self, column: Column, cost: Number = 0) -> int:
        canonical, exact_cost = _canonical_column(self.num_rows, column), _fraction(cost)
        # Validation precedes every mutation, including the live backend.
        self._float.append(canonical, exact_cost)
        index = self.num_cols
        self._columns.append(canonical)
        self._cost.append(exact_cost)
        self._model.append(canonical, exact_cost)
        self._snapshot = None
        return index

    def _accept_hint(self, hint: _Hint, phase: int) -> bool:
        basis = list(hint.basic_columns) + [-1 - row for row in hint.basic_rows]
        if len(basis) != self.num_rows or len(set(basis)) != self.num_rows:
            return False
        if any(j >= self.num_cols or j < -self.num_rows for j in basis):
            return False
        if self._state is not None and set(basis) == set(self._state.basis):
            state = self._state
            state.set_phase(self._model, phase)
        else:
            state = _basis_state(self._model, basis, phase)
            self._statistics = replace(self._statistics, basis_solves=self._statistics.basis_solves + 1)
        if state is None or any(value < 0 for value in state.x_basic):
            return False
        if phase == 2 and not _artificials_at_zero(state):
            return False
        self._state = state
        return True

    def _numeric(self, phase: int) -> tuple[_Hint, bool]:
        self._float.set_phase(phase)
        if self._state is not None:
            self._float.set_basis(self._state)
        hint = self._float.hint()
        self._statistics = replace(self._statistics, highs_runs=self._statistics.highs_runs + 1)
        return hint, self._accept_hint(hint, phase)

    def _optimize_exact(self) -> tuple[str, int, list[fmpq]]:
        assert self._state is not None
        outcome, entering, direction, pivots, inversions = _simplex(self._model, self._state)
        self._statistics = replace(
            self._statistics,
            exact_pivots=self._statistics.exact_pivots + pivots,
            basis_inversions=self._statistics.basis_inversions + inversions,
        )
        return outcome, entering, direction

    def solve(self) -> LPSolution:
        """Return an exact certificate, reusing compatible terminal state."""
        start = time.perf_counter()
        lp = self.snapshot()
        hint = _Hint("not run", (), (), None, 0.0)
        highs_seconds = 0.0
        previous = self._last_solution
        if previous is not None and self._state is not None:
            cached = previous.status is LPStatus.UNBOUNDED or all(
                self._model.reduced_cost(j, self._state.phase, self._state.y) >= 0
                for j in range(self._checked_columns, self.num_cols)
            )
            if cached:
                padding = (Fraction(0),) * (self.num_cols - self._checked_columns)
                solution = replace(
                    previous,
                    x=None if previous.x is None else previous.x + padding,
                    ray=None if previous.ray is None else previous.ray + padding,
                    route="retained-certificate", highs_status="not run", highs_objective=None,
                    highs_seconds=0.0, exact_seconds=0.0,
                )
                check_solution(lp, solution)
                solution = replace(solution, exact_seconds=time.perf_counter() - start)
                self._last_solution, self._checked_columns = solution, self.num_cols
                self._statistics = replace(self._statistics, cached_solves=self._statistics.cached_solves + 1)
                return solution

        route = "retained-basis" if self._state is not None else "exact-phase-one"
        if self.num_rows and self.num_cols:
            phase = self._state.phase if self._state is not None else 2
            hint, accepted = self._numeric(phase)
            highs_seconds += hint.seconds
            if accepted:
                route = "highs-basis"
        if self._state is None:
            self._state = _artificial_basis(self._model)
            if self.num_rows and self.num_cols:
                hint, accepted = self._numeric(1)
                highs_seconds += hint.seconds
                if accepted:
                    route = "phase-one-highs-basis"

        if self._state.phase == 1:
            outcome, _, _ = self._optimize_exact()
            if outcome != "optimal":
                raise LPCertificateError("phase I became unbounded despite its non-negative objective")
            if _artificials_at_zero(self._state):
                self._state.set_phase(self._model, 2)
                if self.num_rows and self.num_cols:
                    hint, accepted = self._numeric(2)
                    highs_seconds += hint.seconds
                    if accepted:
                        route += "+phase-two-highs-basis"
            else:
                solution = LPSolution(
                    LPStatus.INFEASIBLE, None, None, tuple(_fr(value) for value in self._state.y), None,
                    route, hint.status, None, highs_seconds, 0.0,
                )
                return self._finish(solution, lp, start, highs_seconds)

        outcome, entering, direction = self._optimize_exact()
        x = [Fraction(0)] * self.num_cols
        for position, j in enumerate(self._state.basis):
            if j >= 0:
                x[j] = _fr(self._state.x_basic[position])
        if outcome == "optimal":
            objective = sum((cost * value for cost, value in zip(lp.cost, x)), Fraction(0))
            solution = LPSolution(
                LPStatus.OPTIMAL, objective, tuple(x), tuple(_fr(value) for value in self._state.y), None,
                route, hint.status, hint.objective, highs_seconds, 0.0,
            )
        else:
            ray = [Fraction(0)] * self.num_cols
            ray[entering] = Fraction(1)
            for position, j in enumerate(self._state.basis):
                if j >= 0:
                    ray[j] = -_fr(direction[position])
            solution = LPSolution(
                LPStatus.UNBOUNDED, None, tuple(x), None, tuple(ray),
                route, hint.status, hint.objective, highs_seconds, 0.0,
            )
        return self._finish(solution, lp, start, highs_seconds)

    def _finish(self, solution: LPSolution, lp: StandardFormLP, start: float, highs_seconds: float) -> LPSolution:
        check_solution(lp, solution)
        assert self._state is not None
        self._float.set_phase(self._state.phase)
        self._float.set_basis(self._state)
        solution = replace(solution, exact_seconds=time.perf_counter() - start - highs_seconds)
        self._last_solution, self._checked_columns = solution, self.num_cols
        return solution


def solve(lp: StandardFormLP) -> LPSolution:
    """Solve once through the same primitive used by incremental masters."""
    return IncrementalRationalLP(lp.num_rows, lp.rhs, lp.columns, lp.cost).solve()
