"""Independent mathematical and persistence checks for the exact LP primitive."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations
import math
import random

from flint import fmpq_mat
import pytest

import semarb.core.exact_lp as exact
from semarb.core.exact_lp import (
    IncrementalRationalLP,
    LPCertificateError,
    LPSolution,
    LPStatus,
    StandardFormLP,
    check_solution,
    highs_model,
    solve,
)


def _claim(status, *, objective=None, x=None, y=None, ray=None):
    return LPSolution(status, objective, x, y, ray, "external", "not run", None, 0.0, 0.0)


def _without_numeric_hints(monkeypatch):
    monkeypatch.setattr(exact._FloatMaster, "hint", lambda self: exact._Hint("no proposal", (), (), None, 0.0))


def _gaussian(matrix, rhs):
    """A small independent Fraction eliminator, used only by enumeration."""
    size = len(rhs)
    rows = [[F(value) for value in row] + [F(value)] for row, value in zip(matrix, rhs)]
    for column in range(size):
        pivot = next((row for row in range(column, size) if rows[row][column]), None)
        if pivot is None:
            return None
        rows[column], rows[pivot] = rows[pivot], rows[column]
        divisor = rows[column][column]
        rows[column] = [value / divisor for value in rows[column]]
        for row in range(size):
            if row != column:
                multiple = rows[row][column]
                rows[row] = [a - multiple * b for a, b in zip(rows[row], rows[column])]
    return [row[-1] for row in rows]


def _enumerated_optimum(lp):
    """Enumerate every basis of a bounded full-row-rank test LP."""
    dense = [dict(column) for column in lp.columns]
    values = []
    for basis in combinations(range(lp.num_cols), lp.num_rows):
        matrix = [[dense[j].get(row, F(0)) for j in basis] for row in range(lp.num_rows)]
        primal = _gaussian(matrix, lp.rhs)
        if primal is not None and all(value >= 0 for value in primal):
            values.append(sum((lp.cost[j] * value for j, value in zip(basis, primal)), F(0)))
    assert values, "fixture must have a feasible vertex"
    return min(values)


def test_construction_owns_canonical_exact_data():
    column = [(1, 0.1), (0, 3), (0, -3), (1, F(1, 10))]
    lp = StandardFormLP(2, [column], [0, 1.0], [2])
    column.append((0, 999))
    assert lp.columns == (((1, F(0.1) + F(1, 10)),),)
    assert lp.rhs == (F(0), F(1))
    assert lp.cost == (F(2),)
    assert all(type(value) is F for value in lp.rhs + lp.cost)
    assert all(type(value) is F for col in lp.columns for _, value in col)


@pytest.mark.parametrize("num_rows, columns, rhs, cost, error", [
    (-1, [], [], [], ValueError),
    (True, [], [0], [], TypeError),
    (1.0, [], [0], [], TypeError),
    (1, [], [], [], ValueError),
    (1, [{}], [0], [], ValueError),
    (1, [{1: 2}], [0], [0], ValueError),
    (1, [{-1: 2}], [0], [0], ValueError),
    (1, [{0.0: 2}], [0], [0], TypeError),
    (1, [{False: 2}], [0], [0], TypeError),
    (1, [{0: math.inf}], [0], [0], ValueError),
    (1, [{}], [math.nan], [0], ValueError),
    (1, [{}], [0], [True], TypeError),
])
def test_invalid_model_data_rejected_on_every_construction_route(num_rows, columns, rhs, cost, error):
    with pytest.raises(error):
        StandardFormLP(num_rows, columns, rhs, cost)
    with pytest.raises(error):
        StandardFormLP.build(num_rows, columns, rhs, cost)


def test_float_problem_data_cannot_turn_a_feasible_lp_into_a_farkas_certificate():
    lp = StandardFormLP(3, (((0, 1.0), (1, 1.0), (2, 1.0)),), (3.0, 3.0, 3.0), (0,))
    false_certificate = _claim(LPStatus.INFEASIBLE, y=(F(10**16), F(1), F(-10**16)))
    with pytest.raises(LPCertificateError, match="Farkas certificate violated"):
        check_solution(lp, false_certificate)
    feasible = _claim(LPStatus.OPTIMAL, objective=F(0), x=(F(3),), y=(F(0),) * 3)
    check_solution(lp, feasible)


@pytest.mark.parametrize("field, value", [
    ("objective", 1.0),
    ("objective", 1),
    ("x", (1.0,)),
    ("y", (1.0,)),
    ("ray", (0.0,)),
])
def test_certificate_scalars_are_never_silently_normalized(field, value):
    lp = StandardFormLP.build(1, [{0: 1}], [1], [1])
    valid = _claim(LPStatus.OPTIMAL, objective=F(1), x=(F(1),), y=(F(1),))
    check_solution(lp, valid)
    with pytest.raises(LPCertificateError, match="exact Fraction"):
        check_solution(lp, replace(valid, **{field: value}))


def test_checker_rejects_wrong_status_and_false_exact_witnesses():
    lp = StandardFormLP.build(1, [{0: 1}], [1], [1])
    candidates = [
        _claim("optimal", objective=F(1), x=(F(1),), y=(F(1),)),
        _claim(LPStatus.OPTIMAL, objective=F(1), x=(F(2),), y=(F(1),)),
        _claim(LPStatus.OPTIMAL, objective=F(1), x=(F(1),), y=(F(2),)),
        _claim(LPStatus.INFEASIBLE, y=(F(1),)),
        _claim(LPStatus.UNBOUNDED, x=(F(1),), ray=(F(1),)),
    ]
    for candidate in candidates:
        with pytest.raises(LPCertificateError):
            check_solution(lp, candidate)


@pytest.mark.parametrize("lp, status, objective", [
    (StandardFormLP.build(1, [{0: 1}, {0: 1}], [1], [1, 2]), LPStatus.OPTIMAL, F(1)),
    (StandardFormLP.build(1, [{0: 1}], [-1], [0]), LPStatus.INFEASIBLE, None),
    (StandardFormLP.build(1, [{0: 1}, {}], [1], [0, -1]), LPStatus.UNBOUNDED, None),
    (StandardFormLP.build(0, [{}], [], [-1]), LPStatus.UNBOUNDED, None),
    (StandardFormLP.build(0, [{}], [], [1]), LPStatus.OPTIMAL, F(0)),
    (StandardFormLP.build(0, [], [], []), LPStatus.OPTIMAL, F(0)),
    (StandardFormLP.build(1, [], [1], []), LPStatus.INFEASIBLE, None),
    (StandardFormLP.build(1, [], [0], []), LPStatus.OPTIMAL, F(0)),
    (StandardFormLP.build(2, [{0: 1, 1: 1}], [1, 1], [3]), LPStatus.OPTIMAL, F(3)),
])
def test_all_statuses_and_rank_deficient_boundaries(lp, status, objective):
    solution = solve(lp)
    assert solution.status is status
    assert solution.objective == objective
    check_solution(lp, solution)


@pytest.mark.parametrize("numeric", [True, False])
def test_random_bounded_optima_against_exhaustive_exact_enumeration(monkeypatch, numeric):
    if not numeric:
        _without_numeric_hints(monkeypatch)
    rng = random.Random(71341)
    for _ in range(20):
        columns = [{0: 1}, {0: 1, 1: 1}, {0: 1, 2: 1}]
        columns += [{0: 1, 1: rng.randrange(-3, 5), 2: rng.randrange(-3, 5)} for _ in range(4)]
        weights = [F(rng.randrange(1, 6)) for _ in columns]
        total = sum(weights)
        weights = [value / total for value in weights]
        rhs = [sum((F(column.get(row, 0)) * weight for column, weight in zip(columns, weights)), F(0)) for row in range(3)]
        cost = [rng.randrange(-7, 8) for _ in columns]
        lp = StandardFormLP.build(3, columns, rhs, cost)
        result = solve(lp)
        assert result.status is LPStatus.OPTIMAL
        assert result.objective == _enumerated_optimum(lp)
        check_solution(lp, result)


def test_equilibration_avoids_overflow_and_preserves_original_units():
    huge = F(10**400)
    lp = StandardFormLP.build(2, [{0: huge}, {1: 1 / huge}], [huge, 1 / huge], [huge, 1 / huge])
    floating = highs_model(lp)
    assert all(math.isfinite(value) for value in floating.a_matrix_.value_)
    assert all(math.isfinite(value) for value in floating.row_lower_)
    assert all(math.isfinite(value) for value in floating.col_cost_)
    result = solve(lp)
    assert result.status is LPStatus.OPTIMAL
    assert result.x == (F(1), F(1))
    assert result.objective == huge + 1 / huge
    assert result.highs_objective is None
    finite = solve(StandardFormLP.build(1, [{0: huge}], [huge], [F(10**100)]))
    assert finite.objective == F(10**100)
    assert finite.highs_objective == pytest.approx(1e100)


def test_extreme_appended_columns_keep_the_same_live_model():
    master = IncrementalRationalLP(1, [1], [{0: 1}], [1])
    backend = master._float.highs
    assert master.solve().objective == 1
    master.add_column({0: 10**600}, 1)
    assert master.solve().objective == F(1, 10**600)
    master.add_column({0: 1}, -(10**700))
    result = master.solve()
    assert result.objective == -(10**700)
    assert result.highs_objective is None
    assert master._float.highs is backend
    assert backend.getNumCol() == master.num_rows + master.num_cols


def test_infeasible_certificates_and_phase_one_basis_survive_appends(monkeypatch):
    _without_numeric_hints(monkeypatch)
    master = IncrementalRationalLP(3, [1, 1, 1])
    backend = master._float.highs
    assert master.solve().status is LPStatus.INFEASIBLE
    inverse = master._state.inverse
    assert master.add_column({0: -1}, 0) == 0
    assert master.solve().status is LPStatus.INFEASIBLE
    assert master._state.inverse is inverse
    assert master.statistics.cached_solves == 1
    for row in range(3):
        master.add_column({row: 1}, row + 1)
        solution = master.solve()
        assert solution.status is (LPStatus.OPTIMAL if row == 2 else LPStatus.INFEASIBLE)
        assert master._state is not None
    assert solution.objective == 6
    assert master._state.phase == 2
    assert master.statistics.basis_inversions == 0
    assert master.statistics.exact_pivots == 3
    assert backend is master._float.highs
    master.add_column({0: 1, 1: 1, 2: 1}, 1)
    assert master.solve().objective == 1
    assert master.statistics.basis_inversions == 0


def test_real_highs_reuses_phase_one_then_phase_two():
    master = IncrementalRationalLP(2, [1, 1])
    backend = master._float.highs
    assert master.solve().status is LPStatus.INFEASIBLE
    master.add_column({0: 1}, 2)
    assert master.solve().status is LPStatus.INFEASIBLE
    assert master._float.phase == 1
    master.add_column({1: 1}, 3)
    assert master.solve().objective == 5
    assert master._float.phase == 2
    master.add_column({0: 1, 1: 1}, 1)
    assert master.solve().objective == 1
    assert master._float.highs is backend


def test_exact_repair_retains_its_terminal_inverse_and_dual(monkeypatch):
    monkeypatch.setattr(exact._FloatMaster, "hint", lambda self: exact._Hint("stale numerical basis", (0,), (), 0.0, 0.0))
    master = IncrementalRationalLP(1, [1], [{0: 1}, {0: 2}], [0, -1])
    result = master.solve()
    assert result.objective == -F(1, 2)
    assert master.statistics.basis_inversions == 1
    assert master.statistics.exact_pivots == 1
    state, inverse = master._state, master._state.inverse
    master.add_column({0: 3}, 0)
    result = master.solve()
    assert result.objective == -F(1, 2)
    assert master._state is state
    assert master._state.inverse is inverse
    assert master.statistics.highs_runs == 1
    assert master.statistics.basis_inversions == 1
    assert result.route == "retained-certificate"


def test_rank_one_updates_remain_exact_after_repeated_repairs(monkeypatch):
    _without_numeric_hints(monkeypatch)
    master = IncrementalRationalLP(3, [2, 3, 5])
    for column, cost in [({0: 1}, 7), ({1: 1}, 5), ({2: 1}, 9), ({0: 1, 1: 2}, 1), ({1: 1, 2: 1}, 2), ({0: 2, 2: 1}, -1)]:
        master.add_column(column, cost)
        result = master.solve()
        check_solution(master.snapshot(), result)
        state = master._state
        rows = [[exact._ZERO] * master.num_rows for _ in range(master.num_rows)]
        for position, j in enumerate(state.basis):
            for row, value in master._model.column(j):
                rows[row][position] = value
        basis = fmpq_mat(rows)
        identity = fmpq_mat([[int(i == j) for j in range(master.num_rows)] for i in range(master.num_rows)])
        assert basis * state.inverse == identity
        assert state.inverse * basis == identity
    assert master.statistics.basis_inversions == 0
    assert master.statistics.exact_pivots > 3


def test_degenerate_pricing_switch_terminates_with_the_exact_optimum(monkeypatch):
    monkeypatch.setattr(exact._FloatMaster, "hint", lambda self: exact._Hint("degenerate basis", (4, 5, 6), (), 0.0, 0.0))
    lp = StandardFormLP.build(
        3,
        [
            {0: F(1, 2), 1: F(1, 2), 2: 1},
            {0: -F(11, 2), 1: -F(3, 2)},
            {0: -F(5, 2), 1: -F(1, 2)},
            {0: 9, 1: 1},
            {0: 1}, {1: 1}, {2: 1},
        ],
        [0, 0, 1],
        [-10, 57, 9, 24, 0, 0, 0],
    )
    master = IncrementalRationalLP(lp.num_rows, lp.rhs, lp.columns, lp.cost)
    solution = master.solve()
    assert solution.objective == _enumerated_optimum(lp) == -1
    assert master.statistics.exact_pivots < 20


def test_zero_artificials_keep_stable_indices_after_structural_appends(monkeypatch):
    _without_numeric_hints(monkeypatch)
    master = IncrementalRationalLP(2, [1, 1], [{0: 1, 1: 1}], [1])
    assert master.solve().objective == 1
    assert any(j < 0 for j in master._state.basis)
    master.add_column({0: 1}, -2)
    assert master.solve().objective == 1
    master.add_column({1: 1}, 0)
    assert master.solve().objective == -2
    check_solution(master.snapshot(), master.solve())


def test_unbounded_certificate_extends_without_reoptimization():
    master = IncrementalRationalLP(1, [1], [{0: 1}, {}], [0, -1])
    first = master.solve()
    assert first.status is LPStatus.UNBOUNDED
    count = master.statistics.highs_runs
    master.add_column({0: -1}, 10)
    second = master.solve()
    assert second.status is LPStatus.UNBOUNDED
    assert second.x == first.x + (F(0),)
    assert second.ray == first.ray + (F(0),)
    assert master.statistics.highs_runs == count
    check_solution(master.snapshot(), second)


def test_failed_append_validation_leaves_both_models_unchanged():
    master = IncrementalRationalLP(1, [1], [{0: 1}], [1])
    initial = master.snapshot()
    with pytest.raises(ValueError):
        master.add_column({1: 1}, 2)
    with pytest.raises(ValueError):
        master.add_column({0: 1}, math.inf)
    assert master.snapshot() == initial
    assert master._float.highs.getNumCol() == 2
    assert master.solve().objective == 1
