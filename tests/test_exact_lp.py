"""The exact LP layer: every outcome is a verified certificate, and no float is read as a fact."""

from __future__ import annotations

import random
from fractions import Fraction as Fr

import highspy
import numpy as np
import pytest
import z3

import semarb.core.exact_lp as exact_lp
from semarb.core.exact_lp import (
    LPCertificateError,
    LPSolution,
    LPStatus,
    StandardFormLP,
    check_solution,
    highs_model,
    solve,
)


def random_lp(rng: random.Random) -> StandardFormLP:
    m, n = rng.randint(1, 6), rng.randint(1, 10)
    columns = [
        {i: Fr(rng.randint(-4, 4), rng.randint(1, 5)) for i in range(m) if rng.random() < 0.6}
        for _ in range(n)
    ]
    if rng.random() < 0.6:  # feasible by construction, usually degenerate
        point = [Fr(rng.randint(0, 3), rng.randint(1, 4)) if rng.random() < 0.5 else Fr(0) for _ in range(n)]
        rhs = [sum((c.get(i, 0) * point[j] for j, c in enumerate(columns)), Fr(0)) for i in range(m)]
    else:
        rhs = [Fr(rng.randint(-3, 3), rng.randint(1, 3)) for _ in range(m)]
    if m >= 2 and rng.random() < 0.3:  # a dependent row, consistent or not
        for column in columns:
            if 0 in column:
                column[m - 1] = column[0] * 2
            else:
                column.pop(m - 1, None)
        rhs[m - 1] = rhs[0] * 2 + (0 if rng.random() < 0.7 else 1)
    cost = [Fr(rng.randint(-2, 6), rng.randint(1, 3)) for _ in range(n)]
    return StandardFormLP.build(m, columns, rhs, cost)


def z3_outcome(lp: StandardFormLP):
    """The LP solved by Z3's exact rational optimizer: an independent exact route."""

    def num(x: Fr):
        return z3.RealVal(f"{x.numerator}/{x.denominator}")

    xs = [z3.Real(f"x{j}") for j in range(lp.num_cols)]
    rows = [[] for _ in range(lp.num_rows)]
    for j, column in enumerate(lp.columns):
        for i, value in column:
            rows[i].append(num(value) * xs[j])
    optimizer = z3.Optimize()
    optimizer.add(*(x >= 0 for x in xs))
    for i, terms in enumerate(rows):
        optimizer.add(z3.Sum(terms) == num(lp.rhs[i]) if terms else num(lp.rhs[i]) == 0)
    handle = optimizer.minimize(z3.Sum([num(c) * x for c, x in zip(lp.cost, xs)]))
    if optimizer.check() != z3.sat:
        return LPStatus.INFEASIBLE, None
    value = optimizer.lower(handle)
    if not (z3.is_rational_value(value) or z3.is_int_value(value)):
        return LPStatus.UNBOUNDED, None  # Z3 reports -oo
    return LPStatus.OPTIMAL, Fr(str(value))


def test_random_programs_match_z3_exactly_and_carry_verified_certificates():
    rng = random.Random(41)
    seen = {status: 0 for status in LPStatus}
    for _ in range(300):
        lp = random_lp(rng)
        solution = solve(lp)
        check_solution(lp, solution)  # solve() already did; this is the same kernel, rerun
        status, objective = z3_outcome(lp)
        assert solution.status is status
        if status is LPStatus.OPTIMAL:
            assert solution.objective == objective
            assert abs(float(solution.objective) - solution.highs_objective) < 1e-7
        seen[solution.status] += 1
    assert all(count > 20 for count in seen.values()), seen


def test_exact_simplex_without_a_numerical_proposal_matches_z3(monkeypatch):
    """Exercise exact recovery directly, independently of numerical route labels."""
    monkeypatch.setattr(
        exact_lp._FloatMaster,
        "hint",
        lambda self: exact_lp._Hint("no numerical proposal", (), (), None, 0.0),
    )
    rng = random.Random(41)
    seen = {status: 0 for status in LPStatus}
    for _ in range(100):
        lp = random_lp(rng)
        solution = solve(lp)
        status, objective = z3_outcome(lp)
        assert solution.status is status
        assert solution.objective == objective
        check_solution(lp, solution)
        seen[status] += 1
    assert all(count > 5 for count in seen.values()), seen


def test_every_column_is_unbounded_above_in_the_highs_model():
    rng = random.Random(5)
    for _ in range(20):
        model = highs_model(random_lp(rng))
        assert np.all(np.asarray(model.col_lower_) == 0.0)
        assert np.all(np.asarray(model.col_upper_) == highspy.kHighsInf)
        assert np.array_equal(np.asarray(model.row_lower_), np.asarray(model.row_upper_))


def test_degenerate_vertex_has_zero_dual_residual_and_no_negative_reduced_cost():
    """Seam S3: a simplex with a redundant normalization row, optimum at a degenerate vertex."""
    # lambda on a simplex, two marginal rows that both pin lambda_0 = 1, plus normalization.
    columns = [{0: 1, 1: 1, 2: 1}, {0: 1}, {0: 1}, {0: 1, 1: 0, 2: 0}]
    lp = StandardFormLP.build(3, columns, [1, 1, 1], [3, 1, 2, 5])
    solution = solve(lp)
    assert solution.status is LPStatus.OPTIMAL
    assert solution.x == (Fr(1), Fr(0), Fr(0), Fr(0))
    dual = sum(b * y for b, y in zip(lp.rhs, solution.y))
    assert solution.objective - dual == 0  # an exact zero, not a tolerance
    for j, column in enumerate(lp.columns):
        assert lp.cost[j] - sum(v * solution.y[i] for i, v in column) >= 0


def test_mass_of_1e_minus_14_is_kept_in_the_support():
    eps = Fr(1, 10**14)
    # x1 is forced to eps by the second row; x0 takes the rest.
    lp = StandardFormLP.build(2, [{0: 1}, {0: 1, 1: 1}], [1, eps], [0, 1])
    solution = solve(lp)
    assert solution.x == (1 - eps, eps)
    assert solution.support() == (0, 1)
    assert solution.objective == eps
    # A variant where the tiny column must be basic to reach optimality.
    lp = StandardFormLP.build(2, [{0: 1}, {0: 1, 1: 1}, {1: 1}], [1, eps], [1, 3, 5])
    solution = solve(lp)
    assert solution.x == (1 - eps, eps, 0) and solution.support() == (0, 1)


def test_zero_coefficients_are_structural_zeros():
    lp = StandardFormLP.build(1, [{0: 0}, {0: Fr(1, 10**13)}], [Fr(1, 10**13)], [1, 1])
    assert lp.columns[0] == () and lp.columns[1] == ((0, Fr(1, 10**13)),)
    assert solve(lp).x == (0, 1)


def test_infeasible_and_unbounded_come_with_certificates():
    infeasible = StandardFormLP.build(2, [{0: 1, 1: 1}], [1, 2], [1])
    solution = solve(infeasible)
    assert solution.status is LPStatus.INFEASIBLE and solution.objective is None
    assert sum(b * y for b, y in zip(infeasible.rhs, solution.y)) > 0
    unbounded = StandardFormLP.build(1, [{0: 1}, {0: -1}], [1], [-1, 0])
    solution = solve(unbounded)
    assert solution.status is LPStatus.UNBOUNDED
    assert all(r >= 0 for r in solution.ray) and sum(c * r for c, r in zip(unbounded.cost, solution.ray)) < 0


def test_the_kernel_rejects_wrong_certificates():
    lp = StandardFormLP.build(1, [{0: 1}, {0: 1}], [1], [1, 2])
    good = solve(lp)

    def altered(**changes) -> LPSolution:
        fields = {name: getattr(good, name) for name in good.__dataclass_fields__}
        fields.update(changes)
        return LPSolution(**fields)

    check_solution(lp, good)
    with pytest.raises(LPCertificateError):  # feasible but not optimal
        check_solution(lp, altered(x=(Fr(0), Fr(1)), objective=Fr(2)))
    with pytest.raises(LPCertificateError):  # infeasible point
        check_solution(lp, altered(x=(Fr(1, 2), Fr(0))))
    with pytest.raises(LPCertificateError):  # dual infeasible
        check_solution(lp, altered(y=(Fr(2),)))
    with pytest.raises(LPCertificateError):  # claims infeasibility of a feasible LP
        check_solution(lp, altered(status=LPStatus.INFEASIBLE, y=(Fr(1),)))
    with pytest.raises(LPCertificateError):  # off by 1e-14
        check_solution(lp, altered(x=(1 - Fr(1, 10**14), Fr(0))))


def test_each_kernel_check_is_load_bearing():
    """Forgeries that agree with the true solution on everything but one condition."""

    def forged(solution: LPSolution, **changes) -> LPSolution:
        fields = {name: getattr(solution, name) for name in solution.__dataclass_fields__}
        fields.update(changes)
        return LPSolution(**fields)

    # Dual infeasible, yet b.y still equals the optimum: only the reduced costs give it away.
    lp = StandardFormLP.build(2, [{0: 1}, {1: 1}, {0: 1, 1: 1}], [1, 1], [1, 1, 5])
    good = solve(lp)
    assert good.objective == 2 and good.y == (1, 1)
    with pytest.raises(LPCertificateError, match="reduced cost"):
        check_solution(lp, forged(good, y=(Fr(3), Fr(-1))))
    # Primal off by 1e-14 on a zero-cost column: objectives still agree, A x = b does not.
    lp = StandardFormLP.build(1, [{0: 1}, {0: 1}], [1], [1, 0])
    good = solve(lp)
    assert good.x == (0, 1) and good.objective == 0
    with pytest.raises(LPCertificateError, match="A x != b"):
        check_solution(lp, forged(good, x=(Fr(0), 1 - Fr(1, 10**14))))
    with pytest.raises(LPCertificateError, match="negative primal"):
        check_solution(lp, forged(good, x=(Fr(-1, 10**14), 1 + Fr(1, 10**14))))
    # A Farkas vector that is off by 1e-14 on one column.
    infeasible = StandardFormLP.build(2, [{0: 1, 1: 1}], [1, 2], [1])
    bad = solve(infeasible)
    assert bad.status is LPStatus.INFEASIBLE
    with pytest.raises(LPCertificateError, match="Farkas"):
        check_solution(infeasible, forged(bad, y=(Fr(-1) + Fr(1, 10**14), Fr(1))))
    # A ray that does not stay on the constraints.
    unbounded = StandardFormLP.build(1, [{0: 1}, {0: -1}], [1], [-1, 0])
    ray = solve(unbounded)
    with pytest.raises(LPCertificateError, match="A ray != 0"):
        check_solution(unbounded, forged(ray, ray=(Fr(1), 1 - Fr(1, 10**14))))


def test_empty_shapes():
    assert solve(StandardFormLP.build(0, [{}, {}], [], [1, 0])).objective == 0
    assert solve(StandardFormLP.build(0, [{}], [], [-1])).status is LPStatus.UNBOUNDED
    assert solve(StandardFormLP.build(1, [], [0], [])).status is LPStatus.OPTIMAL
    assert solve(StandardFormLP.build(1, [], [1], [])).status is LPStatus.INFEASIBLE
