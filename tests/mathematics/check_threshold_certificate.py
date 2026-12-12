"""Exact affine subhedge checks for the normal top-k/final-floor formula.

The mathematical completeness statement, for nonnegative slopes, is proved in
docs/mathematics/threshold_settlement.md, Section 6. This standalone reference does not authenticate native
source domains or exceptional settlement branches. All arithmetic is rational;
there are no floating roots or sample-grid admissions.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import accumulate, product


@dataclass(frozen=True)
class Verdict:
    established: bool
    checked_branches: int
    failed_branch: tuple | None = None


def check_affine_floor(
    binary_weights: tuple[Q, ...],
    graded_weights: tuple[Q, ...],
    k: int,
    denominator: int,
    intercept: Q,
) -> Verdict:
    """Check intercept + w.y <= floor(M * top_k_product(y)) / M.

    Binary coordinates range over {0,1}; graded coordinates range over [0,1].
    A rejected input or certificate is not an approximation to acceptance.
    """
    weights = binary_weights + graded_weights
    if (
        not isinstance(k, int)
        or not 1 <= k <= len(weights)
        or not isinstance(denominator, int)
        or denominator <= 0
        or not isinstance(intercept, Q)
        or any(not isinstance(w, Q) or w < 0 for w in weights)
    ):
        return Verdict(False, 0, ("input",))
    binary = tuple(sorted(binary_weights, reverse=True))
    graded = tuple(sorted(graded_weights, reverse=True))
    B = (Q(0), *accumulate(binary))
    W = (Q(0), *accumulate(graded))
    total = B[-1] + W[-1]
    checked = 1
    if intercept > 1 - total:
        return Verdict(False, checked, ("all_ones",))
    for r in range(min(len(binary), k - 1) + 1):
        h = k - r
        if h > len(graded):
            checked += 1
            if intercept > -B[r] - W[-1]:
                return Verdict(False, checked, ("zero", r))
            continue
        for q in range(h):
            d = h - q
            S = W[-1] - W[q]
            Sd = S**d
            for j in range(denominator):
                checked += 1
                A = Q(j, denominator) - B[r] - W[q] - intercept
                if A < 0 or A**d < Sd * Q(j + 1, denominator):
                    return Verdict(False, checked, ("bin", r, q, j))
    return Verdict(True, checked)


def payout(y: tuple[Q, ...], k: int, denominator: int) -> Q:
    p = Q(1)
    for x in sorted(y, reverse=True)[:k]:
        p *= x
    return Q((p * denominator).__floor__(), denominator)


def _self_test() -> None:
    half = Q(1, 2)
    mixed = check_affine_floor((half, half), (half,), 2, 100, Q(-101, 200))
    assert mixed.established and mixed.checked_branches == 102
    assert not check_affine_floor((half, half), (half,), 2, 100, Q(-1, 2)).established
    known_no = (Q(1), Q(0), Q(1, 200))
    assert payout(known_no, 2, 100) == 0
    assert half * sum(known_no) - half > 0

    all_graded = check_affine_floor((), (half, half, half), 2, 100, Q(-229, 400))
    assert all_graded.established and all_graded.checked_branches == 201
    assert not check_affine_floor((), (half, half, half), 2, 100, Q(-1431, 2500)).established
    known_no = (Q(7483, 10000),) * 3
    assert payout(known_no, 2, 100) < half * sum(known_no) - Q(1431, 2500)

    # The zero-product binary stratum is essential even when the active bins pass.
    absent_zero_stratum = check_affine_floor((Q(0), Q(0)), (Q(1),), 2, 100, Q(-1, 100))
    assert absent_zero_stratum.failed_branch == ("zero", 0)
    assert payout((Q(0), Q(0), Q(1)), 2, 100) == 0

    # A squared inequality alone does not establish a nonnegative-root inequality.
    A, S, u, d = Q(-1), Q(1), Q(1, 100), 2
    assert A**d >= S**d * u and A < 0

    # An independent finite grid tests the actual final-floor evaluator against a
    # proved certificate; these samples are regression controls, not the proof.
    grid = tuple(Q(i, 10) for i in range(11))
    for y in product(grid, repeat=3):
        assert half * sum(y) - Q(229, 400) <= payout(y, 2, 100)
    for binary in product((Q(0), Q(1)), repeat=2):
        for graded in (Q(0), Q(1, 200), Q(1, 100), Q(99, 100), Q(1)):
            y = (*binary, graded)
            assert half * sum(y) - Q(101, 200) <= payout(y, 2, 100)
    print("PASS: exact mixed/all-graded certificates, known-no mutations, zero stratum, sign control, 1351 payout states")


if __name__ == "__main__":
    _self_test()
