//! Exact sparse linear and nonlinear portfolio certificates over the entire declared dimension.
//!
//! Row-major coefficients describe one matrix; absent coordinates are exact zero. A nonzero
//! outside the declared shape, repeated coordinate or unordered coordinate is rejected. The
//! checker never receives the optimizer's active-column subset: it initializes every row/column,
//! accumulates every coefficient, and tests every dual inequality, including all omitted columns.
//! Storage is linear in the coefficient count and dimensions; no dense portfolio matrix is built.

pub mod incremental;

use crate::certificate::{
    check_lp_dual, check_lp_primal_nonneg, dot_q, RejectReason, Verdict, WitnessKind, WitnessLoc,
};
use crate::growth_certificate::{
    after_cost_row, candidate_logs, check_adverse_laws, matrix_vector, negate_vector,
    probability_law, tangent_data, transpose_vector, CheckedGrowth, GrowthCertificate,
    ProjectedCredalDomain,
};
use crate::num::{Cmp, PosQ, Sign, Q};
use crate::opt::Opt;
use alloc::vec::Vec;

#[derive(Clone, PartialEq, Eq)]
pub struct SparseCoefficient {
    pub row: usize,
    pub column: usize,
    pub value: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct SparseMatrix {
    pub rows: usize,
    pub columns: usize,
    pub coefficients: Vec<SparseCoefficient>,
}

/// Identical economic data to GrowthProblem, with only its portfolio matrix stored sparsely.
#[derive(Clone, PartialEq, Eq)]
pub struct SparseGrowthProblem {
    pub portfolio_a: SparseMatrix,
    pub portfolio_b: Vec<Q>,
    pub credal: ProjectedCredalDomain,
    pub bankroll: PosQ,
    pub base_cash: Vec<Q>,
    pub fixed_cost: Vec<Q>,
    pub cash_flow: Vec<Vec<Q>>,
    pub unit_cost: Vec<Vec<Q>>,
    pub continuation: Vec<Q>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CheckedSparseLp {
    pub primal_objective: Q,
    pub dual_objective: Q,
    pub gap: Q,
}

fn le(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less | Cmp::Equal)
}

pub fn check_sparse_structure(matrix: &SparseMatrix) -> Verdict<bool> {
    let mut i = 0;
    while i < matrix.coefficients.len() {
        let coefficient = &matrix.coefficients[i];
        if coefficient.row >= matrix.rows || coefficient.column >= matrix.columns {
            return Verdict::Rejected {
                reason: RejectReason::InvalidIndex,
            };
        }
        if i > 0 {
            let previous = &matrix.coefficients[i - 1];
            if coefficient.row < previous.row
                || (coefficient.row == previous.row && coefficient.column <= previous.column)
            {
                return Verdict::Rejected {
                    reason: RejectReason::SparseCoordinateOrder,
                };
            }
        }
        i += 1;
    }
    Verdict::Established { checked: true }
}

fn zeros(length: usize) -> Vec<Q> {
    let mut values = Vec::new();
    let mut i = 0;
    while i < length {
        values.push(Q::zero());
        i += 1;
    }
    values
}

/// One scatter accumulation computes either Ax or Aᵀy. Every output coordinate starts at zero,
/// including coordinates having no explicit coefficients. No active-column list enters this path.
fn sparse_product(matrix: &SparseMatrix, values: &[Q], transposed: bool) -> Opt<Vec<Q>> {
    let input = if transposed {
        matrix.rows
    } else {
        matrix.columns
    };
    let output = if transposed {
        matrix.columns
    } else {
        matrix.rows
    };
    if values.len() != input {
        return Opt::None;
    }
    match check_sparse_structure(matrix) {
        Verdict::Established { .. } => (),
        Verdict::Rejected { .. } | Verdict::Refuted { .. } => return Opt::None,
    }
    let mut result = zeros(output);
    let mut i = 0;
    while i < matrix.coefficients.len() {
        let coefficient = &matrix.coefficients[i];
        let from = if transposed {
            coefficient.row
        } else {
            coefficient.column
        };
        let to = if transposed {
            coefficient.column
        } else {
            coefficient.row
        };
        let product = coefficient.value.mul(&values[from]);
        let total = result[to].add(&product);
        result[to] = total;
        i += 1;
    }
    Opt::Some { value: result }
}

pub fn sparse_matrix_vector(matrix: &SparseMatrix, values: &[Q]) -> Opt<Vec<Q>> {
    sparse_product(matrix, values, false)
}

pub fn sparse_transpose_vector(matrix: &SparseMatrix, values: &[Q]) -> Opt<Vec<Q>> {
    sparse_product(matrix, values, true)
}

pub fn check_sparse_primal(matrix: &SparseMatrix, b: &[Q], primal: &[Q]) -> Verdict<bool> {
    if b.len() != matrix.rows || primal.len() != matrix.columns {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match check_lp_primal_nonneg(primal) {
        Verdict::Established { .. } => (),
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            };
        }
    }
    let activity = match sparse_matrix_vector(matrix, primal) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            }
        }
    };
    check_sparse_equal(&activity, b)
}

fn check_sparse_equal(activity: &[Q], b: &[Q]) -> Verdict<bool> {
    let mut i = 0;
    while i < b.len() {
        let difference = activity[i].sub(&b[i]);
        if !difference.is_zero() {
            return Verdict::Refuted {
                kind: WitnessKind::LpPrimalEquality,
                loc: WitnessLoc::Index { index: i },
                violation: difference.abs(),
            };
        }
        i += 1;
    }
    Verdict::Established { checked: true }
}

pub fn check_sparse_dual(matrix: &SparseMatrix, c: &[Q], dual: &[Q]) -> Verdict<bool> {
    if c.len() != matrix.columns || dual.len() != matrix.rows {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let activity = match sparse_transpose_vector(matrix, dual) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            }
        }
    };
    let mut j = 0;
    while j < c.len() {
        if !le(&activity[j], &c[j]) {
            return Verdict::Refuted {
                kind: WitnessKind::LpDualInfeasible,
                loc: WitnessLoc::Index { index: j },
                violation: activity[j].sub(&c[j]),
            };
        }
        j += 1;
    }
    Verdict::Established { checked: true }
}

/// Minimize cᵀx subject to Ax=b,x>=0. Feasible primal/dual witnesses establish their actual
/// objective values and nonnegative gap; exact optimality is the special case gap=0.
pub fn check_sparse_lp(
    matrix: &SparseMatrix,
    b: &[Q],
    c: &[Q],
    primal: &[Q],
    dual: &[Q],
) -> Verdict<CheckedSparseLp> {
    match check_sparse_primal(matrix, b, primal) {
        Verdict::Established { .. } => (),
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    match check_sparse_dual(matrix, c, dual) {
        Verdict::Established { .. } => (),
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    let primal_objective = match dot_q(c, primal) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    let dual_objective = match dot_q(b, dual) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    let gap = primal_objective.sub(&dual_objective);
    if gap.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::WeakDualityViolated,
        };
    }
    Verdict::Established {
        checked: CheckedSparseLp {
            primal_objective,
            dual_objective,
            gap,
        },
    }
}

pub fn after_cost_affine(
    problem: &SparseGrowthProblem,
    columns: usize,
) -> Opt<(Vec<Q>, Vec<Vec<Q>>)> {
    let n = problem.base_cash.len();
    if n == 0
        || problem.fixed_cost.len() != n
        || problem.cash_flow.len() != n
        || problem.unit_cost.len() != n
        || problem.continuation.len() != n
    {
        return Opt::None;
    }
    let mut base = Vec::new();
    let mut exposure = Vec::new();
    let mut i = 0usize;
    while i < n {
        let row = match after_cost_row(
            &problem.cash_flow[i],
            &problem.unit_cost[i],
            &problem.bankroll,
            columns,
        ) {
            Opt::Some { value } => value,
            Opt::None => return Opt::None,
        };
        base.push(
            problem.base_cash[i]
                .sub(&problem.fixed_cost[i])
                .over(Sign::Pos, &problem.bankroll),
        );
        exposure.push(row);
        i += 1;
    }
    Opt::Some {
        value: (base, exposure),
    }
}

pub fn check_sparse_growth(
    problem: &SparseGrowthProblem,
    witness: &GrowthCertificate,
) -> Verdict<CheckedGrowth> {
    let n = problem.base_cash.len();
    let columns = witness.candidate.len();
    if n == 0 || columns == 0 || witness.adverse_lifts.is_empty() {
        return Verdict::Rejected {
            reason: RejectReason::EmptyInput,
        };
    }
    if witness.reference.len() != n
        || problem.credal.projection.len() != n
        || witness.mixture.len() != witness.adverse_lifts.len()
    {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    if witness.maximum_gap.is_negative() {
        return Verdict::Rejected {
            reason: RejectReason::NegativeQuantity,
        };
    }
    let lift_columns = problem.credal.projection[0].len();
    if lift_columns == 0 || !probability_law(&witness.mixture) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidProjection,
        };
    }
    match check_sparse_primal(
        &problem.portfolio_a,
        &problem.portfolio_b,
        &witness.candidate,
    ) {
        Verdict::Established { .. } => {}
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    let (base, exposure) = match after_cost_affine(problem, columns) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    let contribution = match matrix_vector(&exposure, &witness.candidate) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    let (candidate_wealth, lower_values, reference_upper) = match candidate_logs(
        &base,
        &contribution,
        &witness.reference,
        &problem.continuation,
        witness.log_terms,
    ) {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    };
    let probability_cost =
        match transpose_vector(&problem.credal.projection, &lower_values, lift_columns) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                }
            }
        };
    match check_lp_dual(
        &problem.credal.a,
        &probability_cost,
        &witness.probability_dual,
    ) {
        Verdict::Established { .. } => {}
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    let lower = match dot_q(&problem.credal.b, &witness.probability_dual) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    let adverse_laws = match check_adverse_laws(&problem.credal, &witness.adverse_lifts) {
        Verdict::Established { checked } => checked,
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    };
    let adverse_law = match transpose_vector(&adverse_laws, &witness.mixture, n) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    let (scaled_law, tangent_constant) = match tangent_data(
        &base,
        &witness.reference,
        &reference_upper,
        &problem.continuation,
        &adverse_law,
    ) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::LogDomain,
            }
        }
    };
    let coefficients = match transpose_vector(&exposure, &scaled_law, columns) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    let portfolio_cost = negate_vector(&coefficients);
    match check_sparse_dual(
        &problem.portfolio_a,
        &portfolio_cost,
        &witness.portfolio_dual,
    ) {
        Verdict::Established { .. } => {}
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    let dual_value = match dot_q(&problem.portfolio_b, &witness.portfolio_dual) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    let upper = tangent_constant.sub(&dual_value);
    if !le(&lower, &upper) {
        return Verdict::Rejected {
            reason: RejectReason::WeakDualityViolated,
        };
    }
    let gap = upper.sub(&lower);
    if !le(&gap, &witness.maximum_gap) {
        return Verdict::Rejected {
            reason: RejectReason::GrowthGapTooWide,
        };
    }
    Verdict::Established {
        checked: CheckedGrowth {
            lower,
            upper,
            gap,
            candidate_wealth,
            adverse_law,
        },
    }
}
