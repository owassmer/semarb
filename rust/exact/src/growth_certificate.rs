//! Certificates for nonlinear growth on a declared finite economic problem.
//!
//! `ProjectedCredalDomain` denotes all real probability vectors `p = projection * lift` for
//! nonnegative real lifts satisfying `a * lift = b`. Auxiliary LP coordinates are not outcomes.
//! The problem's outcome rows are the complete hard-solvency domain, including rows assigned zero
//! mass by every credal law. The producer must bind this declared problem to its governing payoff
//! and feasible-action representation; no unchecked coverage flag upgrades a finite sample.
//!
//! The checker recomputes after-cost wealth, log intervals, both dual objectives and every adverse
//! law. It certifies the declared problem, never a solver's own objective or purported optimum.

use crate::certificate::{
    check_lp_dual, check_lp_primal, dot_q, RejectReason, Verdict, WitnessKind, WitnessLoc,
};
use crate::logarithm::log_interval;
use crate::num::{Cmp, PosQ, Sign, Q};
use crate::opt::Opt;
use alloc::vec::Vec;

#[derive(Clone, PartialEq, Eq)]
pub struct ProjectedCredalDomain {
    pub a: Vec<Vec<Q>>,
    pub b: Vec<Q>,
    /// Outcome rows, lift-coordinate columns. The projection may include signed coefficients;
    /// membership also requires the projected vector to be a normalized nonnegative law.
    pub projection: Vec<Vec<Q>>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct GrowthProblem {
    pub portfolio_a: Vec<Vec<Q>>,
    pub portfolio_b: Vec<Q>,
    pub credal: ProjectedCredalDomain,
    pub bankroll: PosQ,
    /// Existing wealth in cash units before the candidate's fixed and variable charges.
    pub base_cash: Vec<Q>,
    pub fixed_cost: Vec<Q>,
    /// Outcome rows, portfolio-coordinate columns, in cash per position unit.
    pub cash_flow: Vec<Vec<Q>>,
    pub unit_cost: Vec<Vec<Q>>,
    /// Already certified successor value in log-wealth units. A static problem fixes these values;
    /// policy-dependent continuation belongs to the separate policy certificate.
    pub continuation: Vec<Q>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct GrowthCertificate {
    pub candidate: Vec<Q>,
    pub reference: Vec<Q>,
    pub probability_dual: Vec<Q>,
    pub adverse_lifts: Vec<Vec<Q>>,
    pub mixture: Vec<Q>,
    pub portfolio_dual: Vec<Q>,
    pub log_terms: u64,
    pub maximum_gap: Q,
}

#[derive(Clone, PartialEq, Eq)]
pub struct CheckedGrowth {
    pub lower: Q,
    pub upper: Q,
    pub gap: Q,
    pub candidate_wealth: Vec<Q>,
    pub adverse_law: Vec<Q>,
}

fn le(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less | Cmp::Equal)
}

/// Matrix-vector evaluation retains dimensions; an absent coordinate is never silently zero.
pub fn matrix_vector(a: &[Vec<Q>], x: &[Q]) -> Opt<Vec<Q>> {
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < a.len() {
        let item = match dot_q(&a[i], x) {
            Opt::Some { value } => value,
            Opt::None => return Opt::None,
        };
        out.push(item);
        i += 1;
    }
    Opt::Some { value: out }
}

/// Pull an outcome objective back to the lifted LP coordinates, `projection^T * value`.
fn transpose_column(a: &[Vec<Q>], x: &[Q], columns: usize, column: usize) -> Opt<Q> {
    if a.len() != x.len() || column >= columns {
        return Opt::None;
    }
    let mut total = Q::zero();
    let mut i = 0usize;
    while i < a.len() {
        if a[i].len() != columns {
            return Opt::None;
        }
        total = total.add(&a[i][column].mul(&x[i]));
        i += 1;
    }
    Opt::Some { value: total }
}

pub fn transpose_vector(a: &[Vec<Q>], x: &[Q], columns: usize) -> Opt<Vec<Q>> {
    if a.len() != x.len() {
        return Opt::None;
    }
    let mut out = Vec::new();
    let mut j = 0usize;
    while j < columns {
        let total = match transpose_column(a, x, columns, j) {
            Opt::Some { value } => value,
            Opt::None => return Opt::None,
        };
        out.push(total);
        j += 1;
    }
    Opt::Some { value: out }
}

pub fn probability_law(p: &[Q]) -> bool {
    if p.is_empty() {
        return false;
    }
    let mut total = Q::zero();
    let mut i = 0usize;
    while i < p.len() {
        if p[i].is_negative() {
            return false;
        }
        total = total.add(&p[i]);
        i += 1;
    }
    matches!(total.compare(&Q::one()), Cmp::Equal)
}

/// Normalize actual after-cost affine cash flows by the declared starting bankroll.
pub(crate) fn after_cost_row(
    cash_flow: &[Q],
    unit_cost: &[Q],
    bankroll: &PosQ,
    columns: usize,
) -> Opt<Vec<Q>> {
    if cash_flow.len() != columns || unit_cost.len() != columns {
        return Opt::None;
    }
    let mut row = Vec::new();
    let mut j = 0usize;
    while j < columns {
        row.push(cash_flow[j].sub(&unit_cost[j]).over(Sign::Pos, bankroll));
        j += 1;
    }
    Opt::Some { value: row }
}

pub fn after_cost_affine(problem: &GrowthProblem, columns: usize) -> Opt<(Vec<Q>, Vec<Vec<Q>>)> {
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

fn candidate_reference_upper(wealth: &Q, reference: &Q, candidate_upper: &Q, terms: u64) -> Opt<Q> {
    if matches!(wealth.compare(reference), Cmp::Equal) {
        return Opt::Some {
            value: candidate_upper.clone(),
        };
    }
    match log_interval(reference, terms) {
        Opt::Some { value } => Opt::Some { value: value.upper },
        Opt::None => Opt::None,
    }
}

fn candidate_log(
    base: &Q,
    contribution: &Q,
    reference: &Q,
    continuation: &Q,
    terms: u64,
    index: usize,
) -> Verdict<(Q, Q, Q)> {
    let wealth = base.add(contribution);
    if wealth.is_negative() {
        return Verdict::Refuted {
            kind: WitnessKind::NonPositiveWealth,
            loc: WitnessLoc::Index { index },
            violation: wealth.neg(),
        };
    }
    if wealth.is_zero() || !reference.is_positive() {
        return Verdict::Rejected {
            reason: RejectReason::LogDomain,
        };
    }
    let candidate_interval = match log_interval(&wealth, terms) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::LogDomain,
            }
        }
    };
    let upper =
        match candidate_reference_upper(&wealth, reference, &candidate_interval.upper, terms) {
            Opt::Some { value } => value,
            Opt::None => {
                return Verdict::Rejected {
                    reason: RejectReason::LogDomain,
                }
            }
        };
    Verdict::Established {
        checked: (wealth, candidate_interval.lower.add(continuation), upper),
    }
}

pub(crate) fn candidate_logs(
    base: &[Q],
    contribution: &[Q],
    reference: &[Q],
    continuation: &[Q],
    terms: u64,
) -> Verdict<(Vec<Q>, Vec<Q>, Vec<Q>)> {
    let n = base.len();
    if contribution.len() != n || reference.len() != n || continuation.len() != n {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    let mut candidate_wealth = Vec::new();
    let mut lower_values = Vec::new();
    let mut reference_upper = Vec::new();
    let mut i = 0usize;
    let mut stopped = false;
    let mut failure = Opt::None;
    while i < n && !stopped {
        match candidate_log(
            &base[i],
            &contribution[i],
            &reference[i],
            &continuation[i],
            terms,
            i,
        ) {
            Verdict::Established {
                checked: (wealth, lower, upper),
            } => {
                candidate_wealth.push(wealth);
                lower_values.push(lower);
                reference_upper.push(upper);
            }
            Verdict::Rejected { reason } => {
                failure = Opt::Some {
                    value: Verdict::Rejected { reason },
                };
                stopped = true;
            }
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                failure = Opt::Some {
                    value: Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    },
                };
                stopped = true;
            }
        }
        i += 1;
    }
    match failure {
        Opt::None => Verdict::Established {
            checked: (candidate_wealth, lower_values, reference_upper),
        },
        Opt::Some { value } => value,
    }
}

fn check_adverse_law(credal: &ProjectedCredalDomain, lift: &[Q]) -> Verdict<Vec<Q>> {
    match check_lp_primal(&credal.a, &credal.b, lift) {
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
    let law = match matrix_vector(&credal.projection, lift) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
    };
    if !probability_law(&law) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidProbabilityLaw,
        };
    }
    Verdict::Established { checked: law }
}

pub(crate) fn check_adverse_laws(
    credal: &ProjectedCredalDomain,
    adverse_lifts: &[Vec<Q>],
) -> Verdict<Vec<Vec<Q>>> {
    let mut adverse_laws = Vec::new();
    let mut k = 0usize;
    let mut stopped = false;
    let mut failure = Opt::None;
    while k < adverse_lifts.len() && !stopped {
        match check_adverse_law(credal, &adverse_lifts[k]) {
            Verdict::Established { checked } => adverse_laws.push(checked),
            Verdict::Rejected { reason } => {
                failure = Opt::Some {
                    value: Verdict::Rejected { reason },
                };
                stopped = true;
            }
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                failure = Opt::Some {
                    value: Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    },
                };
                stopped = true;
            }
        }
        k += 1;
    }
    match failure {
        Opt::None => Verdict::Established {
            checked: adverse_laws,
        },
        Opt::Some { value } => value,
    }
}

pub(crate) fn tangent_data(
    base: &[Q],
    reference: &[Q],
    reference_upper: &[Q],
    continuation: &[Q],
    adverse_law: &[Q],
) -> Opt<(Vec<Q>, Q)> {
    let n = base.len();
    if reference.len() != n
        || reference_upper.len() != n
        || continuation.len() != n
        || adverse_law.len() != n
    {
        return Opt::None;
    }
    let mut scaled_law = Vec::new();
    let mut tangent_constant = Q::zero();
    let mut w = 0usize;
    while w < n {
        let positive_reference = match &reference[w] {
            Q::Of {
                sign: Sign::Pos,
                size,
            } => size,
            Q::Zero
            | Q::Of {
                sign: Sign::Neg, ..
            } => return Opt::None,
        };
        scaled_law.push(adverse_law[w].over(Sign::Pos, positive_reference));
        let correction = base[w]
            .sub(&reference[w])
            .over(Sign::Pos, positive_reference);
        let value = reference_upper[w].add(&correction).add(&continuation[w]);
        tangent_constant = tangent_constant.add(&adverse_law[w].mul(&value));
        w += 1;
    }
    Opt::Some {
        value: (scaled_law, tangent_constant),
    }
}

pub(crate) fn negate_vector(values: &[Q]) -> Vec<Q> {
    let mut out = Vec::new();
    let mut j = 0usize;
    while j < values.len() {
        out.push(values[j].neg());
        j += 1;
    }
    out
}

pub fn check_growth(
    problem: &GrowthProblem,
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
    match check_lp_primal(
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
    match check_lp_dual(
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
