//! Logarithmic support bounds on the original, possibly unbounded, source state.
//!
//! A positive weighted logarithm admits its source-proved monotone floor. A negative
//! weighted logarithm admits the concavity tangent at a positive exact anchor. A positive
//! logarithm on a source-proved finite interval also admits the concavity secant. The kernel
//! constructs these bounds from the original shared argument and verifies every argument
//! bound under unchanged source premises. Identical arguments are combined before bounding.

use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::certificate::{RejectReason, Verdict};
use crate::logarithm::log_interval;
use crate::num::{PosQ, Sign, Q};
use crate::opt::Opt;
use crate::policy_interval::ScalarInterval;
use crate::policy_invariant::{check_implication, ImplicationProof, StateConstraint};
use crate::policy_operator::{add_expression, constant_expression, subtract_expression};
use crate::policy_residual::{argument_coefficient, earlier_argument, PolicyResidual};
use crate::policy_residual_implication::check_residual_implication;
use crate::policy_state::state_form;

#[derive(Clone)]
pub enum LogBoundWitness {
    /// Positive coefficient: log(argument) >= log(floor).
    Monotone { floor: Q, proof: ImplicationProof },
    /// Negative coefficient: log(argument) <= log(anchor)+(argument-anchor)/anchor.
    Tangent {
        floor: Q,
        proof: ImplicationProof,
        anchor: PosQ,
    },
    /// Positive coefficient: the chord between certified lower log endpoints bounds the
    /// original argument on a source-proved interval. A witness cannot create a wealth cap.
    Secant {
        floor: Q,
        proof: ImplicationProof,
        ceiling: Q,
        ceiling_proof: ImplicationProof,
    },
}

/// A comparison of two ORIGINAL grouped logarithm arguments under the unchanged source
/// support. A positive part of each coefficient is consumed; every remainder stays in the
/// residual. The indices must name first representatives, never invented argument copies.
#[derive(Clone)]
pub struct LogComparisonWitness {
    pub numerator: usize,
    pub denominator: usize,
    pub coefficient: PosQ,
    pub ratio: PosQ,
    pub denominator_floor: Q,
    pub floor_proof: ImplicationProof,
    pub comparison_proof: ImplicationProof,
}

/// A source-supported identity u = v*r between ORIGINAL grouped logarithm arguments.
/// The ratio is an ordinary source expression, not an independently sampled copy. Both
/// directions of the identity and positivity are checked before any coefficient is moved.
#[derive(Clone)]
pub struct LogRatioWitness {
    pub numerator: usize,
    pub denominator: usize,
    pub coefficient: PosQ,
    pub ratio: ScalarExpr<usize>,
    pub denominator_floor: Q,
    pub floor_proof: ImplicationProof,
    pub ratio_floor: Q,
    pub ratio_floor_proof: ImplicationProof,
    pub product_lower_proof: ImplicationProof,
    pub product_upper_proof: ImplicationProof,
}

#[derive(Clone)]
pub enum ResidualCertificate {
    /// Direct full-residual enclosure, including exact cancellation and source proof covers.
    Implication { proof: ImplicationProof },
    /// One bound for each original distinct argument with nonzero combined coefficient,
    /// followed by the ordinary exact support implication for the constructed scalar.
    LogBounds {
        logarithms: Vec<LogBoundWitness>,
        scalar: ImplicationProof,
    },
    /// Joint source comparisons consume exact coefficient mass before the same ordinary
    /// bounds account for every remaining nonzero grouped logarithm.
    LogComparisons {
        comparisons: Vec<LogComparisonWitness>,
        logarithms: Vec<LogBoundWitness>,
        scalar: ImplicationProof,
    },
    /// Normalize source-proved multiplicative ratios without imposing a wealth ceiling.
    /// Ratio terms precede unconsumed original groups; comparison indices name that list.
    LogRatios {
        ratios: Vec<LogRatioWitness>,
        comparisons: Vec<LogComparisonWitness>,
        logarithms: Vec<LogBoundWitness>,
        scalar: ImplicationProof,
    },
}

/// A scalar lower bound for the ORIGINAL weighted logarithm. A witness with the wrong
/// directional form is rejected, and the caller separately establishes argument positivity.
pub fn log_bound_expression(
    coefficient: &Q,
    argument: &ScalarExpr<usize>,
    witness: &LogBoundWitness,
    log_terms: u64,
) -> Opt<ScalarExpr<usize>> {
    match witness {
        LogBoundWitness::Monotone { floor, proof: _ } => {
            if !coefficient.is_positive() {
                return Opt::None;
            }
            match log_interval(floor, log_terms) {
                Opt::None => Opt::None,
                Opt::Some { value } => Opt::Some {
                    value: constant_expression(&coefficient.mul(&value.lower)),
                },
            }
        }
        LogBoundWitness::Tangent {
            floor: _,
            proof: _,
            anchor,
        } => {
            if !coefficient.is_negative() {
                return Opt::None;
            }
            let anchor_q = anchor.to_q();
            let logarithm = match log_interval(&anchor_q, log_terms) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value,
            };
            let constant = constant_expression(&coefficient.mul(&logarithm.upper));
            let slope = coefficient.over(Sign::Pos, anchor);
            let difference = subtract_expression(argument, &constant_expression(&anchor_q));
            let tangent = crate::fee_expression::multiply_expression(
                &constant_expression(&slope),
                &difference,
            );
            Opt::Some {
                value: add_expression(&constant, &tangent),
            }
        }
        LogBoundWitness::Secant {
            floor,
            proof: _,
            ceiling,
            ceiling_proof: _,
        } => secant_bound_expression(coefficient, argument, floor, ceiling, log_terms),
    }
}

/// The exact secant uses lower enclosures at BOTH endpoints. Its barycentric weights are
/// nonnegative only on the interval proved separately from the original source support.
pub fn secant_bound_expression(
    coefficient: &Q,
    argument: &ScalarExpr<usize>,
    floor: &Q,
    ceiling: &Q,
    log_terms: u64,
) -> Opt<ScalarExpr<usize>> {
    if !coefficient.is_positive() {
        return Opt::None;
    }
    let width = match ceiling.sub(floor) {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => size,
        Q::Zero
        | Q::Of {
            sign: Sign::Neg,
            size: _,
        } => return Opt::None,
    };
    let lower_log = match log_interval(floor, log_terms) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value.lower,
    };
    let upper_log = match log_interval(ceiling, log_terms) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value.lower,
    };
    let constant = constant_expression(&coefficient.mul(&lower_log));
    let difference = upper_log.sub(&lower_log);
    let slope = coefficient.mul(&difference.over(Sign::Pos, &width));
    let offset = subtract_expression(argument, &constant_expression(floor));
    let linear = crate::fee_expression::multiply_expression(&constant_expression(&slope), &offset);
    Opt::Some {
        value: add_expression(&constant, &linear),
    }
}

fn check_argument_floor(
    state: &[usize],
    argument: &ScalarExpr<usize>,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    floor: &Q,
    proof: &ImplicationProof,
) -> Verdict<()> {
    if !floor.is_positive() {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let expression = subtract_expression(argument, &constant_expression(floor));
    let claim = state_form(state, &expression);
    check_implication(state, &claim, premises, bounds, proof)
}

pub fn check_log_floor(
    state: &[usize],
    argument: &ScalarExpr<usize>,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    witness: &LogBoundWitness,
) -> Verdict<()> {
    match witness {
        LogBoundWitness::Monotone { floor, proof }
        | LogBoundWitness::Tangent {
            floor,
            proof,
            anchor: _,
        } => check_argument_floor(state, argument, premises, bounds, floor, proof),
        LogBoundWitness::Secant {
            floor,
            proof,
            ceiling,
            ceiling_proof,
        } => {
            match check_argument_floor(state, argument, premises, bounds, floor, proof) {
                Verdict::Established { checked: () } => {}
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
            let expression = subtract_expression(&constant_expression(ceiling), argument);
            check_implication(
                state,
                &state_form(state, &expression),
                premises,
                bounds,
                ceiling_proof,
            )
        }
    }
}

/// Construct one complete scalar lower bound, using exactly the original nonzero grouped
/// logarithms and consuming exactly their witnesses. No independent argument copy is made.
pub fn log_lower_residual(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    witnesses: &[LogBoundWitness],
    log_terms: u64,
) -> Verdict<ScalarExpr<usize>> {
    let mut scalar = target.scalar.clone();
    let mut index = 0;
    let mut next = 0;
    while index < target.logarithms.len() {
        if !earlier_argument(&target.logarithms, index) {
            let coefficient = argument_coefficient(&target.logarithms, index);
            if !coefficient.is_zero() {
                if next >= witnesses.len() {
                    return Verdict::Rejected {
                        reason: RejectReason::DimensionMismatch,
                    };
                }
                let term = &target.logarithms[index];
                match check_log_floor(state, &term.argument, premises, bounds, &witnesses[next]) {
                    Verdict::Established { checked: () } => {}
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
                let contribution = match log_bound_expression(
                    &coefficient,
                    &term.argument,
                    &witnesses[next],
                    log_terms,
                ) {
                    Opt::None => {
                        return Verdict::Rejected {
                            reason: RejectReason::InvalidBasis,
                        };
                    }
                    Opt::Some { value } => value,
                };
                scalar = add_expression(&scalar, &contribution);
                next += 1;
            }
        }
        index += 1;
    }
    if next != witnesses.len() {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    Verdict::Established { checked: scalar }
}

/// The complete coefficient of every original first argument; repeated argument slots
/// carry zero. This is the same grouping used by the existing logarithm bound evaluator.
fn grouped_coefficients(target: &PolicyResidual) -> Vec<Q> {
    let mut coefficients = Vec::new();
    let mut index = 0;
    while index < target.logarithms.len() {
        let coefficient = if earlier_argument(&target.logarithms, index) {
            Q::zero()
        } else {
            argument_coefficient(&target.logarithms, index)
        };
        coefficients.push(coefficient);
        index += 1;
    }
    coefficients
}

/// The original pointwise comparison u - ratio*v >= 0. Both expressions retain their
/// original coordinate references, including their shared cash/position/release variables.
pub fn log_comparison_expression(
    numerator: &ScalarExpr<usize>,
    denominator: &ScalarExpr<usize>,
    ratio: &PosQ,
) -> ScalarExpr<usize> {
    let scaled = crate::fee_expression::multiply_expression(
        &constant_expression(&ratio.to_q()),
        denominator,
    );
    subtract_expression(numerator, &scaled)
}

fn comparison_indices_valid(target: &PolicyResidual, witness: &LogComparisonWitness) -> bool {
    if witness.numerator >= target.logarithms.len()
        || witness.denominator >= target.logarithms.len()
        || witness.numerator == witness.denominator
    {
        return false;
    }
    !earlier_argument(&target.logarithms, witness.numerator)
        && !earlier_argument(&target.logarithms, witness.denominator)
}

/// The exact coefficient remainder after one positive comparison. Oversubscribing either
/// original group is refused, including a second claim on an already exhausted group.
fn comparison_remainders(numerator: &Q, denominator: &Q, coefficient: &PosQ) -> Opt<(Q, Q)> {
    if !numerator.is_positive() || !denominator.is_negative() {
        return Opt::None;
    }
    let amount = coefficient.to_q();
    let numerator_left = numerator.sub(&amount);
    let denominator_left = denominator.add(&amount);
    if numerator_left.is_negative() || denominator_left.is_positive() {
        Opt::None
    } else {
        Opt::Some {
            value: (numerator_left, denominator_left),
        }
    }
}

pub fn check_log_comparison_support(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    witness: &LogComparisonWitness,
) -> Verdict<()> {
    if !comparison_indices_valid(target, witness) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let denominator = &target.logarithms[witness.denominator].argument;
    match check_argument_floor(
        state,
        denominator,
        premises,
        bounds,
        &witness.denominator_floor,
        &witness.floor_proof,
    ) {
        Verdict::Established { checked: () } => {}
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
    let comparison = log_comparison_expression(
        &target.logarithms[witness.numerator].argument,
        denominator,
        &witness.ratio,
    );
    check_implication(
        state,
        &state_form(state, &comparison),
        premises,
        bounds,
        &witness.comparison_proof,
    )
}

/// c*(log u-log v) >= c*log(ratio), with c positive. Source positivity and comparison
/// are checked separately against the original arguments before this bound is consumed.
pub fn log_comparison_constant(witness: &LogComparisonWitness, log_terms: u64) -> Opt<Q> {
    match log_interval(&witness.ratio.to_q(), log_terms) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: witness.coefficient.to_q().mul(&value.lower),
        },
    }
}

struct LogReduction {
    scalar: ScalarExpr<usize>,
    coefficients: Vec<Q>,
}

fn apply_log_comparison(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    witness: &LogComparisonWitness,
    log_terms: u64,
    mut reduction: LogReduction,
) -> Verdict<LogReduction> {
    if reduction.coefficients.len() != target.logarithms.len()
        || !comparison_indices_valid(target, witness)
    {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let (numerator_left, denominator_left) = match comparison_remainders(
        &reduction.coefficients[witness.numerator],
        &reduction.coefficients[witness.denominator],
        &witness.coefficient,
    ) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            };
        }
        Opt::Some { value } => value,
    };
    match check_log_comparison_support(state, target, premises, bounds, witness) {
        Verdict::Established { checked: () } => {}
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
    let contribution = match log_comparison_constant(witness, log_terms) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            };
        }
        Opt::Some { value } => value,
    };
    reduction.scalar = add_expression(&reduction.scalar, &constant_expression(&contribution));
    reduction.coefficients[witness.numerator] = numerator_left;
    reduction.coefficients[witness.denominator] = denominator_left;
    Verdict::Established { checked: reduction }
}

fn remaining_logarithms(
    target: &PolicyResidual,
    coefficients: &[Q],
) -> Opt<Vec<crate::policy_residual::LogTerm>> {
    if coefficients.len() != target.logarithms.len() {
        return Opt::None;
    }
    let mut logarithms = Vec::new();
    let mut index = 0;
    while index < target.logarithms.len() {
        if !coefficients[index].is_zero() {
            logarithms.push(crate::policy_residual::LogTerm {
                coefficient: coefficients[index].clone(),
                argument: target.logarithms[index].argument.clone(),
            });
        }
        index += 1;
    }
    Opt::Some { value: logarithms }
}

fn ratio_indices_valid(target: &PolicyResidual, witness: &LogRatioWitness) -> bool {
    if witness.numerator >= target.logarithms.len()
        || witness.denominator >= target.logarithms.len()
        || witness.numerator == witness.denominator
    {
        return false;
    }
    !earlier_argument(&target.logarithms, witness.numerator)
        && !earlier_argument(&target.logarithms, witness.denominator)
}

/// u-v*r with the same expression order as the native multiplicative transition v*r.
pub fn log_ratio_relation(
    numerator: &ScalarExpr<usize>,
    denominator: &ScalarExpr<usize>,
    ratio: &ScalarExpr<usize>,
) -> ScalarExpr<usize> {
    let product = crate::fee_expression::multiply_expression(denominator, ratio);
    if *numerator == product {
        constant_expression(&Q::zero())
    } else {
        subtract_expression(numerator, &product)
    }
}

pub fn check_log_ratio_support(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    witness: &LogRatioWitness,
) -> Verdict<()> {
    if !ratio_indices_valid(target, witness) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let numerator = &target.logarithms[witness.numerator].argument;
    let denominator = &target.logarithms[witness.denominator].argument;
    match check_argument_floor(
        state,
        denominator,
        premises,
        bounds,
        &witness.denominator_floor,
        &witness.floor_proof,
    ) {
        Verdict::Established { checked: () } => {}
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
    match check_argument_floor(
        state,
        &witness.ratio,
        premises,
        bounds,
        &witness.ratio_floor,
        &witness.ratio_floor_proof,
    ) {
        Verdict::Established { checked: () } => {}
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
    let relation = log_ratio_relation(numerator, denominator, &witness.ratio);
    match check_implication(
        state,
        &state_form(state, &relation),
        premises,
        bounds,
        &witness.product_lower_proof,
    ) {
        Verdict::Established { checked: () } => {}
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
    let reverse = subtract_expression(&constant_expression(&Q::zero()), &relation);
    check_implication(
        state,
        &state_form(state, &reverse),
        premises,
        bounds,
        &witness.product_upper_proof,
    )
}

struct RatioReduction {
    coefficients: Vec<Q>,
    logarithms: Vec<crate::policy_residual::LogTerm>,
}

fn apply_log_ratio(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    witness: &LogRatioWitness,
    mut reduction: RatioReduction,
) -> Verdict<RatioReduction> {
    if reduction.coefficients.len() != target.logarithms.len()
        || !ratio_indices_valid(target, witness)
    {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let (numerator_left, denominator_left) = match comparison_remainders(
        &reduction.coefficients[witness.numerator],
        &reduction.coefficients[witness.denominator],
        &witness.coefficient,
    ) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            }
        }
        Opt::Some { value } => value,
    };
    match check_log_ratio_support(state, target, premises, bounds, witness) {
        Verdict::Established { checked: () } => {}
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
    reduction.logarithms.push(crate::policy_residual::LogTerm {
        coefficient: witness.coefficient.to_q(),
        argument: witness.ratio.clone(),
    });
    reduction.coefficients[witness.numerator] = numerator_left;
    reduction.coefficients[witness.denominator] = denominator_left;
    Verdict::Established { checked: reduction }
}

fn ratio_remainder(target: &PolicyResidual, reduction: RatioReduction) -> Verdict<PolicyResidual> {
    let remaining = match remaining_logarithms(target, &reduction.coefficients) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            }
        }
        Opt::Some { value } => value,
    };
    let mut logarithms = reduction.logarithms;
    let mut index = 0;
    while index < remaining.len() {
        logarithms.push(remaining[index].clone());
        index += 1;
    }
    Verdict::Established {
        checked: PolicyResidual {
            scalar: target.scalar.clone(),
            logarithms,
        },
    }
}

/// Replace only checked equal log coefficient masses, preserving the full original
/// residual on every source-compatible state and retaining every unconsumed term.
pub fn log_ratio_residual(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    ratios: &[LogRatioWitness],
) -> Verdict<PolicyResidual> {
    let mut reduction = RatioReduction {
        coefficients: grouped_coefficients(target),
        logarithms: Vec::new(),
    };
    let mut index = 0;
    while index < ratios.len() {
        reduction =
            match apply_log_ratio(state, target, premises, bounds, &ratios[index], reduction) {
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
                    };
                }
            };
        index += 1;
    }
    ratio_remainder(target, reduction)
}

/// Reduce only proved comparisons of original grouped arguments. Every unconsumed part
/// remains attached to its original argument and is passed to the existing bound checker.
pub fn log_comparison_residual(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    comparisons: &[LogComparisonWitness],
    log_terms: u64,
) -> Verdict<PolicyResidual> {
    let mut reduction = LogReduction {
        scalar: target.scalar.clone(),
        coefficients: grouped_coefficients(target),
    };
    let mut index = 0;
    while index < comparisons.len() {
        reduction = match apply_log_comparison(
            state,
            target,
            premises,
            bounds,
            &comparisons[index],
            log_terms,
            reduction,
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
                };
            }
        };
        index += 1;
    }
    let logarithms = match remaining_logarithms(target, &reduction.coefficients) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
        Opt::Some { value } => value,
    };
    Verdict::Established {
        checked: PolicyResidual {
            scalar: reduction.scalar,
            logarithms,
        },
    }
}

fn check_log_bound_residual(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    logarithms: &[LogBoundWitness],
    scalar: &ImplicationProof,
    log_terms: u64,
) -> Verdict<()> {
    let lower = match log_lower_residual(state, target, premises, bounds, logarithms, log_terms) {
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
            };
        }
    };
    let claim = state_form(state, &lower);
    check_implication(state, &claim, premises, bounds, scalar)
}

/// All proof forms establish the same full original residual. Log bounds reduce only
/// the proof obligation; they do not replace the financial objective or the source law.
pub fn check_residual_certificate(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    witness: &ResidualCertificate,
    log_terms: u64,
) -> Verdict<()> {
    match witness {
        ResidualCertificate::Implication { proof } => {
            check_residual_implication(state, target, premises, bounds, proof, log_terms)
        }
        ResidualCertificate::LogBounds { logarithms, scalar } => check_log_bound_residual(
            state, target, premises, bounds, logarithms, scalar, log_terms,
        ),
        ResidualCertificate::LogComparisons {
            comparisons,
            logarithms,
            scalar,
        } => {
            let reduced = match log_comparison_residual(
                state,
                target,
                premises,
                bounds,
                comparisons,
                log_terms,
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
                    };
                }
            };
            check_log_bound_residual(
                state, &reduced, premises, bounds, logarithms, scalar, log_terms,
            )
        }
        ResidualCertificate::LogRatios {
            ratios,
            comparisons,
            logarithms,
            scalar,
        } => {
            let normalized = match log_ratio_residual(state, target, premises, bounds, ratios) {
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
                    };
                }
            };
            let reduced = match log_comparison_residual(
                state,
                &normalized,
                premises,
                bounds,
                comparisons,
                log_terms,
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
                    };
                }
            };
            check_log_bound_residual(
                state, &reduced, premises, bounds, logarithms, scalar, log_terms,
            )
        }
    }
}
