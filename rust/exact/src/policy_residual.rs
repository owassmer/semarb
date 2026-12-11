//! Whole-region Bellman residual enclosures on the original source coordinates.
//!
//! The source operator constructs cash, next-state, time, potential and moment expressions.
//! A residual retains those shared coordinates. Regions are proof domains, not replacement
//! successor states; an unbounded enclosure asks the certificate search for a stronger proof.

use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::logarithm::log_interval;
use crate::num::Q;
use crate::opt::Opt;
use crate::policy_interval::{
    expression_interval, interval_add, interval_mul, interval_singleton, ScalarInterval,
};

#[derive(Clone, PartialEq, Eq)]
pub struct LogTerm {
    pub coefficient: Q,
    pub argument: ScalarExpr<usize>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct PolicyResidual {
    pub scalar: ScalarExpr<usize>,
    pub logarithms: Vec<LogTerm>,
}

pub fn log_expression_interval(
    argument: &ScalarExpr<usize>,
    bounds: &[Opt<ScalarInterval>],
    log_terms: u64,
) -> Opt<ScalarInterval> {
    let argument_interval = match expression_interval(argument, bounds) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    if !argument_interval.lower.is_positive() {
        return Opt::None;
    }
    let lower = match log_interval(&argument_interval.lower, log_terms) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let upper = match log_interval(&argument_interval.upper, log_terms) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    Opt::Some {
        value: ScalarInterval {
            lower: lower.lower,
            upper: upper.upper,
        },
    }
}

pub fn earlier_argument(logarithms: &[LogTerm], index: usize) -> bool {
    let mut earlier = 0;
    while earlier < index {
        if logarithms[earlier].argument == logarithms[index].argument {
            return true;
        }
        earlier += 1;
    }
    false
}

pub fn argument_coefficient(logarithms: &[LogTerm], index: usize) -> Q {
    let mut coefficient = Q::zero();
    let mut term = 0;
    while term < logarithms.len() {
        let contribution = matching_coefficient(&logarithms[term], &logarithms[index].argument);
        coefficient = coefficient.add(&contribution);
        term += 1;
    }
    coefficient
}

pub fn matching_coefficient(term: &LogTerm, argument: &ScalarExpr<usize>) -> Q {
    if term.argument == *argument {
        term.coefficient.clone()
    } else {
        Q::zero()
    }
}

/// Equal arguments share one coefficient before any enclosure is computed. In particular,
/// canceled terms neither lose their cancellation nor introduce a spurious positivity test.
pub fn residual_interval(
    residual: &PolicyResidual,
    bounds: &[Opt<ScalarInterval>],
    log_terms: u64,
) -> Opt<ScalarInterval> {
    let mut enclosure = match expression_interval(&residual.scalar, bounds) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut index = 0;
    while index < residual.logarithms.len() {
        if !earlier_argument(&residual.logarithms, index) {
            let coefficient = argument_coefficient(&residual.logarithms, index);
            if !coefficient.is_zero() {
                let logarithm = match log_expression_interval(
                    &residual.logarithms[index].argument,
                    bounds,
                    log_terms,
                ) {
                    Opt::None => return Opt::None,
                    Opt::Some { value } => value,
                };
                let weighted = interval_mul(&interval_singleton(&coefficient), &logarithm);
                enclosure = interval_add(&enclosure, &weighted);
            }
        }
        index += 1;
    }
    Opt::Some { value: enclosure }
}
