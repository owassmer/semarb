//! Source-supported Bellman inequalities on the complete original joint domain.
//!
//! Nonnegative support multipliers affect only the scalar part. Every original logarithm
//! remains in the residual; proof covers retain the whole parent domain.

use crate::certificate::{RejectReason, Verdict};
use crate::num::Q;
use crate::opt::Opt;
use crate::policy_interval::ScalarInterval;
use crate::policy_invariant::{
    check_implication, coordinate_bound, implication_residual, intersect_bounds, split_bounds,
    ImplicationProof, StateConstraint,
};
use crate::policy_residual::{residual_interval, PolicyResidual};
use crate::policy_state::state_form;

/// Subtract source/invariant support duals from the original scalar, preserving all logs.
pub fn residual_implication(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    multipliers: &[Q],
) -> Opt<PolicyResidual> {
    let form = state_form(state, &target.scalar);
    match implication_residual(state, &form, premises, multipliers) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: PolicyResidual {
                scalar: value,
                logarithms: target.logarithms.clone(),
            },
        },
    }
}

/// Establish the full residual on every original valuation satisfying its source premises.
/// Derived bounds are proved under the unchanged parent before a child may use them.
pub fn check_residual_implication(
    state: &[usize],
    target: &PolicyResidual,
    premises: &[StateConstraint],
    bounds: &[Opt<ScalarInterval>],
    proof: &ImplicationProof,
    log_terms: u64,
) -> Verdict<()> {
    match proof {
        ImplicationProof::Region { multipliers } => {
            let residual = match residual_implication(state, target, premises, multipliers) {
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::DimensionMismatch,
                    };
                }
                Opt::Some { value } => value,
            };
            match residual_interval(&residual, bounds, log_terms) {
                Opt::Some { value } => {
                    if value.lower.is_negative() {
                        Verdict::Rejected {
                            reason: RejectReason::LowerBoundMismatch,
                        }
                    } else {
                        Verdict::Established { checked: () }
                    }
                }
                Opt::None => Verdict::Rejected {
                    reason: RejectReason::LowerBoundMismatch,
                },
            }
        }
        ImplicationProof::Split {
            coordinate,
            at,
            lower,
            upper,
        } => {
            let lower_bounds = match split_bounds(bounds, *coordinate, at, true) {
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
                Opt::Some { value } => value,
            };
            let upper_bounds = match split_bounds(bounds, *coordinate, at, false) {
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
                Opt::Some { value } => value,
            };
            match check_residual_implication(
                state,
                target,
                premises,
                &lower_bounds,
                lower,
                log_terms,
            ) {
                Verdict::Established { checked: () } => {}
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
                Verdict::Rejected { reason } => return Verdict::Rejected { reason },
            }
            check_residual_implication(state, target, premises, &upper_bounds, upper, log_terms)
        }
        ImplicationProof::Bounds {
            coordinate,
            interval,
            lower,
            upper,
            child,
        } => {
            let lower_target =
                match coordinate_bound(bounds.len(), state, *coordinate, &interval.lower, true) {
                    Opt::None => {
                        return Verdict::Rejected {
                            reason: RejectReason::InvalidBasis,
                        };
                    }
                    Opt::Some { value } => value,
                };
            let upper_target =
                match coordinate_bound(bounds.len(), state, *coordinate, &interval.upper, false) {
                    Opt::None => {
                        return Verdict::Rejected {
                            reason: RejectReason::InvalidBasis,
                        };
                    }
                    Opt::Some { value } => value,
                };
            match check_implication(state, &lower_target, premises, bounds, lower) {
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
            match check_implication(state, &upper_target, premises, bounds, upper) {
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
            let child_bounds = match intersect_bounds(bounds, *coordinate, interval) {
                Opt::None => {
                    return Verdict::Rejected {
                        reason: RejectReason::InvalidBasis,
                    };
                }
                Opt::Some { value } => value,
            };
            check_residual_implication(state, target, premises, &child_bounds, child, log_terms)
        }
        // Conditional logarithm substitution requires its own residual equivalence proof.
        // Scalar support certificates already use the complete condition checker above.
        ImplicationProof::Condition { .. } => Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        },
    }
}
