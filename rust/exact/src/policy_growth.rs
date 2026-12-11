//! Continuing feedback growth certificates on the original joint source program.
//!
//! Source conditional moments are separate from proof witnesses. The checker constructs
//! every Bellman residual itself, proves elapsed time nonnegative, and bounds the same
//! observable bias above on the invariant state and below only at the original initial
//! relation. A full-policy result is a lower certificate;
//! an upper comparison additionally needs a source-compatible common law covering every
//! competing admissible control, supplied by the source realization layer.

use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::certificate::{RejectReason, Verdict};
use crate::num::{Cmp, Q};
use crate::opt::Opt;
use crate::policy_bellman::{build_bellman_residual, observable_bias, BellmanDirection};
use crate::policy_invariant::{
    append_constraints, check_implication, check_invariant_program, event_claims, initial_claims,
    invariant_constraints, ImplicationProof, InvariantClaimGroup, InvariantProgram,
    InvariantWitness, StateConstraint,
};
use crate::policy_log_bound::{check_residual_certificate, ResidualCertificate};
use crate::policy_operator::{constant_expression, subtract_expression};
use crate::policy_residual::{LogTerm, PolicyResidual};
use crate::policy_state::state_form;

/// Each feature has conditional expectation >= 0 under the source's original event
/// conditioning statement. The native source owner binds that statement and its evidence.
/// An unconditional feature is not interchangeable with an event-conditional restriction.
#[derive(Clone)]
pub struct ConditionalMoments {
    pub features: Vec<ScalarExpr<usize>>,
}

#[derive(Clone)]
pub struct BellmanParameters {
    pub rate: Q,
    pub bias: PolicyResidual,
    pub log_terms: u64,
}

#[derive(Clone)]
pub struct BiasBoundsWitness {
    pub initial_lower: Q,
    pub continuing_upper: Q,
    pub initial_lower_proof: ResidualCertificate,
    pub continuing_upper_proof: ResidualCertificate,
}

#[derive(Clone)]
pub struct EventBellmanWitness {
    /// Fixed for the complete original conditional statement, not changed by proof region.
    pub moment_multipliers: Vec<Q>,
    pub residual: ResidualCertificate,
    pub elapsed_nonnegative: ImplicationProof,
}

#[derive(Clone)]
pub struct PolicyGrowthWitness {
    pub parameters: BellmanParameters,
    pub bias_bounds: BiasBoundsWitness,
    pub events: Vec<EventBellmanWitness>,
}

pub fn bias_bound_residual(bias: &PolicyResidual, bound: &Q, lower: bool) -> PolicyResidual {
    if lower {
        PolicyResidual {
            scalar: subtract_expression(&bias.scalar, &constant_expression(bound)),
            logarithms: bias.logarithms.clone(),
        }
    } else {
        let mut logarithms = Vec::new();
        let mut index = 0;
        while index < bias.logarithms.len() {
            logarithms.push(LogTerm {
                coefficient: bias.logarithms[index].coefficient.neg(),
                argument: bias.logarithms[index].argument.clone(),
            });
            index += 1;
        }
        PolicyResidual {
            scalar: subtract_expression(&constant_expression(bound), &bias.scalar),
            logarithms,
        }
    }
}

pub fn state_premises(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
) -> Opt<Vec<StateConstraint>> {
    let invariants = match invariant_constraints(program, invariant) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut premises = program.premises.clone();
    append_constraints(&mut premises, &invariants);
    Opt::Some { value: premises }
}

/// The continuing upper bound and original initial lower bound retain the finite-horizon
/// bias correction. No lower bound is imposed on the future bias: h=-log(W) remains valid
/// when a proved positive wealth floor exists and wealth has no upper limit.
pub fn check_bias_bounds(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    parameters: &BellmanParameters,
    witness: &BiasBoundsWitness,
) -> Verdict<()> {
    let observable = observable_bias(&parameters.bias, &program.state);
    let reversed = matches!(
        witness.initial_lower.compare(&witness.continuing_upper),
        Cmp::Greater
    );
    if !observable | reversed {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let premises = match state_premises(program, invariant) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            };
        }
        Opt::Some { value } => value,
    };
    let initial = match initial_claims(program, invariant) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            };
        }
        Opt::Some { value } => value,
    };
    let lower = bias_bound_residual(&parameters.bias, &witness.initial_lower, true);
    match check_residual_certificate(
        &program.state,
        &lower,
        &initial.premises,
        &initial.bounds,
        &witness.initial_lower_proof,
        parameters.log_terms,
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
    let upper = bias_bound_residual(&parameters.bias, &witness.continuing_upper, false);
    check_residual_certificate(
        &program.state,
        &upper,
        &premises,
        &program.bounds,
        &witness.continuing_upper_proof,
        parameters.log_terms,
    )
}

/// Establish one original event's directional Bellman inequality and nonnegative elapsed
/// time. This local result alone proves neither source-law attainability nor global
/// competing-control coverage. Those are separate obligations of an upper comparison.
pub fn check_bellman_event(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    index: usize,
    direction: BellmanDirection,
    moments: &ConditionalMoments,
    parameters: &BellmanParameters,
    witness: &EventBellmanWitness,
) -> Verdict<()> {
    let claims = match event_claims(program, invariant, index) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            };
        }
        Opt::Some { value } => value,
    };
    check_bellman_claim_group(
        program, index, direction, moments, parameters, witness, &claims,
    )
}

/// Verify the original event residual under its kernel-built support group. This local
/// function grants no authority to a supplied premise list: a global or joint-map entry
/// constructs the group itself and establishes its invariant before composing the result.
pub fn check_bellman_claim_group(
    program: &InvariantProgram,
    index: usize,
    direction: BellmanDirection,
    moments: &ConditionalMoments,
    parameters: &BellmanParameters,
    witness: &EventBellmanWitness,
    claims: &InvariantClaimGroup,
) -> Verdict<()> {
    let residual = match build_bellman_residual(
        program,
        index,
        &parameters.bias,
        &parameters.rate,
        direction,
        &moments.features,
        &witness.moment_multipliers,
    ) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            };
        }
        Opt::Some { value } => value,
    };
    let elapsed = state_form(&program.state, &program.events[index].transition.elapsed);
    match check_implication(
        &program.state,
        &elapsed,
        &claims.premises,
        &claims.bounds,
        &witness.elapsed_nonnegative,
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
    check_residual_certificate(
        &program.state,
        &residual,
        &claims.premises,
        &claims.bounds,
        &witness.residual,
        parameters.log_terms,
    )
}

/// Verify the feedback policy's hard support invariant and its lower Bellman certificate
/// over every original event. No finite horizon, wealth cap, independent marginal law,
/// upper-law realization or occupation-time moment is inferred by this function.
pub fn check_policy_growth(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    source_moments: &[ConditionalMoments],
    witness: &PolicyGrowthWitness,
) -> Verdict<()> {
    if program.events.is_empty()
        || source_moments.len() != program.events.len()
        || witness.events.len() != program.events.len()
    {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match check_invariant_program(program, invariant) {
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
    match check_bias_bounds(
        program,
        invariant,
        &witness.parameters,
        &witness.bias_bounds,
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
    let mut index = 0;
    let mut status = Verdict::Established { checked: () };
    let mut valid = true;
    while index < program.events.len() && valid {
        match check_bellman_event(
            program,
            invariant,
            index,
            BellmanDirection::Lower,
            &source_moments[index],
            &witness.parameters,
            &witness.events[index],
        ) {
            Verdict::Established { checked: () } => {}
            Verdict::Rejected { reason } => {
                valid = false;
                status = Verdict::Rejected { reason };
            }
            Verdict::Refuted {
                kind,
                loc,
                violation,
            } => {
                valid = false;
                status = Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                };
            }
        }
        index += 1;
    }
    status
}
