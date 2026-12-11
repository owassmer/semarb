//! Source-constructed Bellman residuals for one joint native event.
//!
//! Wealth, its successor and elapsed time come from the original source program. The bias
//! is observable state information; every successor uses the same event substitution. Source
//! moment features have expectation >= 0 and are subtracted with nonnegative multipliers.
//! This constructor establishes the formula, not its sign or wealth positivity. The same
//! source invariant must establish W > 0 and W' > 0 even when the logarithms cancel.

use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::fee_expression::multiply_expression;
use crate::num::Q;
use crate::opt::Opt;
use crate::policy_invariant::{
    event_update, expression_in_dimension, implication_residual, state_expression,
    state_indices_valid, InvariantProgram,
};
use crate::policy_operator::{constant_expression, substitute_expression, subtract_expression};
use crate::policy_residual::{LogTerm, PolicyResidual};

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BellmanDirection {
    Lower,
    Upper,
}

/// A full source-validated joint successor. Untouched state and world coordinates retain
/// their identity; the native postings determine all changed coordinates together.
pub fn event_substitution(
    program: &InvariantProgram,
    event_index: usize,
) -> Opt<Vec<ScalarExpr<usize>>> {
    if event_index >= program.events.len() {
        return Opt::None;
    }
    let event = &program.events[event_index];
    match event_update(program.dimension, &event.updated, &event.transition) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: value.substitution,
        },
    }
}

pub fn observable_bias(bias: &PolicyResidual, state: &[usize]) -> bool {
    let mut valid = state_expression(&bias.scalar, state);
    let mut i = 0;
    while i < bias.logarithms.len() && valid {
        valid = state_expression(&bias.logarithms[i].argument, state);
        i += 1;
    }
    valid
}

fn subtract_moments(
    dimension: usize,
    scalar: ScalarExpr<usize>,
    features: &[ScalarExpr<usize>],
    multipliers: &[Q],
) -> Opt<ScalarExpr<usize>> {
    if features.len() != multipliers.len() {
        return Opt::None;
    }
    let mut out = scalar;
    let mut i = 0;
    let mut valid = true;
    while i < features.len() && valid {
        if multipliers[i].is_negative() || !expression_in_dimension(&features[i], dimension) {
            valid = false;
        } else {
            let term = multiply_expression(&constant_expression(&multipliers[i]), &features[i]);
            out = subtract_expression(&out, &term);
        }
        i += 1;
    }
    if valid {
        Opt::Some { value: out }
    } else {
        Opt::None
    }
}

fn append_logarithm(logarithms: &mut Vec<LogTerm>, coefficient: Q, argument: ScalarExpr<usize>) {
    logarithms.push(LogTerm {
        coefficient,
        argument,
    });
}

fn append_bias_logarithms(
    bias: &PolicyResidual,
    substitution: &[ScalarExpr<usize>],
    mut logarithms: Vec<LogTerm>,
) -> Opt<Vec<LogTerm>> {
    let mut i = 0;
    let mut valid = true;
    while i < bias.logarithms.len() && valid {
        let term = &bias.logarithms[i];
        match substitute_expression(&term.argument, substitution) {
            Opt::None => valid = false,
            Opt::Some { value } => {
                append_logarithm(&mut logarithms, term.coefficient.clone(), value);
                append_logarithm(
                    &mut logarithms,
                    term.coefficient.neg(),
                    term.argument.clone(),
                );
            }
        }
        i += 1;
    }
    if valid {
        Opt::Some { value: logarithms }
    } else {
        Opt::None
    }
}

fn append_wealth_logarithms(
    direction: BellmanDirection,
    wealth: ScalarExpr<usize>,
    successor: ScalarExpr<usize>,
) -> Vec<LogTerm> {
    let coefficient = match direction {
        BellmanDirection::Lower => Q::one(),
        BellmanDirection::Upper => Q::one().neg(),
    };
    let mut logarithms = Vec::new();
    append_logarithm(&mut logarithms, coefficient.clone(), successor);
    append_logarithm(&mut logarithms, coefficient.neg(), wealth);
    logarithms
}

fn directional_scalar(
    direction: BellmanDirection,
    difference: ScalarExpr<usize>,
    time: ScalarExpr<usize>,
) -> ScalarExpr<usize> {
    match direction {
        BellmanDirection::Lower => subtract_expression(&difference, &time),
        BellmanDirection::Upper => crate::policy_operator::add_expression(&difference, &time),
    }
}

/// Lower: log(W') - log(W) - rate*time + h' - h - sum(lambda*feature).
/// Upper: rate*time - (log(W') - log(W)) + h' - h - sum(lambda*feature).
/// Equality moments are represented by both source inequalities; their multipliers therefore
/// need no negative-weight exception. A region certificate may not replace any source term.
pub fn build_bellman_residual(
    program: &InvariantProgram,
    event_index: usize,
    bias: &PolicyResidual,
    rate: &Q,
    direction: BellmanDirection,
    features: &[ScalarExpr<usize>],
    multipliers: &[Q],
) -> Opt<PolicyResidual> {
    if event_index >= program.events.len()
        || !state_indices_valid(program.dimension, &program.state)
        || !state_expression(&program.wealth.remainder, &program.state)
        || !observable_bias(bias, &program.state)
    {
        return Opt::None;
    }
    let event = &program.events[event_index];
    if !expression_in_dimension(&event.transition.elapsed, program.dimension) {
        return Opt::None;
    }
    let substitution = match event_substitution(program, event_index) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let wealth = match implication_residual(&program.state, &program.wealth, &[], &[]) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let next_wealth = match substitute_expression(&wealth, &substitution) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let next_bias = match substitute_expression(&bias.scalar, &substitution) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let time = multiply_expression(&constant_expression(rate), &event.transition.elapsed);
    let difference = subtract_expression(&next_bias, &bias.scalar);
    let scalar = directional_scalar(direction, difference, time);
    let scalar = match subtract_moments(program.dimension, scalar, features, multipliers) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let logarithms = append_wealth_logarithms(direction, wealth, next_wealth);
    match append_bias_logarithms(bias, &substitution, logarithms) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: PolicyResidual {
                scalar,
                logarithms: value,
            },
        },
    }
}
