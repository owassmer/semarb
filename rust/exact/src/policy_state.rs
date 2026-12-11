//! Preserve state-linear terms when composing source expressions.
//!
//! This is an identity on the complete scalar expression, not a relaxation. Only sums,
//! negation and multiplication by an explicit rational constant enter the coefficient
//! vector. Products with a world coordinate, branches and rounding retain their full AST.

use crate::amount::ScalarExpr;
use crate::num::Q;
use crate::policy_invariant::StateConstraint;
use crate::policy_operator::{add_expression, constant_expression};
use alloc::vec::Vec;

fn opaque_form(state: &[usize], expression: &ScalarExpr<usize>) -> StateConstraint {
    let mut coefficients = Vec::new();
    let mut i = 0;
    while i < state.len() {
        coefficients.push(Q::zero());
        i += 1;
    }
    StateConstraint {
        coefficients,
        remainder: expression.clone(),
    }
}

fn input_form(state: &[usize], coordinate: usize) -> StateConstraint {
    let mut coefficients = Vec::new();
    let mut found = false;
    let mut i = 0;
    while i < state.len() {
        if !found && state[i] == coordinate {
            coefficients.push(Q::one());
            found = true;
        } else {
            coefficients.push(Q::zero());
        }
        i += 1;
    }
    StateConstraint {
        coefficients,
        remainder: if found {
            constant_expression(&Q::zero())
        } else {
            ScalarExpr::Input { name: coordinate }
        },
    }
}

fn scale_form(coefficient: &Q, form: StateConstraint) -> StateConstraint {
    let mut coefficients = Vec::new();
    let mut i = 0;
    while i < form.coefficients.len() {
        coefficients.push(coefficient.mul(&form.coefficients[i]));
        i += 1;
    }
    StateConstraint {
        coefficients,
        remainder: ScalarExpr::Mul {
            a: alloc::boxed::Box::new(constant_expression(coefficient)),
            b: alloc::boxed::Box::new(form.remainder),
        },
    }
}

fn add_forms(left: StateConstraint, right: StateConstraint) -> StateConstraint {
    let mut coefficients = Vec::new();
    let mut i = 0;
    while i < left.coefficients.len() {
        coefficients.push(left.coefficients[i].add(&right.coefficients[i]));
        i += 1;
    }
    StateConstraint {
        coefficients,
        remainder: add_expression(&left.remainder, &right.remainder),
    }
}

pub fn state_form(state: &[usize], expression: &ScalarExpr<usize>) -> StateConstraint {
    match expression {
        ScalarExpr::Input { name } => input_form(state, *name),
        ScalarExpr::Add { a, b } => add_forms(state_form(state, a), state_form(state, b)),
        ScalarExpr::Neg { a } => scale_form(&Q::one().neg(), state_form(state, a)),
        ScalarExpr::Mul { a, b } => match &**a {
            ScalarExpr::Const { value } => scale_form(value, state_form(state, b)),
            ScalarExpr::Input { .. }
            | ScalarExpr::Add { .. }
            | ScalarExpr::Mul { .. }
            | ScalarExpr::Neg { .. }
            | ScalarExpr::DivOr { .. }
            | ScalarExpr::Least { .. }
            | ScalarExpr::Greatest { .. }
            | ScalarExpr::IfLe { .. }
            | ScalarExpr::Round { .. } => match &**b {
                ScalarExpr::Const { value } => scale_form(value, state_form(state, a)),
                ScalarExpr::Input { .. }
                | ScalarExpr::Add { .. }
                | ScalarExpr::Mul { .. }
                | ScalarExpr::Neg { .. }
                | ScalarExpr::DivOr { .. }
                | ScalarExpr::Least { .. }
                | ScalarExpr::Greatest { .. }
                | ScalarExpr::IfLe { .. }
                | ScalarExpr::Round { .. } => opaque_form(state, expression),
            },
        },
        ScalarExpr::Const { .. }
        | ScalarExpr::DivOr { .. }
        | ScalarExpr::Least { .. }
        | ScalarExpr::Greatest { .. }
        | ScalarExpr::IfLe { .. }
        | ScalarExpr::Round { .. } => opaque_form(state, expression),
    }
}
