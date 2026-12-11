//! Exact affine cancellation on the original joint source coordinates.
//!
//! This is proof algebra, not policy state. A future fill or elapsed-time input remains
//! unobservable to the control even when two occurrences cancel in an implication.
//! Only coordinates occurring linearly are collected; nonlinear source syntax is retained.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::num::Q;
use crate::opt::Opt;
use crate::policy_interval::{compare_enclosures, expression_interval, ScalarInterval};
use crate::policy_invariant::implication_residual;
use crate::policy_operator::constant_expression;
use crate::policy_state::state_form;

fn add_coordinate(coordinates: &mut Vec<usize>, coordinate: usize) {
    let mut found = false;
    let mut index = 0;
    while index < coordinates.len() {
        found |= coordinates[index] == coordinate;
        index += 1;
    }
    if !found {
        coordinates.push(coordinate);
    }
}

pub fn collect_coordinates(expression: &ScalarExpr<usize>, coordinates: &mut Vec<usize>) {
    match expression {
        ScalarExpr::Input { name } => add_coordinate(coordinates, *name),
        ScalarExpr::Add { a, b } => {
            collect_coordinates(a, coordinates);
            collect_coordinates(b, coordinates);
        }
        ScalarExpr::Neg { a } => collect_coordinates(a, coordinates),
        ScalarExpr::Mul { a, b } => match &**a {
            ScalarExpr::Const { .. } => collect_coordinates(b, coordinates),
            ScalarExpr::Input { .. }
            | ScalarExpr::Add { .. }
            | ScalarExpr::Mul { .. }
            | ScalarExpr::Neg { .. }
            | ScalarExpr::DivOr { .. }
            | ScalarExpr::Least { .. }
            | ScalarExpr::Greatest { .. }
            | ScalarExpr::IfLe { .. }
            | ScalarExpr::Round { .. } => match &**b {
                ScalarExpr::Const { .. } => collect_coordinates(a, coordinates),
                ScalarExpr::Input { .. }
                | ScalarExpr::Add { .. }
                | ScalarExpr::Mul { .. }
                | ScalarExpr::Neg { .. }
                | ScalarExpr::DivOr { .. }
                | ScalarExpr::Least { .. }
                | ScalarExpr::Greatest { .. }
                | ScalarExpr::IfLe { .. }
                | ScalarExpr::Round { .. } => {}
            },
        },
        ScalarExpr::Const { .. }
        | ScalarExpr::DivOr { .. }
        | ScalarExpr::Least { .. }
        | ScalarExpr::Greatest { .. }
        | ScalarExpr::IfLe { .. }
        | ScalarExpr::Round { .. } => {}
    }
}

/// The returned expression agrees with the source on every joint valuation. The compact
/// coordinate list is only a basis for collecting coefficients, never a domain restriction.
pub fn normalize_expression(expression: &ScalarExpr<usize>) -> ScalarExpr<usize> {
    let mut coordinates = Vec::new();
    collect_coordinates(expression, &mut coordinates);
    let form = state_form(&coordinates, expression);
    match implication_residual(&coordinates, &form, &[], &[]) {
        Opt::Some { value } => value,
        // The source expression remains authoritative if construction cannot establish
        // a well-formed coefficient vector; it is never replaced by zero.
        Opt::None => expression.clone(),
    }
}

/// The exact ring identities remove no source dependence except a factor multiplied by
/// zero, and preserve the other original expression when its factor is one.
pub fn normalize_product(left: &ScalarExpr<usize>, right: &ScalarExpr<usize>) -> ScalarExpr<usize> {
    if let ScalarExpr::Const { value } = left {
        if value.is_zero() {
            return constant_expression(&Q::zero());
        }
        if *value == Q::one() {
            return right.clone();
        }
    }
    if let ScalarExpr::Const { value } = right {
        if value.is_zero() {
            return constant_expression(&Q::zero());
        }
        if *value == Q::one() {
            return left.clone();
        }
    }
    ScalarExpr::Mul {
        a: Box::new(left.clone()),
        b: Box::new(right.clone()),
    }
}

/// Select a branch only when the unchanged source box proves its original comparison.
/// Every unresolved branch and every native nonlinear/rounded expression remains present.
pub fn specialize_expression(
    expression: &ScalarExpr<usize>,
    bounds: &[Opt<ScalarInterval>],
) -> ScalarExpr<usize> {
    match expression {
        ScalarExpr::Const { .. } | ScalarExpr::Input { .. } => expression.clone(),
        ScalarExpr::Add { a, b } => ScalarExpr::Add {
            a: Box::new(specialize_expression(a, bounds)),
            b: Box::new(specialize_expression(b, bounds)),
        },
        ScalarExpr::Mul { a, b } => {
            let left = specialize_expression(a, bounds);
            let right = specialize_expression(b, bounds);
            normalize_product(&left, &right)
        }
        ScalarExpr::Neg { a } => ScalarExpr::Neg {
            a: Box::new(specialize_expression(a, bounds)),
        },
        ScalarExpr::DivOr { a, b, otherwise } => ScalarExpr::DivOr {
            a: Box::new(specialize_expression(a, bounds)),
            b: Box::new(specialize_expression(b, bounds)),
            otherwise: Box::new(specialize_expression(otherwise, bounds)),
        },
        ScalarExpr::Least { a, b } => ScalarExpr::Least {
            a: Box::new(specialize_expression(a, bounds)),
            b: Box::new(specialize_expression(b, bounds)),
        },
        ScalarExpr::Greatest { a, b } => ScalarExpr::Greatest {
            a: Box::new(specialize_expression(a, bounds)),
            b: Box::new(specialize_expression(b, bounds)),
        },
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            let comparison = compare_enclosures(
                &expression_interval(a, bounds),
                &expression_interval(b, bounds),
            );
            match comparison {
                Opt::Some { value: true } => specialize_expression(when_le, bounds),
                Opt::Some { value: false } => specialize_expression(otherwise, bounds),
                Opt::None => ScalarExpr::IfLe {
                    a: Box::new(specialize_expression(a, bounds)),
                    b: Box::new(specialize_expression(b, bounds)),
                    when_le: Box::new(specialize_expression(when_le, bounds)),
                    otherwise: Box::new(specialize_expression(otherwise, bounds)),
                },
            }
        }
        ScalarExpr::Round { mode, quantum, a } => ScalarExpr::Round {
            mode: *mode,
            quantum: quantum.clone(),
            a: Box::new(specialize_expression(a, bounds)),
        },
    }
}

pub fn normalized_interval(
    expression: &ScalarExpr<usize>,
    bounds: &[Opt<ScalarInterval>],
) -> Opt<ScalarInterval> {
    let specialized = specialize_expression(expression, bounds);
    expression_interval(&normalize_expression(&specialized), bounds)
}
