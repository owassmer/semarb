//! Exact structural certificates for source expressions over continuous world coordinates.
//!
//! An interval may be represented by its endpoints for an affine cash expression. This check
//! establishes that property from the whole expression; samples at zero and one do not. An
//! expression outside this sufficient class remains symbolic in the source program.

use crate::amount::ScalarExpr;

pub fn expression_is_constant(expression: &ScalarExpr<usize>, coordinate: usize) -> bool {
    match expression {
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Input { name } => *name != coordinate,
        ScalarExpr::Add { a, b }
        | ScalarExpr::Mul { a, b }
        | ScalarExpr::Least { a, b }
        | ScalarExpr::Greatest { a, b } => {
            expression_is_constant(a, coordinate) && expression_is_constant(b, coordinate)
        }
        ScalarExpr::Neg { a }
        | ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => expression_is_constant(a, coordinate),
        ScalarExpr::DivOr { a, b, otherwise } => {
            expression_is_constant(a, coordinate)
                && expression_is_constant(b, coordinate)
                && expression_is_constant(otherwise, coordinate)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            expression_is_constant(a, coordinate)
                && expression_is_constant(b, coordinate)
                && expression_is_constant(when_le, coordinate)
                && expression_is_constant(otherwise, coordinate)
        }
    }
}

pub fn expression_is_affine(expression: &ScalarExpr<usize>, coordinate: usize) -> bool {
    match expression {
        ScalarExpr::Const { value: _ } | ScalarExpr::Input { name: _ } => true,
        ScalarExpr::Add { a, b } => {
            expression_is_affine(a, coordinate) && expression_is_affine(b, coordinate)
        }
        ScalarExpr::Mul { a, b } => {
            (expression_is_constant(a, coordinate) && expression_is_affine(b, coordinate))
                || (expression_is_affine(a, coordinate) && expression_is_constant(b, coordinate))
        }
        ScalarExpr::Neg { a } => expression_is_affine(a, coordinate),
        ScalarExpr::DivOr { a, b, otherwise } => {
            expression_is_constant(b, coordinate)
                && expression_is_affine(a, coordinate)
                && expression_is_affine(otherwise, coordinate)
        }
        ScalarExpr::Least { a, b } | ScalarExpr::Greatest { a, b } => {
            expression_is_constant(a, coordinate) && expression_is_constant(b, coordinate)
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            expression_is_constant(a, coordinate)
                && expression_is_constant(b, coordinate)
                && expression_is_affine(when_le, coordinate)
                && expression_is_affine(otherwise, coordinate)
        }
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => expression_is_constant(a, coordinate),
    }
}
