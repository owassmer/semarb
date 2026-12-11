//! Source terms composed over shared continuous state, control and world coordinates.
//!
//! A source expression is kept once, with the expressions that bind its named inputs. The
//! same fill coordinate can change cash, position and maintenance, and the same release
//! coordinate can discharge both a claim and its cash entitlement. Composition never turns
//! those jointly determined changes into independent successor boxes.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::certificate::{RejectReason, Verdict};
use crate::conservation::PostingTerm;
use crate::num::Q;
use crate::opt::Opt;
use crate::policy_interval::{expression_interval, ScalarInterval};

/// Substitute every source input with its expression over the shared operator coordinates.
/// An input outside the supplied binding is a malformed program, not a zero-valued input.
pub fn substitute_expression(
    expression: &ScalarExpr<usize>,
    inputs: &[ScalarExpr<usize>],
) -> Opt<ScalarExpr<usize>> {
    match expression {
        ScalarExpr::Const { value } => Opt::Some {
            value: ScalarExpr::Const {
                value: value.clone(),
            },
        },
        ScalarExpr::Input { name } => {
            if *name >= inputs.len() {
                Opt::None
            } else {
                Opt::Some {
                    value: inputs[*name].clone(),
                }
            }
        }
        ScalarExpr::Add { a, b } => {
            let a = match substitute_expression(a, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let b = match substitute_expression(b, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            Opt::Some {
                value: ScalarExpr::Add {
                    a: Box::new(a),
                    b: Box::new(b),
                },
            }
        }
        ScalarExpr::Mul { a, b } => {
            let a = match substitute_expression(a, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let b = match substitute_expression(b, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            Opt::Some {
                value: ScalarExpr::Mul {
                    a: Box::new(a),
                    b: Box::new(b),
                },
            }
        }
        ScalarExpr::Neg { a } => match substitute_expression(a, inputs) {
            Opt::Some { value } => Opt::Some {
                value: ScalarExpr::Neg { a: Box::new(value) },
            },
            Opt::None => Opt::None,
        },
        ScalarExpr::DivOr { a, b, otherwise } => {
            let a = match substitute_expression(a, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let b = match substitute_expression(b, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let otherwise = match substitute_expression(otherwise, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            Opt::Some {
                value: ScalarExpr::DivOr {
                    a: Box::new(a),
                    b: Box::new(b),
                    otherwise: Box::new(otherwise),
                },
            }
        }
        ScalarExpr::Least { a, b } => {
            let a = match substitute_expression(a, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let b = match substitute_expression(b, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            Opt::Some {
                value: ScalarExpr::Least {
                    a: Box::new(a),
                    b: Box::new(b),
                },
            }
        }
        ScalarExpr::Greatest { a, b } => {
            let a = match substitute_expression(a, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let b = match substitute_expression(b, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            Opt::Some {
                value: ScalarExpr::Greatest {
                    a: Box::new(a),
                    b: Box::new(b),
                },
            }
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            let a = match substitute_expression(a, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let b = match substitute_expression(b, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let when_le = match substitute_expression(when_le, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            let otherwise = match substitute_expression(otherwise, inputs) {
                Opt::Some { value } => value,
                Opt::None => return Opt::None,
            };
            Opt::Some {
                value: ScalarExpr::IfLe {
                    a: Box::new(a),
                    b: Box::new(b),
                    when_le: Box::new(when_le),
                    otherwise: Box::new(otherwise),
                },
            }
        }
        ScalarExpr::Round { mode, quantum, a } => match substitute_expression(a, inputs) {
            Opt::Some { value } => Opt::Some {
                value: ScalarExpr::Round {
                    mode: *mode,
                    quantum: quantum.clone(),
                    a: Box::new(value),
                },
            },
            Opt::None => Opt::None,
        },
    }
}

/// One native occurrence evaluated by its governing term. The original input expressions are
/// retained for source correspondence; the composed expression is derived, never trusted.
#[derive(Clone, PartialEq, Eq)]
pub struct SymbolicPosting {
    pub occurrence_id: u64,
    /// The source occurrence is present exactly when this predicate is positive. It is a
    /// condition, not a fractional copy of a settlement or ticket charge.
    pub occurs: ScalarExpr<usize>,
    pub term: PostingTerm,
    pub inputs: Vec<ScalarExpr<usize>>,
}

pub fn posting_expression(posting: &SymbolicPosting) -> Opt<ScalarExpr<usize>> {
    if posting.inputs.len() != posting.term.input_count {
        return Opt::None;
    }
    match substitute_expression(&posting.term.expression, &posting.inputs) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: ScalarExpr::IfLe {
                a: Box::new(posting.occurs.clone()),
                b: Box::new(constant_expression(&Q::zero())),
                when_le: Box::new(constant_expression(&Q::zero())),
                otherwise: Box::new(value),
            },
        },
    }
}

/// One native accounting coordinate through the complete sequence of occurrences. Cash and
/// signed positions use this same update operator; only cash coordinates carry maintenance.
#[derive(Clone, PartialEq, Eq)]
pub struct SymbolicPath {
    pub opening: ScalarExpr<usize>,
    pub postings: Vec<SymbolicPosting>,
}

pub fn add_expression(a: &ScalarExpr<usize>, b: &ScalarExpr<usize>) -> ScalarExpr<usize> {
    ScalarExpr::Add {
        a: Box::new(a.clone()),
        b: Box::new(b.clone()),
    }
}

pub fn subtract_expression(a: &ScalarExpr<usize>, b: &ScalarExpr<usize>) -> ScalarExpr<usize> {
    ScalarExpr::Add {
        a: Box::new(a.clone()),
        b: Box::new(ScalarExpr::Neg {
            a: Box::new(b.clone()),
        }),
    }
}

/// Every prefix, including the opening. Each expression combines the postings before it is
/// bounded, so shared quantity, price, release and collateral coordinates remain shared.
pub fn path_prefixes(path: &SymbolicPath) -> Opt<Vec<ScalarExpr<usize>>> {
    let mut prefixes = Vec::new();
    let mut cash = path.opening.clone();
    prefixes.push(cash.clone());
    let mut i = 0;
    let mut valid = true;
    while i < path.postings.len() && valid {
        match posting_expression(&path.postings[i]) {
            Opt::Some { value } => {
                cash = add_expression(&cash, &value);
                prefixes.push(cash.clone());
            }
            Opt::None => valid = false,
        }
        i += 1;
    }
    if valid {
        Opt::Some { value: prefixes }
    } else {
        Opt::None
    }
}

/// Cash minus its source maintenance at the opening and every posting prefix.
pub fn cash_surpluses(
    path: &SymbolicPath,
    maintenance: &[ScalarExpr<usize>],
) -> Opt<Vec<ScalarExpr<usize>>> {
    let prefixes = match path_prefixes(path) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    if maintenance.len() != prefixes.len() {
        return Opt::None;
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < prefixes.len() {
        out.push(subtract_expression(&prefixes[i], &maintenance[i]));
        i += 1;
    }
    Opt::Some { value: out }
}

/// Certify all combined prefix surpluses on one proof region of the source domain. Failure
/// of an enclosure to prove a lower bound is a rejected certificate, never a fabricated
/// negative-world witness. The source expression/domain are available for a tighter proof.
pub fn check_cash_region(
    path: &SymbolicPath,
    maintenance: &[ScalarExpr<usize>],
    bounds: &[Opt<ScalarInterval>],
) -> Verdict<Vec<ScalarInterval>> {
    let expressions = match cash_surpluses(path, maintenance) {
        Opt::Some { value } => value,
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::DimensionMismatch,
            };
        }
    };
    let mut out = Vec::new();
    let mut i = 0;
    let mut valid = true;
    while i < expressions.len() && valid {
        match expression_interval(&expressions[i], bounds) {
            Opt::Some { value } => {
                if value.lower.is_negative() {
                    valid = false;
                } else {
                    out.push(value);
                }
            }
            Opt::None => valid = false,
        }
        i += 1;
    }
    if valid {
        Verdict::Established { checked: out }
    } else {
        Verdict::Rejected {
            reason: RejectReason::LowerBoundMismatch,
        }
    }
}

/// A transition uses a single coordinate environment for every pool and position update.
/// Domain constraints are scalar expressions required to be nonnegative. They retain source
/// equalities as two inequalities, conditional release and shared-capacity restrictions.
#[derive(Clone, PartialEq, Eq)]
pub struct SymbolicTransition {
    pub constraints: Vec<ScalarExpr<usize>>,
    pub coordinates: Vec<SymbolicPath>,
    pub elapsed: ScalarExpr<usize>,
}

/// The exact successor expressions. This function does not replace their joint image by the
/// product of independently bounded coordinates.
pub fn successor_expressions(transition: &SymbolicTransition) -> Opt<Vec<ScalarExpr<usize>>> {
    let mut successor = Vec::new();
    let mut i = 0;
    let mut valid = true;
    while i < transition.coordinates.len() && valid {
        match path_prefixes(&transition.coordinates[i]) {
            Opt::Some { value } => {
                if value.is_empty() {
                    valid = false;
                } else {
                    successor.push(value[value.len() - 1].clone());
                }
            }
            Opt::None => valid = false,
        }
        i += 1;
    }
    if valid {
        Opt::Some { value: successor }
    } else {
        Opt::None
    }
}

pub fn constant_expression(value: &Q) -> ScalarExpr<usize> {
    ScalarExpr::Const {
        value: value.clone(),
    }
}
