//! Certified enclosures of source expressions on continuous coordinate domains.
//!
//! These intervals are certificate regions, not economic states or payout outcomes. A None
//! input leaves its coordinate unbounded. A None result says this enclosure did not bound
//! the expression; the original expression and its source domain remain unchanged.

use crate::amount::{Rounding, ScalarExpr};
use crate::num::{Cmp, PosQ, Q};
use crate::opt::Opt;

#[derive(Clone, PartialEq, Eq)]
pub struct ScalarInterval {
    pub lower: Q,
    pub upper: Q,
}

pub fn interval_valid(value: &ScalarInterval) -> bool {
    !matches!(value.lower.compare(&value.upper), Cmp::Greater)
}

pub fn interval_singleton(value: &Q) -> ScalarInterval {
    ScalarInterval {
        lower: value.clone(),
        upper: value.clone(),
    }
}

pub fn interval_zero(value: &ScalarInterval) -> bool {
    value.lower.is_zero() && value.upper.is_zero()
}

pub fn interval_add(a: &ScalarInterval, b: &ScalarInterval) -> ScalarInterval {
    ScalarInterval {
        lower: a.lower.add(&b.lower),
        upper: a.upper.add(&b.upper),
    }
}

pub fn interval_neg(a: &ScalarInterval) -> ScalarInterval {
    ScalarInterval {
        lower: a.upper.neg(),
        upper: a.lower.neg(),
    }
}

pub fn interval_mul(a: &ScalarInterval, b: &ScalarInterval) -> ScalarInterval {
    let ll = a.lower.mul(&b.lower);
    let lu = a.lower.mul(&b.upper);
    let ul = a.upper.mul(&b.lower);
    let uu = a.upper.mul(&b.upper);
    ScalarInterval {
        lower: ll.min(&lu).min(&ul).min(&uu),
        upper: ll.max(&lu).max(&ul).max(&uu),
    }
}

pub fn interval_hull(a: &ScalarInterval, b: &ScalarInterval) -> ScalarInterval {
    ScalarInterval {
        lower: a.lower.min(&b.lower),
        upper: a.upper.max(&b.upper),
    }
}

pub fn interval_least(a: &ScalarInterval, b: &ScalarInterval) -> ScalarInterval {
    ScalarInterval {
        lower: a.lower.min(&b.lower),
        upper: a.upper.min(&b.upper),
    }
}

pub fn interval_greatest(a: &ScalarInterval, b: &ScalarInterval) -> ScalarInterval {
    ScalarInterval {
        lower: a.lower.max(&b.lower),
        upper: a.upper.max(&b.upper),
    }
}

pub fn interval_round(mode: Rounding, quantum: &PosQ, a: &ScalarInterval) -> ScalarInterval {
    ScalarInterval {
        lower: mode.apply(quantum, &a.lower),
        upper: mode.apply(quantum, &a.upper),
    }
}

/// Reciprocal is only used after the denominator interval excludes zero. Its sign is the
/// original rational sign, including for wholly negative denominator intervals.
pub fn interval_reciprocal(a: &ScalarInterval) -> Opt<ScalarInterval> {
    if !a.lower.is_positive() && !a.upper.is_negative() {
        return Opt::None;
    }
    match (&a.upper, &a.lower) {
        (
            Q::Of {
                sign: upper_sign,
                size: upper_size,
            },
            Q::Of {
                sign: lower_sign,
                size: lower_size,
            },
        ) => Opt::Some {
            value: ScalarInterval {
                lower: Q::one().over(*upper_sign, upper_size),
                upper: Q::one().over(*lower_sign, lower_size),
            },
        },
        (Q::Zero, Q::Zero | Q::Of { .. }) | (Q::Of { .. }, Q::Zero) => Opt::None,
    }
}

pub fn interval_div(a: &ScalarInterval, b: &ScalarInterval) -> Opt<ScalarInterval> {
    match interval_reciprocal(b) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: interval_mul(a, &value),
        },
    }
}

pub fn interval_comparison(a: &ScalarInterval, b: &ScalarInterval) -> Opt<bool> {
    if !matches!(a.upper.compare(&b.lower), Cmp::Greater) {
        Opt::Some { value: true }
    } else if matches!(b.upper.compare(&a.lower), Cmp::Less) {
        Opt::Some { value: false }
    } else {
        Opt::None
    }
}

pub fn multiply_enclosures(
    a: &Opt<ScalarInterval>,
    b: &Opt<ScalarInterval>,
) -> Opt<ScalarInterval> {
    if let Opt::Some { value } = a {
        if interval_zero(value) {
            return Opt::Some {
                value: interval_singleton(&Q::zero()),
            };
        }
    }
    if let Opt::Some { value } = b {
        if interval_zero(value) {
            return Opt::Some {
                value: interval_singleton(&Q::zero()),
            };
        }
    }
    match (a, b) {
        (Opt::Some { value: left }, Opt::Some { value: right }) => Opt::Some {
            value: interval_mul(left, right),
        },
        (Opt::None, Opt::None | Opt::Some { .. }) | (Opt::Some { .. }, Opt::None) => Opt::None,
    }
}

pub fn hull_enclosures(a: &Opt<ScalarInterval>, b: &Opt<ScalarInterval>) -> Opt<ScalarInterval> {
    match (a, b) {
        (Opt::Some { value: left }, Opt::Some { value: right }) => Opt::Some {
            value: interval_hull(left, right),
        },
        (Opt::None, Opt::None | Opt::Some { .. }) | (Opt::Some { .. }, Opt::None) => Opt::None,
    }
}

pub fn compare_enclosures(a: &Opt<ScalarInterval>, b: &Opt<ScalarInterval>) -> Opt<bool> {
    match (a, b) {
        (Opt::Some { value: left }, Opt::Some { value: right }) => interval_comparison(left, right),
        (Opt::None, Opt::None | Opt::Some { .. }) | (Opt::Some { .. }, Opt::None) => Opt::None,
    }
}

pub fn expression_interval(
    expression: &ScalarExpr<usize>,
    bounds: &[Opt<ScalarInterval>],
) -> Opt<ScalarInterval> {
    match expression {
        ScalarExpr::Const { value } => Opt::Some {
            value: interval_singleton(value),
        },
        ScalarExpr::Input { name } => {
            if *name >= bounds.len() {
                return Opt::None;
            }
            match &bounds[*name] {
                Opt::Some { value } => {
                    if interval_valid(value) {
                        Opt::Some {
                            value: value.clone(),
                        }
                    } else {
                        Opt::None
                    }
                }
                Opt::None => Opt::None,
            }
        }
        ScalarExpr::Add { a, b } => match (
            expression_interval(a, bounds),
            expression_interval(b, bounds),
        ) {
            (Opt::Some { value: left }, Opt::Some { value: right }) => Opt::Some {
                value: interval_add(&left, &right),
            },
            (Opt::None, Opt::None | Opt::Some { .. }) | (Opt::Some { .. }, Opt::None) => Opt::None,
        },
        ScalarExpr::Mul { a, b } => multiply_enclosures(
            &expression_interval(a, bounds),
            &expression_interval(b, bounds),
        ),
        ScalarExpr::Neg { a } => match expression_interval(a, bounds) {
            Opt::Some { value } => Opt::Some {
                value: interval_neg(&value),
            },
            Opt::None => Opt::None,
        },
        ScalarExpr::DivOr { a, b, otherwise } => match expression_interval(b, bounds) {
            Opt::Some { value: denominator } => {
                if interval_zero(&denominator) {
                    expression_interval(otherwise, bounds)
                } else {
                    match expression_interval(a, bounds) {
                        Opt::Some { value: numerator } => interval_div(&numerator, &denominator),
                        Opt::None => Opt::None,
                    }
                }
            }
            Opt::None => Opt::None,
        },
        ScalarExpr::Least { a, b } => match (
            expression_interval(a, bounds),
            expression_interval(b, bounds),
        ) {
            (Opt::Some { value: left }, Opt::Some { value: right }) => Opt::Some {
                value: interval_least(&left, &right),
            },
            (Opt::None, Opt::None | Opt::Some { .. }) | (Opt::Some { .. }, Opt::None) => Opt::None,
        },
        ScalarExpr::Greatest { a, b } => match (
            expression_interval(a, bounds),
            expression_interval(b, bounds),
        ) {
            (Opt::Some { value: left }, Opt::Some { value: right }) => Opt::Some {
                value: interval_greatest(&left, &right),
            },
            (Opt::None, Opt::None | Opt::Some { .. }) | (Opt::Some { .. }, Opt::None) => Opt::None,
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
                Opt::Some { value: true } => expression_interval(when_le, bounds),
                Opt::Some { value: false } => expression_interval(otherwise, bounds),
                Opt::None => hull_enclosures(
                    &expression_interval(when_le, bounds),
                    &expression_interval(otherwise, bounds),
                ),
            }
        }
        ScalarExpr::Round { mode, quantum, a } => match expression_interval(a, bounds) {
            Opt::Some { value } => Opt::Some {
                value: interval_round(*mode, quantum, &value),
            },
            Opt::None => Opt::None,
        },
    }
}
