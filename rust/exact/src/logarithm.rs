//! Rational enclosures of the real logarithm.
//!
//! The interval is part of the checked result. A series order is a computation budget, not an
//! assertion that an arbitrary absolute tolerance was reached: dyadic scaling also multiplies
//! the width of the interval for log(2). Financial callers compare the resulting exact width.

use crate::num::{Cmp, PosMag, PosQ, Sign, Q};
use crate::opt::Opt;

#[derive(Clone, PartialEq, Eq)]
pub struct LogInterval {
    pub lower: Q,
    pub upper: Q,
}

/// Exact dyadic identity `input = 2^exponent * mantissa`, with `1/2 <= mantissa < 2`.
/// The exponent is an integer represented by `Q`; its increments never use signed machine words.
#[derive(Clone, PartialEq, Eq)]
pub struct DyadicNormalization {
    pub mantissa: PosQ,
    pub exponent: Q,
}

fn two() -> PosQ {
    PosQ::whole(PosMag::after(&crate::num::Mag::one()))
}

fn divide_positive(numerator: &Q, denominator: &Q) -> Opt<Q> {
    match denominator {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Opt::Some {
            value: numerator.over(Sign::Pos, size),
        },
        Q::Zero
        | Q::Of {
            sign: Sign::Neg, ..
        } => Opt::None,
    }
}

pub fn normalize_dyadic(input: &PosQ) -> DyadicNormalization {
    let two = two();
    let half = two.reciprocal();
    let mut mantissa = input.clone();
    let mut exponent = Q::zero();
    while matches!(mantissa.compare(&two), Cmp::Greater | Cmp::Equal) {
        mantissa = mantissa.times(&half);
        exponent = exponent.add(&Q::one());
    }
    while matches!(mantissa.compare(&half), Cmp::Less) {
        mantissa = mantissa.times(&two);
        exponent = exponent.sub(&Q::one());
    }
    DyadicNormalization { mantissa, exponent }
}

/// The symmetric geometric enclosure proved by `SemArb.World.logSeries_encloses`.
/// The odd denominator is an exact rational counter, so `2 * terms + 1` cannot overflow.
pub fn log_series_interval(input: &PosQ, terms: u64) -> Opt<LogInterval> {
    let x = input.to_q();
    let z = match divide_positive(&x.sub(&Q::one()), &x.add(&Q::one())) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    let squared = z.mul(&z);
    let mut power = z;
    let mut sum = Q::zero();
    let mut odd = PosMag::one();
    let two_mag = crate::num::Mag::from_u64(2);
    let mut i = 0u64;
    while i < terms {
        let denominator = PosQ::whole(odd.clone());
        let term = power.over(Sign::Pos, &denominator);
        sum = sum.add(&term);
        power = power.mul(&squared);
        odd = odd.plus(&two_mag);
        i += 1;
    }
    let center = Q::from_u64(2).mul(&sum);
    let radius = match divide_positive(&Q::from_u64(2).mul(&power.abs()), &Q::one().sub(&squared)) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    Opt::Some {
        value: LogInterval {
            lower: center.sub(&radius),
            upper: center.add(&radius),
        },
    }
}

/// Transport already computed intervals through `log(x) = exponent * log(2) + log(mantissa)`.
/// The min/max pair is essential for negative exponents.
pub fn combine_dyadic(exponent: &Q, mantissa: &LogInterval, log_two: &LogInterval) -> LogInterval {
    let a = exponent.mul(&log_two.lower);
    let b = exponent.mul(&log_two.upper);
    LogInterval {
        lower: mantissa.lower.add(&a.min(&b)),
        upper: mantissa.upper.add(&a.max(&b)),
    }
}

/// Enclose the logarithm of every positive rational. Nonpositive arguments have no log-wealth
/// interpretation and are rejected. `terms = 0` is a valid (wide) enclosure.
pub fn log_interval(input: &Q, terms: u64) -> Opt<LogInterval> {
    let size = match input {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => size,
        Q::Zero
        | Q::Of {
            sign: Sign::Neg, ..
        } => return Opt::None,
    };
    let normalized = normalize_dyadic(size);
    let mantissa = match log_series_interval(&normalized.mantissa, terms) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    if normalized.exponent.is_zero() {
        return Opt::Some { value: mantissa };
    }
    let log_two = match log_series_interval(&two(), terms) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    Opt::Some {
        value: combine_dyadic(&normalized.exponent, &mantissa, &log_two),
    }
}
