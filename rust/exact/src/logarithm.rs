//! Rational enclosures of the real logarithm.
//!
//! The interval is part of the checked result. A series order is a computation budget, not an
//! assertion that an arbitrary absolute tolerance was reached: dyadic scaling also multiplies
//! the width of the interval for log(2). Financial callers compare the resulting exact width.

use crate::num::{Cmp, Mag, PosMag, PosQ, Sign, Q};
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
    PosQ::whole(PosMag::after(&Mag::one()))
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

/// Use 30 guard bits: at four terms 59 rounding ticks are < 1e-12,
/// and at eight terms the 62-bit scale still fits one limb. Build the
/// scale in arbitrary-precision `PosMag` so `terms` never triggers fixed-width shift or multiplication overflow.
fn tick_scale(terms: u64) -> PosMag {
    let mut scale = PosMag::after(&Mag::from_u64(1_073_741_823));
    let sixteen = PosMag::after(&Mag::from_u64(15));
    let mut i = 0u64;
    while i < terms {
        scale = scale.mul(&sixteen);
        i += 1;
    }
    scale
}

fn ceil_div_mag(numer: &Mag, denom: &PosMag) -> Mag {
    let parts = numer.div_rem(denom);
    if parts.rem.is_zero() {
        parts.quot
    } else {
        parts.quot.add(&Mag::one())
    }
}

/// The first division reads the original numerator and denominator; only its
/// rounded endpoints enter the recurrence. For 1 <= input <= 2 the argument
/// z = (input - 1)/(input + 1) lies in [0, 1/3]. All subsequent terms are
/// nonnegative, so a geometric remainder is required only on the upper side.
fn bounded_log_ge_one(input: &PosQ, terms: u64) -> Opt<LogInterval> {
    let diff = match input.numer().as_mag().minus(input.denom().as_mag()) {
        Some(value) => value,
        None => return Opt::None,
    };
    if diff.is_zero() {
        return Opt::Some {
            value: LogInterval {
                lower: Q::zero(),
                upper: Q::zero(),
            },
        };
    }
    let sum_nd = input.numer().plus(input.denom().as_mag());
    let scale = tick_scale(terms);
    let scaled_z = diff.mul(scale.as_mag()).div_rem(&sum_nd);
    let z_lo = scaled_z.quot;
    let z_hi = if scaled_z.rem.is_zero() {
        z_lo.clone()
    } else {
        z_lo.add(&Mag::one())
    };
    let sq_lo = z_lo.mul(&z_lo).div_rem(&scale).quot;
    let sq_hi = ceil_div_mag(&z_hi.mul(&z_hi), &scale);
    let rem_sq = match scale.as_mag().minus(&sq_hi) {
        Some(value) => value,
        None => return Opt::None,
    };
    let one_minus_sq_hi = match PosMag::from_mag(rem_sq) {
        Some(value) => value,
        None => return Opt::None,
    };
    let mut pow_lo = z_lo;
    let mut pow_hi = z_hi;
    let mut sum_lo = Mag::zero();
    let mut sum_hi = Mag::zero();
    let mut odd = PosMag::one();
    let two_mag = Mag::from_u64(2);
    let mut i = 0u64;
    while i < terms {
        let term_lo = pow_lo.div_rem(&odd).quot;
        let term_hi = ceil_div_mag(&pow_hi, &odd);
        sum_lo = sum_lo.add(&term_lo);
        sum_hi = sum_hi.add(&term_hi);
        pow_lo = pow_lo.mul(&sq_lo).div_rem(&scale).quot;
        pow_hi = ceil_div_mag(&pow_hi.mul(&sq_hi), &scale);
        odd = odd.plus(&two_mag);
        i += 1;
    }
    let two_pow_hi = pow_hi.add(&pow_hi);
    let tail_hi = ceil_div_mag(&two_pow_hi.mul(scale.as_mag()), &one_minus_sq_hi);
    let lower_ticks = sum_lo.add(&sum_lo);
    let upper_ticks = sum_hi.add(&sum_hi).add(&tail_hi);
    Opt::Some {
        value: LogInterval {
            lower: Q::from_ratio(Sign::Pos, lower_ticks, scale.clone()),
            upper: Q::from_ratio(Sign::Pos, upper_ticks, scale),
        },
    }
}

/// Outward-rounded enclosure for any normalized mantissa `1/2 <= mantissa <= 2`.
/// Values in `[1/2, 1)` are reflected via `log(m) = -log(1/m)` so all series terms are nonnegative.
fn bounded_log_mantissa(mantissa: &PosQ, terms: u64) -> Opt<LogInterval> {
    let one = PosQ::one();
    match mantissa.compare(&one) {
        Cmp::Equal => Opt::Some {
            value: LogInterval {
                lower: Q::zero(),
                upper: Q::zero(),
            },
        },
        Cmp::Greater => bounded_log_ge_one(mantissa, terms),
        Cmp::Less => {
            let reflected = mantissa.reciprocal();
            match bounded_log_ge_one(&reflected, terms) {
                Opt::Some { value } => Opt::Some {
                    value: LogInterval {
                        lower: value.upper.neg(),
                        upper: value.lower.neg(),
                    },
                },
                Opt::None => Opt::None,
            }
        }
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
    let mantissa = match bounded_log_mantissa(&normalized.mantissa, terms) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    if normalized.exponent.is_zero() {
        return Opt::Some { value: mantissa };
    }
    let log_two = match bounded_log_ge_one(&two(), terms) {
        Opt::Some { value } => value,
        Opt::None => return Opt::None,
    };
    Opt::Some {
        value: combine_dyadic(&normalized.exponent, &mantissa, &log_two),
    }
}
