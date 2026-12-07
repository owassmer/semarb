//! The value of a number as it was written.
//!
//! A venue writes a number as decimal digits, and the digits are the fact: `0.1` is one tenth and
//! `0.10000000000000001` is another number. This module reads the bytes of a number token and
//! gives the rational it denotes, exactly. Nothing passes through a binary fraction.
//!
//! The grammar is RFC 8259's `number`, and no other:
//!
//! ```text
//! number   = [ "-" ] int [ "." 1*digit ] [ ("e" / "E") [ "+" / "-" ] 1*digit ]
//! int      = "0" / ( digit1-9 *digit )
//! ```
//!
//! The value of `[-] i . f e x` with `n` fraction digits is `±(i f as one integer) · 10^(x − n)`.
//!
//! The reading is total. Bytes that are not a number give `Malformed` with the position of the
//! first byte that cannot stand there (the length, when the bytes stop too soon). A number whose
//! exponent `x` is greater than `POWER_BOUND`, or whose power of ten `x − n` is beyond
//! `POWER_BOUND` either way, gives `Beyond`: its digits would take memory out of all proportion to
//! the token, and no quantity a venue states is of that size. That bound is this reader's and is
//! part of the form.

use crate::num::{Mag, PosMag, Sign, Q};

/// The greatest power of ten, up or down, a number may carry.
pub const POWER_BOUND: usize = 4096;

/// What the bytes of a number token are.
#[derive(Clone, PartialEq, Eq)]
pub enum Decimal {
    /// A number, with the rational it denotes.
    Value { value: Q },
    /// Not a number: `at` is the first position at which the grammar fails.
    Malformed { at: usize },
    /// A number whose power of ten is beyond `POWER_BOUND`.
    Beyond,
}

/// A decimal digit, as a word for a magnitude and as a count for an exponent. Both are written
/// out so that neither is a cast of the other.
#[derive(Clone, Copy)]
pub(crate) struct Digit {
    pub(crate) word: u64,
    pub(crate) count: usize,
}

/// The digit a byte is, where it is one of `0` to `9`.
pub(crate) fn digit(byte: u8) -> Option<Digit> {
    if byte == 48 {
        Some(Digit { word: 0, count: 0 })
    } else if byte == 49 {
        Some(Digit { word: 1, count: 1 })
    } else if byte == 50 {
        Some(Digit { word: 2, count: 2 })
    } else if byte == 51 {
        Some(Digit { word: 3, count: 3 })
    } else if byte == 52 {
        Some(Digit { word: 4, count: 4 })
    } else if byte == 53 {
        Some(Digit { word: 5, count: 5 })
    } else if byte == 54 {
        Some(Digit { word: 6, count: 6 })
    } else if byte == 55 {
        Some(Digit { word: 7, count: 7 })
    } else if byte == 56 {
        Some(Digit { word: 8, count: 8 })
    } else if byte == 57 {
        Some(Digit { word: 9, count: 9 })
    } else {
        None
    }
}

/// Ten to the `power`.
fn power_of_ten(power: usize) -> Mag {
    let ten = Mag::from_u64(10);
    let mut out = Mag::one();
    let mut i: usize = 0;
    while i < power {
        out = out.mul(&ten);
        i += 1;
    }
    out
}

/// The digits from `start` on, taken into `digits` as one integer, and where they stop.
struct Run {
    digits: Mag,
    count: usize,
    end: usize,
}

fn run_of_digits(bytes: &[u8], start: usize, before: Mag) -> Run {
    let ten = Mag::from_u64(10);
    let mut digits = before;
    let mut count: usize = 0;
    let mut i: usize = start;
    while i < bytes.len() {
        match digit(bytes[i]) {
            Some(d) => {
                digits = digits.mul(&ten).add(&Mag::from_u64(d.word));
                count += 1;
                i += 1;
            }
            None => {
                return Run {
                    digits,
                    count,
                    end: i,
                };
            }
        }
    }
    Run {
        digits,
        count,
        end: i,
    }
}

/// An exponent's digits from `start` on, as a number no greater than `POWER_BOUND`, or that they
/// pass it; and where they stop.
struct Exponent {
    value: usize,
    beyond: bool,
    count: usize,
    end: usize,
}

fn exponent_digits(bytes: &[u8], start: usize) -> Exponent {
    let mut value: usize = 0;
    let mut beyond = false;
    let mut count: usize = 0;
    let mut i: usize = start;
    while i < bytes.len() {
        match digit(bytes[i]) {
            Some(d) => {
                if !beyond {
                    value = value * 10 + d.count;
                    if value > POWER_BOUND {
                        beyond = true;
                    }
                }
                count += 1;
                i += 1;
            }
            None => {
                return Exponent {
                    value,
                    beyond,
                    count,
                    end: i,
                };
            }
        }
    }
    Exponent {
        value,
        beyond,
        count,
        end: i,
    }
}

/// The rational a number token's bytes denote.
pub fn read(bytes: &[u8]) -> Decimal {
    let mut at: usize = 0;
    let mut sign = Sign::NonNeg;
    if at < bytes.len() && bytes[at] == 45 {
        sign = Sign::Neg;
        at += 1;
    }

    // int: one digit at least, and no digit after a leading zero.
    if at >= bytes.len() {
        return Decimal::Malformed { at };
    }
    let leading_zero = bytes[at] == 48;
    let whole = run_of_digits(bytes, at, Mag::zero());
    if whole.count == 0 {
        return Decimal::Malformed { at };
    }
    if leading_zero && whole.count > 1 {
        return Decimal::Malformed { at: at + 1 };
    }
    at = whole.end;
    let mut digits = whole.digits;

    // frac: a point and one digit at least.
    let mut fraction_count: usize = 0;
    if at < bytes.len() && bytes[at] == 46 {
        let fraction = run_of_digits(bytes, at + 1, digits);
        if fraction.count == 0 {
            return Decimal::Malformed { at: at + 1 };
        }
        fraction_count = fraction.count;
        digits = fraction.digits;
        at = fraction.end;
    }

    // exp: e or E, an optional sign, and one digit at least.
    let mut exponent_up = true;
    let mut exponent: usize = 0;
    let mut beyond = false;
    if at < bytes.len() && (bytes[at] == 101 || bytes[at] == 69) {
        at += 1;
        if at < bytes.len() && bytes[at] == 43 {
            at += 1;
        } else if at < bytes.len() && bytes[at] == 45 {
            exponent_up = false;
            at += 1;
        }
        let read = exponent_digits(bytes, at);
        if read.count == 0 {
            return Decimal::Malformed { at };
        }
        exponent = read.value;
        beyond = read.beyond;
        at = read.end;
    }

    if at < bytes.len() {
        return Decimal::Malformed { at };
    }
    if beyond {
        return Decimal::Beyond;
    }

    // The power of ten is the exponent less the number of fraction digits.
    if exponent_up && exponent >= fraction_count {
        let up = exponent - fraction_count;
        let numer = digits.mul(&power_of_ten(up));
        Decimal::Value {
            value: Q::from_ratio(sign, numer, PosMag::one()),
        }
    } else {
        if fraction_count > POWER_BOUND + POWER_BOUND {
            return Decimal::Beyond;
        }
        let down = if exponent_up {
            fraction_count - exponent
        } else {
            exponent + fraction_count
        };
        if down > POWER_BOUND {
            return Decimal::Beyond;
        }
        match PosMag::from_mag(power_of_ten(down)) {
            Some(denom) => Decimal::Value {
                value: Q::from_ratio(sign, digits, denom),
            },
            // Ten to any power is positive, so this arm is not reached; it is here because
            // `PosMag::from_mag` cannot know that.
            None => Decimal::Beyond,
        }
    }
}
