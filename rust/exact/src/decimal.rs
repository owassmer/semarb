//! The value of a number as it was written.
//!
//! A venue writes a number as decimal digits, and the digits are the fact: `0.1` is one tenth and
//! `0.10000000000000001` is another number. This module reads the bytes of a number token and
//! gives the rational it denotes, exactly. Nothing passes through a binary fraction.
//!
//! What is read is a decimal numeral, which is positional notation and no one format's rule for
//! writing it:
//!
//! ```text
//! numeral  = [ "+" / "-" ] mantissa [ exponent ]
//! mantissa = 1*digit [ "." *digit ]  /  "." 1*digit
//! exponent = ("e" / "E") [ "+" / "-" ] 1*digit
//! ```
//!
//! Its value is the mantissa's digits as one integer, over ten to the number of them after the
//! point, times ten to the exponent, with the sign. So `+1`, `007`, `.5` and `1.` are numerals:
//! they are ways of writing numbers. A space, a separator or a letter among the bytes makes them
//! no numeral; a source that writes such things has them sliced apart by its codec.
//!
//! Which exponents a source writes is a fact about the source, and the row that reads the field
//! states it (`Exponents`): none, where the source writes plain decimals, or up to a greatest it
//! names. There is no bound of this reader's own. Fraction digits need none, since they cost
//! memory in proportion to the token; an exponent does not, so the reader holds a token to what
//! the row says its source writes.
//!
//! The reading is total. Bytes that are not a numeral give `Malformed` with the
//! position of the first byte that cannot stand there (the length, when the bytes stop too soon);
//! where the source writes no exponents, an exponent's mark is such a byte. A number whose
//! exponent is past the greatest the row states gives `Beyond`.

use crate::num::{Mag, PosMag, PosQ, Sign, Q};

/// Which exponents a source writes on a number.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Exponents {
    /// None: digits, and a point with digits after it.
    None,
    /// Any up to this, either way.
    UpTo { greatest: usize },
}

/// What the bytes of a number token are.
#[derive(Clone, PartialEq, Eq)]
pub enum Decimal {
    /// A number, with the rational it denotes.
    Value { value: Q },
    /// Not a number: `at` is the first position at which the grammar fails.
    Malformed { at: usize },
    /// A number whose exponent is past the greatest its source writes.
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

/// Ten to the `power`, which is not zero whatever the power.
pub(crate) fn ten_to(power: usize) -> PosMag {
    let ten = PosMag::after(&Mag::from_u64(9));
    let mut out = PosMag::one();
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

/// How an exponent's digits stand to the greatest the source writes: at or under it, with their
/// value, or past it.
#[derive(Clone, Copy)]
enum Extent {
    Within { value: usize },
    Past,
}

/// `extent` with one more digit after it.
fn with_digit(extent: Extent, digit: usize, greatest: usize) -> Extent {
    match extent {
        Extent::Past => Extent::Past,
        Extent::Within { value } => match value.checked_mul(10) {
            // Past what a word holds is past any greatest a row can state.
            None => Extent::Past,
            Some(tens) => match tens.checked_add(digit) {
                None => Extent::Past,
                Some(next) => {
                    if next > greatest {
                        Extent::Past
                    } else {
                        Extent::Within { value: next }
                    }
                }
            },
        },
    }
}

/// An exponent's digits from `start` on: how they stand to `greatest`, how many there are, and
/// where they stop.
struct Exponent {
    extent: Extent,
    count: usize,
    end: usize,
}

fn exponent_digits(bytes: &[u8], start: usize, greatest: usize) -> Exponent {
    let mut extent = Extent::Within { value: 0 };
    let mut count: usize = 0;
    let mut i: usize = start;
    while i < bytes.len() {
        match digit(bytes[i]) {
            Some(d) => {
                extent = with_digit(extent, d.count, greatest);
                count += 1;
                i += 1;
            }
            None => {
                return Exponent {
                    extent,
                    count,
                    end: i,
                };
            }
        }
    }
    Exponent {
        extent,
        count,
        end: i,
    }
}

/// The rational a number token's bytes denote, from a source that writes these exponents.
pub fn read(bytes: &[u8], exponents: Exponents) -> Decimal {
    let mut at: usize = 0;
    let mut sign = Sign::Pos;
    if at < bytes.len() && bytes[at] == 43 {
        at += 1;
    } else if at < bytes.len() && bytes[at] == 45 {
        sign = Sign::Neg;
        at += 1;
    }

    // The mantissa: digits, with at most one point among them, before them or after them.
    let whole = run_of_digits(bytes, at, Mag::zero());
    at = whole.end;
    let mut digits = whole.digits;
    let mut digit_count = whole.count;
    let mut fraction_count: usize = 0;
    if at < bytes.len() && bytes[at] == 46 {
        let fraction = run_of_digits(bytes, at + 1, digits);
        fraction_count = fraction.count;
        digit_count += fraction.count;
        digits = fraction.digits;
        at = fraction.end;
    }
    // One digit at least: where there is none, a digit was wanted here.
    if digit_count == 0 {
        return Decimal::Malformed { at };
    }

    // exp: e or E, an optional sign, and one digit at least, where the source writes one.
    let mut exponent_up = true;
    let mut extent = Extent::Within { value: 0 };
    if at < bytes.len() && (bytes[at] == 101 || bytes[at] == 69) {
        match exponents {
            Exponents::None => return Decimal::Malformed { at },
            Exponents::UpTo { greatest } => {
                at += 1;
                if at < bytes.len() && bytes[at] == 43 {
                    at += 1;
                } else if at < bytes.len() && bytes[at] == 45 {
                    exponent_up = false;
                    at += 1;
                }
                let read = exponent_digits(bytes, at, greatest);
                if read.count == 0 {
                    return Decimal::Malformed { at };
                }
                extent = read.extent;
                at = read.end;
            }
        }
    }

    if at < bytes.len() {
        return Decimal::Malformed { at };
    }

    // The digits as one integer, over ten to the number of fraction digits, then by ten to the
    // exponent one way or the other.
    match extent {
        Extent::Past => Decimal::Beyond,
        Extent::Within { value: exponent } => {
            let before_exponent = Q::from_ratio(sign, digits, ten_to(fraction_count));
            let by = PosQ::whole(ten_to(exponent));
            if exponent_up {
                Decimal::Value {
                    value: before_exponent.scaled(Sign::Pos, &by),
                }
            } else {
                Decimal::Value {
                    value: before_exponent.over(Sign::Pos, &by),
                }
            }
        }
    }
}
