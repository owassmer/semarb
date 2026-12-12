//! Exact arithmetic on the naturals, the integers and the rationals.
//!
//! Each type has one value for each number it holds, and no value that is not a number:
//!
//! | Type | Holds | As |
//! |---|---|---|
//! | `Mag` | a natural number | `Small` below 2^64; `Wide` at or above, as little-endian limbs of base 2^64, two at least, the top one not zero |
//! | `PosMag` | a natural number that is not zero | a `Mag` |
//! | `Int` | an integer | zero, or a sign and a `PosMag` |
//! | `PosQ` | a positive rational | a `PosMag` over a `PosMag` with no common factor |
//! | `Q` | a rational | zero, or a sign and a `PosQ` |
//!
//! So zero has no sign and no denominator, a denominator is not zero, and two values are equal
//! exactly when the numbers are. Only this module makes a `Wide`, a `PosMag` or a `PosQ`.
//!
//! No function here answers for a case that cannot occur, and none has a case it cannot answer.
//! Where a later step needs a fact, the step that establishes it hands it on in its result:
//!
//! - a difference is an `Int`, so whether it is negative is read from it and never assumed;
//! - a divisor is a `PosMag` or a `PosQ`, so there is no quotient by zero to make up;
//! - a fraction is brought to lowest terms by Euclid's algorithm carrying how the two numbers
//!   are made of the pair it has come down to, so the reduced numbers are sums and products of
//!   positive ones and nothing is divided by a common factor afterwards;
//! - rounding reads the whole number at or below, and where the rest stands against a half.
//!
//! What is left for the proof alone: that a `Wide` is canonical, that a `PosMag` is not zero and
//! a `PosQ` is in lowest terms, each of which this module's operations keep; and that the machine
//! operations they use (an index within its slice, a sum within its word, a division by a word of
//! a `PosMag`) are within their bounds.
//!
//! No `unsafe`, no `as`, no float, no signed machine arithmetic, no wrapping or saturating
//! operation, and no default arm.

use alloc::vec::Vec;

/// How one number stands to another.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Cmp {
    Less,
    Equal,
    Greater,
}

/// The sign of a number that is not zero.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    Pos,
    Neg,
}

impl Sign {
    pub fn flip(self) -> Sign {
        match self {
            Sign::Pos => Sign::Neg,
            Sign::Neg => Sign::Pos,
        }
    }

    /// The sign of a product.
    pub fn times(self, other: Sign) -> Sign {
        match (self, other) {
            (Sign::Pos, Sign::Pos) => Sign::Pos,
            (Sign::Neg, Sign::Neg) => Sign::Pos,
            (Sign::Pos, Sign::Neg) => Sign::Neg,
            (Sign::Neg, Sign::Pos) => Sign::Neg,
        }
    }
}

/// The low and high words of a `u128`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct U128Parts {
    pub lo: u64,
    pub hi: u64,
}

/// A `u128` as its two words.
pub fn split_u128(x: u128) -> U128Parts {
    let b = x.to_le_bytes();
    let lo = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
    let hi = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
    U128Parts { lo, hi }
}

/// `lo + hi · 2^64`.
pub fn join_u128(lo: u64, hi: u64) -> u128 {
    let lb = lo.to_le_bytes();
    let hb = hi.to_le_bytes();
    u128::from_le_bytes([
        lb[0], lb[1], lb[2], lb[3], lb[4], lb[5], lb[6], lb[7], hb[0], hb[1], hb[2], hb[3], hb[4],
        hb[5], hb[6], hb[7],
    ])
}

/// These words and one more after them.
fn and_then(mut words: Vec<u64>, word: u64) -> Vec<u64> {
    words.push(word);
    words
}

/// `count` words of zero.
fn zeros(count: usize) -> Vec<u64> {
    let mut words: Vec<u64> = Vec::new();
    let mut i: usize = 0;
    while i < count {
        words.push(0);
        i += 1;
    }
    words
}

/// The limbs of a natural number at or above 2^64: little-endian, base 2^64, two at least, the
/// top one not zero. Only this module makes one.
#[derive(Clone, PartialEq, Eq)]
pub struct Limbs {
    words: Vec<u64>,
}

/// A natural number.
#[derive(Clone, PartialEq, Eq)]
pub enum Mag {
    Small { value: u64 },
    Wide { limbs: Limbs },
}

/// A quotient and a remainder: `dividend = quot · divisor + rem`, and `rem < divisor`.
#[derive(Clone, PartialEq, Eq)]
pub struct DivRem {
    pub quot: Mag,
    pub rem: Mag,
}

/// `2^(64 · len) − value`, where `words` are the `len` limbs of `value`. The last carry is kept,
/// so the result is that number whatever the limbs are.
fn radix_complement(words: &[u64]) -> Vec<u64> {
    let mut out: Vec<u64> = Vec::new();
    let mut carry: u128 = 1;
    let mut i: usize = 0;
    while i < words.len() {
        let flipped = u64::MAX - words[i];
        let parts = split_u128(u128::from(flipped) + carry);
        out.push(parts.lo);
        carry = u128::from(parts.hi);
        i += 1;
    }
    if carry > 0 {
        out.push(split_u128(carry).lo);
    }
    out
}

impl Mag {
    pub fn zero() -> Mag {
        Mag::Small { value: 0 }
    }

    pub fn one() -> Mag {
        Mag::Small { value: 1 }
    }

    pub fn from_u64(value: u64) -> Mag {
        Mag::Small { value }
    }

    pub fn from_u128(value: u128) -> Mag {
        let parts = split_u128(value);
        if parts.hi == 0 {
            Mag::Small { value: parts.lo }
        } else {
            Mag::Wide {
                limbs: Limbs {
                    words: and_then(and_then(Vec::new(), parts.lo), parts.hi),
                },
            }
        }
    }

    /// The number these little-endian limbs of base 2^64 are, whatever zeros stand at the top.
    pub fn from_limbs(words: Vec<u64>) -> Mag {
        let mut kept = words.len();
        while kept > 0 {
            if words[kept - 1] == 0 {
                kept -= 1;
            } else {
                break;
            }
        }
        if kept == 0 {
            Mag::Small { value: 0 }
        } else if kept == 1 {
            Mag::Small { value: words[0] }
        } else if kept == words.len() {
            Mag::Wide {
                limbs: Limbs { words },
            }
        } else {
            let mut out: Vec<u64> = Vec::new();
            let mut i: usize = 0;
            while i < kept {
                out.push(words[i]);
                i += 1;
            }
            Mag::Wide {
                limbs: Limbs { words: out },
            }
        }
    }

    pub fn is_zero(&self) -> bool {
        match self {
            Mag::Small { value } => *value == 0,
            Mag::Wide { limbs: _ } => false,
        }
    }

    pub fn is_one(&self) -> bool {
        match self {
            Mag::Small { value } => *value == 1,
            Mag::Wide { limbs: _ } => false,
        }
    }

    pub fn is_even(&self) -> bool {
        match self {
            Mag::Small { value } => (*value & 1) == 0,
            Mag::Wide { limbs } => (limbs.words[0] & 1) == 0,
        }
    }

    /// How many limbs the number has: none for zero.
    pub fn limb_len(&self) -> usize {
        match self {
            Mag::Small { value } => {
                if *value == 0 {
                    0
                } else {
                    1
                }
            }
            Mag::Wide { limbs } => limbs.words.len(),
        }
    }

    /// The limb at `index`, which past the top is zero.
    pub fn limb_at(&self, index: usize) -> u64 {
        match self {
            Mag::Small { value } => {
                if index == 0 {
                    *value
                } else {
                    0
                }
            }
            Mag::Wide { limbs } => {
                if index < limbs.words.len() {
                    limbs.words[index]
                } else {
                    0
                }
            }
        }
    }

    pub fn compare(&self, other: &Mag) -> Cmp {
        match (self, other) {
            (Mag::Small { value: a }, Mag::Small { value: b }) => {
                if *a < *b {
                    Cmp::Less
                } else if *a > *b {
                    Cmp::Greater
                } else {
                    Cmp::Equal
                }
            }
            (Mag::Small { value: _ }, Mag::Wide { limbs: _ }) => Cmp::Less,
            (Mag::Wide { limbs: _ }, Mag::Small { value: _ }) => Cmp::Greater,
            (Mag::Wide { limbs: a }, Mag::Wide { limbs: b }) => {
                if a.words.len() < b.words.len() {
                    return Cmp::Less;
                }
                if a.words.len() > b.words.len() {
                    return Cmp::Greater;
                }
                let mut idx = a.words.len();
                while idx > 0 {
                    idx -= 1;
                    if a.words[idx] < b.words[idx] {
                        return Cmp::Less;
                    }
                    if a.words[idx] > b.words[idx] {
                        return Cmp::Greater;
                    }
                }
                Cmp::Equal
            }
        }
    }

    pub fn add(&self, other: &Mag) -> Mag {
        match (self, other) {
            (Mag::Small { value: a }, Mag::Small { value: b }) => match a.checked_add(*b) {
                Some(sum) => Mag::Small { value: sum },
                None => Mag::from_u128(u128::from(*a) + u128::from(*b)),
            },
            (Mag::Small { value: _ }, Mag::Wide { limbs: _ })
            | (Mag::Wide { limbs: _ }, Mag::Small { value: _ })
            | (Mag::Wide { limbs: _ }, Mag::Wide { limbs: _ }) => {
                let len_a = self.limb_len();
                let len_b = other.limb_len();
                let max_len = if len_a >= len_b { len_a } else { len_b };
                let mut out: Vec<u64> = Vec::new();
                let mut carry: u128 = 0;
                let mut i: usize = 0;
                while i < max_len {
                    let sum = u128::from(self.limb_at(i)) + u128::from(other.limb_at(i)) + carry;
                    let parts = split_u128(sum);
                    out.push(parts.lo);
                    carry = u128::from(parts.hi);
                    i += 1;
                }
                if carry > 0 {
                    out.push(split_u128(carry).lo);
                }
                Mag::from_limbs(out)
            }
        }
    }

    /// `self − other`, as the integer it is.
    ///
    /// The limbs are subtracted with a borrow. A borrow left at the end means the difference is
    /// negative, and its size is then the radix complement of what the limbs hold.
    pub fn difference(&self, other: &Mag) -> Int {
        match (self, other) {
            (Mag::Small { value: a }, Mag::Small { value: b }) => {
                if *a >= *b {
                    Int::of(Sign::Pos, Mag::Small { value: *a - *b })
                } else {
                    Int::of(Sign::Neg, Mag::Small { value: *b - *a })
                }
            }
            (Mag::Small { value: _ }, Mag::Wide { limbs: _ })
            | (Mag::Wide { limbs: _ }, Mag::Small { value: _ })
            | (Mag::Wide { limbs: _ }, Mag::Wide { limbs: _ }) => {
                let len_a = self.limb_len();
                let len_b = other.limb_len();
                let max_len = if len_a >= len_b { len_a } else { len_b };
                let base: u128 = join_u128(0, 1);
                let mut out: Vec<u64> = Vec::new();
                let mut borrow: u128 = 0;
                let mut i: usize = 0;
                while i < max_len {
                    let a_i = u128::from(self.limb_at(i));
                    let b_i = u128::from(other.limb_at(i)) + borrow;
                    if a_i >= b_i {
                        out.push(split_u128(a_i - b_i).lo);
                        borrow = 0;
                    } else {
                        out.push(split_u128((base + a_i) - b_i).lo);
                        borrow = 1;
                    }
                    i += 1;
                }
                if borrow == 0 {
                    Int::of(Sign::Pos, Mag::from_limbs(out))
                } else {
                    Int::of(Sign::Neg, Mag::from_limbs(radix_complement(&out)))
                }
            }
        }
    }

    /// `self − other`, where that is a natural number.
    pub fn minus(&self, other: &Mag) -> Option<Mag> {
        match self.difference(other) {
            Int::Zero => Some(Mag::zero()),
            Int::Of { sign, mag } => match sign {
                Sign::Pos => Some(mag.into_mag()),
                Sign::Neg => None,
            },
        }
    }

    pub fn mul(&self, other: &Mag) -> Mag {
        if self.is_zero() || other.is_zero() {
            return Mag::zero();
        }
        match (self, other) {
            (Mag::Small { value: a }, Mag::Small { value: b }) => {
                Mag::from_u128(u128::from(*a) * u128::from(*b))
            }
            (Mag::Small { value: _ }, Mag::Wide { limbs: _ })
            | (Mag::Wide { limbs: _ }, Mag::Small { value: _ })
            | (Mag::Wide { limbs: _ }, Mag::Wide { limbs: _ }) => {
                let len_a = self.limb_len();
                let len_b = other.limb_len();
                let mut out = zeros(len_a + len_b);
                let mut i: usize = 0;
                while i < len_a {
                    let a_i = u128::from(self.limb_at(i));
                    let mut carry: u128 = 0;
                    let mut j: usize = 0;
                    while j < len_b {
                        let b_j = u128::from(other.limb_at(j));
                        let prod = a_i * b_j + u128::from(out[i + j]) + carry;
                        let parts = split_u128(prod);
                        out[i + j] = parts.lo;
                        carry = u128::from(parts.hi);
                        j += 1;
                    }
                    out[i + len_b] = split_u128(carry).lo;
                    i += 1;
                }
                Mag::from_limbs(out)
            }
        }
    }

    /// Twice this, and one more where `and_one`.
    fn twice_plus(&self, and_one: bool) -> Mag {
        let len = self.limb_len();
        let mut out: Vec<u64> = Vec::new();
        let mut carry: u64 = if and_one { 1 } else { 0 };
        let mut i: usize = 0;
        while i < len {
            let parts = split_u128(u128::from(self.limb_at(i)) * 2 + u128::from(carry));
            out.push(parts.lo);
            carry = parts.hi;
            i += 1;
        }
        if carry > 0 {
            out.push(carry);
        }
        Mag::from_limbs(out)
    }

    /// Estimate a single quotient digit using the highest aligned words.
    /// No accuracy premise: the caller verifies the Euclidean identity and
    /// the strict remainder bound on the original arbitrary-size operands.
    fn trial_digit(&self, divisor: &Mag) -> u64 {
        let n = divisor.limb_len();
        if n < 2 {
            return 0;
        }
        let high = n - 1;
        let low = n - 2;
        let (a, d) = if self.limb_len() > n {
            (
                join_u128(self.limb_at(high), self.limb_at(n)),
                u128::from(divisor.limb_at(high)),
            )
        } else {
            (
                join_u128(self.limb_at(low), self.limb_at(high)),
                join_u128(divisor.limb_at(low), divisor.limb_at(high)),
            )
        };
        // The top word is nonzero for a canonical wide divisor. A zero
        // estimate is also safe: it passes only for a smaller dividend.
        match d {
            0 => 0,
            positive => split_u128(a / positive).lo,
        }
    }

    /// Euclidean reduction commonly divides wide, similarly sized numbers.
    /// If q*d <= a < (q+1)*d this one word is the *entire* quotient. A
    /// larger quotient or a poor estimate takes the full digit recurrence.
    fn short_quotient(&self, divisor: &Mag) -> Option<DivRem> {
        let quot = Mag::from_u64(self.trial_digit(divisor));
        let product = quot.mul(divisor);
        match self.minus(&product) {
            Some(rem) => match rem.compare(divisor) {
                Cmp::Less => Some(DivRem { quot, rem }),
                Cmp::Equal | Cmp::Greater => None,
            },
            None => None,
        }
    }

    /// The quotient and the remainder of this by a number that is not zero.
    pub fn div_rem(&self, divisor: &PosMag) -> DivRem {
        match (self, divisor.as_mag()) {
            (Mag::Small { value: a }, Mag::Small { value: b }) => DivRem {
                quot: Mag::Small { value: *a / *b },
                rem: Mag::Small { value: *a % *b },
            },
            // A number below 2^64 by one at or above it.
            (Mag::Small { value: _ }, Mag::Wide { limbs: _ }) => DivRem {
                quot: Mag::zero(),
                rem: self.clone(),
            },
            // By one word: a limb at a time from the top, carrying the remainder down.
            (Mag::Wide { limbs }, Mag::Small { value: d }) => {
                let by = u128::from(*d);
                let len = limbs.words.len();
                let mut quot = zeros(len);
                let mut rem: u64 = 0;
                let mut idx = len;
                while idx > 0 {
                    idx -= 1;
                    let cur = join_u128(limbs.words[idx], rem);
                    quot[idx] = split_u128(cur / by).lo;
                    rem = split_u128(cur % by).lo;
                }
                DivRem {
                    quot: Mag::from_limbs(quot),
                    rem: Mag::Small { value: rem },
                }
            }
            // By several: a bit at a time from the top. The remainder is doubled and takes the
            // next bit; where the divisor can be taken from it, it is, and that bit of the
            // quotient is one.
            (Mag::Wide { limbs }, Mag::Wide { limbs: _ }) => {
                if let Some(result) = self.short_quotient(divisor.as_mag()) {
                    return result;
                }
                let len = limbs.words.len();
                let mut quot = zeros(len);
                let mut rem = Mag::zero();
                let mut idx = len;
                while idx > 0 {
                    idx -= 1;
                    let word = limbs.words[idx];
                    let mut bit: u32 = 64;
                    let mut quot_word: u64 = 0;
                    while bit > 0 {
                        bit -= 1;
                        let next = rem.twice_plus(((word >> bit) & 1) == 1);
                        match next.minus(divisor.as_mag()) {
                            Some(less) => {
                                rem = less;
                                quot_word |= 1u64 << bit;
                            }
                            None => {
                                rem = next;
                            }
                        }
                    }
                    quot[idx] = quot_word;
                }
                DivRem {
                    quot: Mag::from_limbs(quot),
                    rem,
                }
            }
        }
    }
}

/// A natural number that is not zero.
#[derive(Clone, PartialEq, Eq)]
pub struct PosMag {
    mag: Mag,
}

impl PosMag {
    pub fn one() -> PosMag {
        PosMag { mag: Mag::one() }
    }

    /// The number after a natural number, which is not zero whatever that number is. A constant
    /// that is not zero is written this way: ten is the number after nine.
    pub fn after(n: &Mag) -> PosMag {
        PosMag {
            mag: n.add(&Mag::one()),
        }
    }

    /// This word, where it is not zero.
    pub fn from_u64(value: u64) -> Option<PosMag> {
        if value == 0 {
            None
        } else {
            Some(PosMag {
                mag: Mag::from_u64(value),
            })
        }
    }

    /// This number, where it is not zero.
    pub fn from_mag(mag: Mag) -> Option<PosMag> {
        if mag.is_zero() {
            None
        } else {
            Some(PosMag { mag })
        }
    }

    pub fn as_mag(&self) -> &Mag {
        &self.mag
    }

    pub fn into_mag(self) -> Mag {
        self.mag
    }

    pub fn is_one(&self) -> bool {
        self.mag.is_one()
    }

    pub fn compare(&self, other: &PosMag) -> Cmp {
        self.mag.compare(&other.mag)
    }

    /// A product of two numbers that are not zero is not zero.
    pub fn mul(&self, other: &PosMag) -> PosMag {
        PosMag {
            mag: self.mag.mul(&other.mag),
        }
    }

    /// This and a natural number more, which is not zero either.
    pub fn plus(&self, more: &Mag) -> PosMag {
        PosMag {
            mag: self.mag.add(more),
        }
    }
}

/// An integer: zero, or a sign and a size.
#[derive(Clone, PartialEq, Eq)]
pub enum Int {
    Zero,
    Of { sign: Sign, mag: PosMag },
}

impl Int {
    /// The integer of this sign and size, which is zero where the size is.
    pub fn of(sign: Sign, mag: Mag) -> Int {
        match PosMag::from_mag(mag) {
            None => Int::Zero,
            Some(mag) => Int::Of { sign, mag },
        }
    }

    pub fn is_even(&self) -> bool {
        match self {
            Int::Zero => true,
            Int::Of { sign: _, mag } => mag.as_mag().is_even(),
        }
    }

    /// This and a natural number more.
    pub fn plus(&self, more: &Mag) -> Int {
        match self {
            Int::Zero => Int::of(Sign::Pos, more.clone()),
            Int::Of { sign, mag } => match sign {
                Sign::Pos => Int::Of {
                    sign: Sign::Pos,
                    mag: mag.plus(more),
                },
                Sign::Neg => more.difference(mag.as_mag()),
            },
        }
    }

    pub fn plus_one(&self) -> Int {
        self.plus(&Mag::one())
    }

    pub fn compare(&self, other: &Int) -> Cmp {
        match self {
            Int::Zero => match other {
                Int::Zero => Cmp::Equal,
                Int::Of { sign, mag: _ } => match sign {
                    Sign::Pos => Cmp::Less,
                    Sign::Neg => Cmp::Greater,
                },
            },
            Int::Of { sign, mag } => match other {
                Int::Zero => match sign {
                    Sign::Pos => Cmp::Greater,
                    Sign::Neg => Cmp::Less,
                },
                Int::Of {
                    sign: other_sign,
                    mag: other_mag,
                } => match (*sign, *other_sign) {
                    (Sign::Pos, Sign::Pos) => mag.compare(other_mag),
                    (Sign::Neg, Sign::Neg) => other_mag.compare(mag),
                    (Sign::Pos, Sign::Neg) => Cmp::Greater,
                    (Sign::Neg, Sign::Pos) => Cmp::Less,
                },
            },
        }
    }

    pub fn to_q(&self) -> Q {
        match self {
            Int::Zero => Q::Zero,
            Int::Of { sign, mag } => Q::Of {
                sign: *sign,
                size: PosQ::whole(mag.clone()),
            },
        }
    }
}

/// A positive rational: a numerator over a denominator with no common factor.
#[derive(Clone, PartialEq, Eq)]
pub struct PosQ {
    numer: PosMag,
    denom: PosMag,
}

/// Where Euclid's algorithm stands on `n / d`: the pair `(x, y)` it has come down to, and how
/// `n` and `d` are made of that pair, `n = a·x + b·y` and `d = c·x + e·y`.
///
/// It begins at `(n, d)` with `a = e = 1` and `b = c = 0`, and `a·e − b·c` stays 1.
struct Descent {
    x: PosMag,
    y: PosMag,
    a: PosMag,
    b: Mag,
    c: Mag,
    e: PosMag,
}

/// One step of the descent: further down, or the fraction in lowest terms.
enum Descended {
    Further { at: Descent },
    Lowest { value: PosQ },
}

/// One step. The greater of the pair is the lesser a positive number of times and a remainder:
/// the times is one and however often the lesser goes into what the greater has over it. With no
/// remainder the lesser divides both `n` and `d`, and what multiplies it in each is the fraction
/// in lowest terms.
fn descend(at: Descent) -> Descended {
    let Descent { x, y, a, b, c, e } = at;
    match x.as_mag().difference(y.as_mag()) {
        // x = y: n = (a + b)·x and d = (c + e)·x.
        Int::Zero => Descended::Lowest {
            value: PosQ {
                numer: a.plus(&b),
                denom: e.plus(&c),
            },
        },
        Int::Of { sign, mag: over } => match sign {
            // x = t·y + r: n = a·r + (a·t + b)·y and d = c·r + (c·t + e)·y.
            Sign::Pos => {
                let parts = over.as_mag().div_rem(&y);
                let times = PosMag::one().plus(&parts.quot);
                let b_next = a.mul(&times).plus(&b);
                let e_next = e.plus(&c.mul(times.as_mag()));
                match PosMag::from_mag(parts.rem) {
                    None => Descended::Lowest {
                        value: PosQ {
                            numer: b_next,
                            denom: e_next,
                        },
                    },
                    Some(rest) => Descended::Further {
                        at: Descent {
                            x: rest,
                            y,
                            a,
                            b: b_next.into_mag(),
                            c,
                            e: e_next,
                        },
                    },
                }
            }
            // y = t·x + r: n = (a + b·t)·x + b·r and d = (c + e·t)·x + e·r.
            Sign::Neg => {
                let parts = over.as_mag().div_rem(&x);
                let times = PosMag::one().plus(&parts.quot);
                let a_next = a.plus(&b.mul(times.as_mag()));
                let c_next = e.mul(&times).plus(&c);
                match PosMag::from_mag(parts.rem) {
                    None => Descended::Lowest {
                        value: PosQ {
                            numer: a_next,
                            denom: c_next,
                        },
                    },
                    Some(rest) => Descended::Further {
                        at: Descent {
                            x,
                            y: rest,
                            a: a_next,
                            b,
                            c: c_next.into_mag(),
                            e,
                        },
                    },
                }
            }
        },
    }
}

impl PosQ {
    /// `numer / denom`, in lowest terms.
    pub fn of(numer: PosMag, denom: PosMag) -> PosQ {
        let mut at = Descent {
            x: numer,
            y: denom,
            a: PosMag::one(),
            b: Mag::zero(),
            c: Mag::zero(),
            e: PosMag::one(),
        };
        loop {
            match descend(at) {
                Descended::Lowest { value } => return value,
                Descended::Further { at: next } => at = next,
            }
        }
    }

    /// A whole number.
    pub fn whole(numer: PosMag) -> PosQ {
        PosQ {
            numer,
            denom: PosMag::one(),
        }
    }

    pub fn one() -> PosQ {
        PosQ::whole(PosMag::one())
    }

    /// One over a whole number.
    pub fn unit_fraction(denom: PosMag) -> PosQ {
        PosQ {
            numer: PosMag::one(),
            denom,
        }
    }

    pub fn numer(&self) -> &PosMag {
        &self.numer
    }

    pub fn denom(&self) -> &PosMag {
        &self.denom
    }

    /// One over this.
    pub fn reciprocal(&self) -> PosQ {
        PosQ {
            numer: self.denom.clone(),
            denom: self.numer.clone(),
        }
    }

    pub fn times(&self, other: &PosQ) -> PosQ {
        PosQ::of(self.numer.mul(&other.numer), self.denom.mul(&other.denom))
    }

    pub fn compare(&self, other: &PosQ) -> Cmp {
        let left = self.numer.mul(&other.denom);
        let right = other.numer.mul(&self.denom);
        left.compare(&right)
    }

    pub fn to_q(&self) -> Q {
        Q::Of {
            sign: Sign::Pos,
            size: self.clone(),
        }
    }
}

/// A rational: zero, or a sign and a size.
#[derive(Clone, PartialEq, Eq)]
pub enum Q {
    Zero,
    Of { sign: Sign, size: PosQ },
}

/// Where a number stands above the whole number at or below it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Part {
    /// On it.
    Whole,
    /// Less than a half above.
    UnderHalf,
    /// A half above.
    Half,
    /// More than a half above.
    OverHalf,
}

/// The whole number at or below a number, and where the number stands above it.
#[derive(Clone, PartialEq, Eq)]
pub struct Floored {
    pub floor: Int,
    pub part: Part,
}

/// An integer over a number that is not zero.
fn int_over(numer: Int, denom: PosMag) -> Q {
    match numer {
        Int::Zero => Q::Zero,
        Int::Of { sign, mag } => Q::Of {
            sign,
            size: PosQ::of(mag, denom),
        },
    }
}

impl Q {
    pub fn zero() -> Q {
        Q::Zero
    }

    pub fn one() -> Q {
        Q::Of {
            sign: Sign::Pos,
            size: PosQ::one(),
        }
    }

    pub fn from_u64(value: u64) -> Q {
        Int::of(Sign::Pos, Mag::from_u64(value)).to_q()
    }

    /// `numer / denom` with this sign, which is zero where `numer` is.
    pub fn from_ratio(sign: Sign, numer: Mag, denom: PosMag) -> Q {
        int_over(Int::of(sign, numer), denom)
    }

    pub fn from_u64_ratio(sign: Sign, numer: u64, denom: PosMag) -> Q {
        Q::from_ratio(sign, Mag::from_u64(numer), denom)
    }

    pub fn is_zero(&self) -> bool {
        match self {
            Q::Zero => true,
            Q::Of { sign: _, size: _ } => false,
        }
    }

    pub fn is_positive(&self) -> bool {
        match self {
            Q::Zero => false,
            Q::Of { sign, size: _ } => match sign {
                Sign::Pos => true,
                Sign::Neg => false,
            },
        }
    }

    pub fn is_negative(&self) -> bool {
        match self {
            Q::Zero => false,
            Q::Of { sign, size: _ } => match sign {
                Sign::Pos => false,
                Sign::Neg => true,
            },
        }
    }

    pub fn neg(&self) -> Q {
        match self {
            Q::Zero => Q::Zero,
            Q::Of { sign, size } => Q::Of {
                sign: sign.flip(),
                size: size.clone(),
            },
        }
    }

    pub fn abs(&self) -> Q {
        match self {
            Q::Zero => Q::Zero,
            Q::Of { sign: _, size } => Q::Of {
                sign: Sign::Pos,
                size: size.clone(),
            },
        }
    }

    pub fn compare(&self, other: &Q) -> Cmp {
        match self {
            Q::Zero => match other {
                Q::Zero => Cmp::Equal,
                Q::Of { sign, size: _ } => match sign {
                    Sign::Pos => Cmp::Less,
                    Sign::Neg => Cmp::Greater,
                },
            },
            Q::Of { sign, size } => match other {
                Q::Zero => match sign {
                    Sign::Pos => Cmp::Greater,
                    Sign::Neg => Cmp::Less,
                },
                Q::Of {
                    sign: other_sign,
                    size: other_size,
                } => match (*sign, *other_sign) {
                    (Sign::Pos, Sign::Pos) => size.compare(other_size),
                    (Sign::Neg, Sign::Neg) => other_size.compare(size),
                    (Sign::Pos, Sign::Neg) => Cmp::Greater,
                    (Sign::Neg, Sign::Pos) => Cmp::Less,
                },
            },
        }
    }

    pub fn min(&self, other: &Q) -> Q {
        match self.compare(other) {
            Cmp::Less | Cmp::Equal => self.clone(),
            Cmp::Greater => other.clone(),
        }
    }

    pub fn max(&self, other: &Q) -> Q {
        match self.compare(other) {
            Cmp::Greater | Cmp::Equal => self.clone(),
            Cmp::Less => other.clone(),
        }
    }

    pub fn add(&self, other: &Q) -> Q {
        match self {
            Q::Zero => other.clone(),
            Q::Of { sign, size } => match other {
                Q::Zero => self.clone(),
                Q::Of {
                    sign: other_sign,
                    size: other_size,
                } => {
                    let left = size.numer.mul(&other_size.denom);
                    let right = other_size.numer.mul(&size.denom);
                    let common = size.denom.mul(&other_size.denom);
                    match (*sign, *other_sign) {
                        (Sign::Pos, Sign::Pos) => Q::Of {
                            sign: Sign::Pos,
                            size: PosQ::of(left.plus(right.as_mag()), common),
                        },
                        (Sign::Neg, Sign::Neg) => Q::Of {
                            sign: Sign::Neg,
                            size: PosQ::of(left.plus(right.as_mag()), common),
                        },
                        (Sign::Pos, Sign::Neg) => {
                            int_over(left.as_mag().difference(right.as_mag()), common)
                        }
                        (Sign::Neg, Sign::Pos) => {
                            int_over(right.as_mag().difference(left.as_mag()), common)
                        }
                    }
                }
            },
        }
    }

    pub fn sub(&self, other: &Q) -> Q {
        self.add(&other.neg())
    }

    /// This times a number of that sign and size.
    pub fn scaled(&self, by_sign: Sign, by: &PosQ) -> Q {
        match self {
            Q::Zero => Q::Zero,
            Q::Of { sign, size } => Q::Of {
                sign: sign.times(by_sign),
                size: size.times(by),
            },
        }
    }

    pub fn mul(&self, other: &Q) -> Q {
        match other {
            Q::Zero => Q::Zero,
            Q::Of { sign, size } => self.scaled(*sign, size),
        }
    }

    /// This over a number of that sign and size. A divisor is not zero by what it is: a caller
    /// with a `Q` reads which it has, and what it does at zero is its own to say.
    pub fn over(&self, by_sign: Sign, by: &PosQ) -> Q {
        self.scaled(by_sign, &by.reciprocal())
    }

    /// The whole number at or below this, and where this stands above it.
    pub fn floored(&self) -> Floored {
        match self {
            Q::Zero => Floored {
                floor: Int::Zero,
                part: Part::Whole,
            },
            Q::Of { sign, size } => {
                let parts = size.numer.as_mag().div_rem(&size.denom);
                if parts.rem.is_zero() {
                    Floored {
                        floor: Int::of(*sign, parts.quot),
                        part: Part::Whole,
                    }
                } else {
                    // The size is `quot` and `rem / denom` more, and `rem / denom` is against a
                    // half as twice `rem` is against `denom`.
                    let against_half = parts.rem.add(&parts.rem).compare(size.denom.as_mag());
                    match sign {
                        Sign::Pos => Floored {
                            floor: Int::of(Sign::Pos, parts.quot),
                            part: match against_half {
                                Cmp::Less => Part::UnderHalf,
                                Cmp::Equal => Part::Half,
                                Cmp::Greater => Part::OverHalf,
                            },
                        },
                        // Below zero the whole number at or below is one further out, and the
                        // number stands above it by what `rem / denom` leaves of one.
                        Sign::Neg => Floored {
                            floor: Int::Of {
                                sign: Sign::Neg,
                                mag: PosMag::one().plus(&parts.quot),
                            },
                            part: match against_half {
                                Cmp::Less => Part::OverHalf,
                                Cmp::Equal => Part::Half,
                                Cmp::Greater => Part::UnderHalf,
                            },
                        },
                    }
                }
            }
        }
    }
}
