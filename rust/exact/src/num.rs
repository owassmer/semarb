//! Exact total arithmetic: sign-and-magnitude rationals over unsigned words with growable wide
//! promotion (`Plan §1.4`, `§3.1`, `World/Amount.lean`).
//!
//! Design invariants:
//! - `#![no_std]` + `alloc::vec::Vec` only; zero `unsafe`, zero `?`, zero `as`, zero floats,
//!   zero signed arithmetic, zero wrapping/saturating ops, zero default arms.
//! - Every natural number `n ∈ ℕ` has one canonical `Mag` representation:
//!   - `Small { value }` for `n < 2^64`;
//!   - `Wide { limbs }` (little-endian base `2^64`) with `limbs.len() >= 2` and top limb `!= 0`.
//! - Every rational `q ∈ ℚ` has one canonical `Q` representation:
//!   - `den.mag > 0` (`PosMag`);
//!   - if `num == 0`, then `sign == Sign::NonNeg` and `den == 1`;
//!   - `gcd(num, den) == 1`.

use alloc::vec::Vec;

/// Three-way total ordering enum (local positive MECE type).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Cmp {
    Less,
    Equal,
    Greater,
}

/// Sign of a rational number (`0` is always `Sign::NonNeg`).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Sign {
    NonNeg,
    Neg,
}

impl Sign {
    pub fn flip(self) -> Sign {
        match self {
            Sign::NonNeg => Sign::Neg,
            Sign::Neg => Sign::NonNeg,
        }
    }

    pub fn combine(self, other: Sign) -> Sign {
        match (self, other) {
            (Sign::NonNeg, Sign::NonNeg) => Sign::NonNeg,
            (Sign::Neg, Sign::Neg) => Sign::NonNeg,
            (Sign::NonNeg, Sign::Neg) => Sign::Neg,
            (Sign::Neg, Sign::NonNeg) => Sign::Neg,
        }
    }
}

/// Exact low and high `u64` words of a `u128`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct U128Parts {
    pub lo: u64,
    pub hi: u64,
}

/// Split a `u128` into `(lo, hi)` without `as` casts.
pub fn split_u128(x: u128) -> U128Parts {
    let b = x.to_le_bytes();
    let lo = u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]);
    let hi = u64::from_le_bytes([b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15]]);
    U128Parts { lo, hi }
}

/// Join `(lo, hi)` into `lo + hi * 2^64` without `as` casts.
pub fn join_u128(lo: u64, hi: u64) -> u128 {
    let lb = lo.to_le_bytes();
    let hb = hi.to_le_bytes();
    u128::from_le_bytes([
        lb[0], lb[1], lb[2], lb[3], lb[4], lb[5], lb[6], lb[7], hb[0], hb[1], hb[2], hb[3],
        hb[4], hb[5], hb[6], hb[7],
    ])
}

/// Arbitrary-precision unsigned natural number with a zero-allocation `Small` fast path and a
/// canonical little-endian base-`2^64` `Wide` path.
#[derive(Clone, PartialEq, Eq)]
pub enum Mag {
    Small { value: u64 },
    Wide { limbs: Vec<u64> },
}

/// Quotient and remainder of unsigned division.
#[derive(Clone, PartialEq, Eq)]
pub struct DivRem {
    pub quot: Mag,
    pub rem: Mag,
}

/// Signed difference `(sign, |a - b|)` of two unsigned magnitudes.
#[derive(Clone, PartialEq, Eq)]
pub struct SignedDiff {
    pub sign: Sign,
    pub mag: Mag,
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
            let pair = [parts.lo, parts.hi];
            let mut limbs: Vec<u64> = Vec::new();
            let mut k: usize = 0;
            while k < 2 {
                limbs.push(pair[k]);
                k += 1;
            }
            Mag::Wide { limbs }
        }
    }

    /// Normalize little-endian limbs into canonical `Mag` (trimming high zero limbs).
    pub fn from_limbs(limbs: Vec<u64>) -> Mag {
        let mut trimmed_len = limbs.len();
        while trimmed_len > 0 {
            if limbs[trimmed_len - 1] == 0 {
                trimmed_len -= 1;
            } else {
                break;
            }
        }
        if trimmed_len == 0 {
            Mag::Small { value: 0 }
        } else if trimmed_len == 1 {
            Mag::Small { value: limbs[0] }
        } else if trimmed_len == limbs.len() {
            Mag::Wide { limbs }
        } else {
            let mut out: Vec<u64> = Vec::new();
            let mut i: usize = 0;
            while i < trimmed_len {
                out.push(limbs[i]);
                i += 1;
            }
            Mag::Wide { limbs: out }
        }
    }

    pub fn is_zero(&self) -> bool {
        match self {
            Mag::Small { value } => *value == 0,
            Mag::Wide { limbs } => limbs.is_empty(),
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
            Mag::Wide { limbs } => {
                if limbs.is_empty() {
                    true
                } else {
                    (limbs[0] & 1) == 0
                }
            }
        }
    }

    pub fn limb_len(&self) -> usize {
        match self {
            Mag::Small { value } => {
                if *value == 0 {
                    0
                } else {
                    1
                }
            }
            Mag::Wide { limbs } => limbs.len(),
        }
    }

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
                if index < limbs.len() {
                    limbs[index]
                } else {
                    0
                }
            }
        }
    }

    /// Total ordering on canonical `Mag`.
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
                if a.len() < b.len() {
                    return Cmp::Less;
                }
                if a.len() > b.len() {
                    return Cmp::Greater;
                }
                let mut idx = a.len();
                while idx > 0 {
                    idx -= 1;
                    if a[idx] < b[idx] {
                        return Cmp::Less;
                    }
                    if a[idx] > b[idx] {
                        return Cmp::Greater;
                    }
                }
                Cmp::Equal
            }
        }
    }

    /// Exact unsigned addition with automatic promotion from `Small` to `Wide`.
    pub fn add(&self, other: &Mag) -> Mag {
        match (self, other) {
            (Mag::Small { value: a }, Mag::Small { value: b }) => {
                match a.checked_add(*b) {
                    Some(sum) => Mag::Small { value: sum },
                    None => {
                        let wide = u128::from(*a) + u128::from(*b);
                        Mag::from_u128(wide)
                    }
                }
            }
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
                    let parts = split_u128(carry);
                    out.push(parts.lo);
                }
                Mag::from_limbs(out)
            }
        }
    }

    /// Exact subtraction assuming `self >= other`; returns `0` if `self < other` (total).
    pub fn sub_ge(&self, other: &Mag) -> Mag {
        match self.compare(other) {
            Cmp::Less | Cmp::Equal => Mag::zero(),
            Cmp::Greater => match (self, other) {
                (Mag::Small { value: a }, Mag::Small { value: b }) => Mag::Small { value: *a - *b },
                (Mag::Small { value: _ }, Mag::Wide { limbs: _ }) => Mag::zero(),
                (Mag::Wide { limbs: _ }, Mag::Small { value: _ })
                | (Mag::Wide { limbs: _ }, Mag::Wide { limbs: _ }) => {
                    let len = self.limb_len();
                    let mut out: Vec<u64> = Vec::new();
                    let mut borrow: u128 = 0;
                    let mut i: usize = 0;
                    while i < len {
                        let a_i = u128::from(self.limb_at(i));
                        let b_i = u128::from(other.limb_at(i)) + borrow;
                        if a_i >= b_i {
                            let parts = split_u128(a_i - b_i);
                            out.push(parts.lo);
                            borrow = 0;
                        } else {
                            let base: u128 = join_u128(0, 1);
                            let diff = (base + a_i) - b_i;
                            let parts = split_u128(diff);
                            out.push(parts.lo);
                            borrow = 1;
                        }
                        i += 1;
                    }
                    Mag::from_limbs(out)
                }
            },
        }
    }

    /// Exact total signed difference `self - other`.
    pub fn sub_signed(&self, other: &Mag) -> SignedDiff {
        match self.compare(other) {
            Cmp::Equal => SignedDiff {
                sign: Sign::NonNeg,
                mag: Mag::zero(),
            },
            Cmp::Greater => SignedDiff {
                sign: Sign::NonNeg,
                mag: self.sub_ge(other),
            },
            Cmp::Less => SignedDiff {
                sign: Sign::Neg,
                mag: other.sub_ge(self),
            },
        }
    }

    /// Exact unsigned multiplication with `u128` fast path and schoolbook `Wide` promotion.
    pub fn mul(&self, other: &Mag) -> Mag {
        if self.is_zero() || other.is_zero() {
            return Mag::zero();
        }
        match (self, other) {
            (Mag::Small { value: a }, Mag::Small { value: b }) => {
                let prod = u128::from(*a) * u128::from(*b);
                Mag::from_u128(prod)
            }
            (Mag::Small { value: _ }, Mag::Wide { limbs: _ })
            | (Mag::Wide { limbs: _ }, Mag::Small { value: _ })
            | (Mag::Wide { limbs: _ }, Mag::Wide { limbs: _ }) => {
                let len_a = self.limb_len();
                let len_b = other.limb_len();
                let total_len = len_a + len_b;
                let mut out: Vec<u64> = Vec::new();
                let mut z: usize = 0;
                while z < total_len {
                    out.push(0);
                    z += 1;
                }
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
                    let parts = split_u128(carry);
                    out[i + len_b] = parts.lo;
                    i += 1;
                }
                Mag::from_limbs(out)
            }
        }
    }

    /// Multiply by `2` and add `bit` (`0` or `1`).
    fn shl1_add_bit(&self, bit: u64) -> Mag {
        if self.is_zero() {
            return Mag::Small { value: bit };
        }
        let len = self.limb_len();
        let mut out: Vec<u64> = Vec::new();
        let mut carry: u64 = bit;
        let mut i: usize = 0;
        while i < len {
            let limb = self.limb_at(i);
            let shifted = u128::from(limb) * 2 + u128::from(carry);
            let parts = split_u128(shifted);
            out.push(parts.lo);
            carry = parts.hi;
            i += 1;
        }
        if carry > 0 {
            out.push(carry);
        }
        Mag::from_limbs(out)
    }

    /// Exact unsigned Euclidean division `(quot, rem)`.
    /// Total: returns `(0, 0)` when `divisor == 0`; callers using `PosMag` guarantee `divisor > 0`.
    pub fn div_rem(&self, divisor: &Mag) -> DivRem {
        if divisor.is_zero() {
            return DivRem {
                quot: Mag::zero(),
                rem: Mag::zero(),
            };
        }
        match self.compare(divisor) {
            Cmp::Less => {
                return DivRem {
                    quot: Mag::zero(),
                    rem: self.clone(),
                };
            }
            Cmp::Equal => {
                return DivRem {
                    quot: Mag::one(),
                    rem: Mag::zero(),
                };
            }
            Cmp::Greater => {}
        }
        match (self, divisor) {
            (Mag::Small { value: a }, Mag::Small { value: b }) => DivRem {
                quot: Mag::Small { value: *a / *b },
                rem: Mag::Small { value: *a % *b },
            },
            (Mag::Wide { limbs }, Mag::Small { value: d }) => {
                let d128 = u128::from(*d);
                let len = limbs.len();
                let mut q_limbs: Vec<u64> = Vec::new();
                let mut z: usize = 0;
                while z < len {
                    q_limbs.push(0);
                    z += 1;
                }
                let mut rem: u64 = 0;
                let mut idx = len;
                while idx > 0 {
                    idx -= 1;
                    let cur = join_u128(limbs[idx], rem);
                    let q_val = cur / d128;
                    let r_val = cur % d128;
                    q_limbs[idx] = split_u128(q_val).lo;
                    rem = split_u128(r_val).lo;
                }
                DivRem {
                    quot: Mag::from_limbs(q_limbs),
                    rem: Mag::Small { value: rem },
                }
            }
            (Mag::Small { value: _ }, Mag::Wide { limbs: _ }) => DivRem {
                quot: Mag::zero(),
                rem: self.clone(),
            },
            (Mag::Wide { limbs }, Mag::Wide { limbs: _ }) => {
                let len = limbs.len();
                let mut q_limbs: Vec<u64> = Vec::new();
                let mut z: usize = 0;
                while z < len {
                    q_limbs.push(0);
                    z += 1;
                }
                let mut rem = Mag::zero();
                let mut limb_idx = len;
                while limb_idx > 0 {
                    limb_idx -= 1;
                    let word = limbs[limb_idx];
                    let mut bit_idx: u32 = 64;
                    let mut q_word: u64 = 0;
                    while bit_idx > 0 {
                        bit_idx -= 1;
                        let bit = (word >> bit_idx) & 1;
                        rem = rem.shl1_add_bit(bit);
                        match rem.compare(divisor) {
                            Cmp::Greater | Cmp::Equal => {
                                rem = rem.sub_ge(divisor);
                                q_word |= 1u64 << bit_idx;
                            }
                            Cmp::Less => {}
                        }
                    }
                    q_limbs[limb_idx] = q_word;
                }
                DivRem {
                    quot: Mag::from_limbs(q_limbs),
                    rem,
                }
            }
        }
    }

    /// Exact Euclidean greatest common divisor.
    pub fn gcd(&self, other: &Mag) -> Mag {
        let mut a = self.clone();
        let mut b = other.clone();
        while !b.is_zero() {
            match (&a, &b) {
                (Mag::Small { value: mut x }, Mag::Small { value: mut y }) => {
                    while y != 0 {
                        let r = x % y;
                        x = y;
                        y = r;
                    }
                    return Mag::Small { value: x };
                }
                (Mag::Small { value: _ }, Mag::Wide { limbs: _ })
                | (Mag::Wide { limbs: _ }, Mag::Small { value: _ })
                | (Mag::Wide { limbs: _ }, Mag::Wide { limbs: _ }) => {
                    let dr = a.div_rem(&b);
                    a = b;
                    b = dr.rem;
                }
            }
        }
        a
    }
}

/// A strictly positive unsigned natural number (`value >= 1`), guaranteed by construction.
#[derive(Clone, PartialEq, Eq)]
pub struct PosMag {
    mag: Mag,
}

impl PosMag {
    pub fn one() -> PosMag {
        PosMag { mag: Mag::one() }
    }

    /// Construct from a `u64`, returning `None` iff `value == 0`.
    pub fn from_u64(value: u64) -> Option<PosMag> {
        if value == 0 {
            None
        } else {
            Some(PosMag {
                mag: Mag::from_u64(value),
            })
        }
    }

    /// Construct from a `Mag`, returning `None` iff `mag == 0`.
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

    pub fn mul(&self, other: &PosMag) -> PosMag {
        PosMag {
            mag: self.mag.mul(&other.mag),
        }
    }
}

/// Exact canonical rational `Q = sign * num / den` with `den > 0`, `gcd(num, den) = 1`, and
/// `num == 0 ==> sign == Sign::NonNeg && den == 1`.
#[derive(Clone, PartialEq, Eq)]
pub struct Q {
    sign: Sign,
    numer: Mag,
    denom: PosMag,
}

/// Signed integer step (`sign * mag`, with `0` always `Sign::NonNeg`) produced by rounding.
#[derive(Clone, PartialEq, Eq)]
pub struct SignedInt {
    pub sign: Sign,
    pub mag: Mag,
}

impl SignedInt {
    pub fn zero() -> SignedInt {
        SignedInt {
            sign: Sign::NonNeg,
            mag: Mag::zero(),
        }
    }

    pub fn is_even(&self) -> bool {
        self.mag.is_even()
    }

    pub fn add_one(&self) -> SignedInt {
        match self.sign {
            Sign::NonNeg => SignedInt {
                sign: Sign::NonNeg,
                mag: self.mag.add(&Mag::one()),
            },
            Sign::Neg => {
                if self.mag.is_one() {
                    SignedInt::zero()
                } else {
                    SignedInt {
                        sign: Sign::Neg,
                        mag: self.mag.sub_ge(&Mag::one()),
                    }
                }
            }
        }
    }

    pub fn to_q(&self) -> Q {
        Q {
            sign: if self.mag.is_zero() {
                Sign::NonNeg
            } else {
                self.sign
            },
            numer: self.mag.clone(),
            denom: PosMag::one(),
        }
    }
}

/// Floor decomposition `x = floor + rem / den` with `0 <= rem < den`.
#[derive(Clone, PartialEq, Eq)]
pub struct FloorDecomp {
    pub floor: SignedInt,
    pub rem: Mag,
    pub den: PosMag,
}

impl Q {
    pub fn zero() -> Q {
        Q {
            sign: Sign::NonNeg,
            numer: Mag::zero(),
            denom: PosMag::one(),
        }
    }

    pub fn one() -> Q {
        Q {
            sign: Sign::NonNeg,
            numer: Mag::one(),
            denom: PosMag::one(),
        }
    }

    pub fn from_u64(value: u64) -> Q {
        Q {
            sign: Sign::NonNeg,
            numer: Mag::from_u64(value),
            denom: PosMag::one(),
        }
    }

    /// Construct a canonical reduced rational from `(sign, numer, denom)`. Total.
    pub fn from_ratio(sign: Sign, numer: Mag, denom: PosMag) -> Q {
        if numer.is_zero() {
            return Q::zero();
        }
        let g = numer.gcd(denom.as_mag());
        if g.is_one() || g.is_zero() {
            Q { sign, numer, denom }
        } else {
            let red_num = numer.div_rem(&g).quot;
            let red_den = denom.as_mag().div_rem(&g).quot;
            let pos_den = match PosMag::from_mag(red_den) {
                Some(d) => d,
                None => PosMag::one(),
            };
            Q {
                sign,
                numer: red_num,
                denom: pos_den,
            }
        }
    }

    /// Convenience constructor for positive integer fractions `numer / denom` (`denom > 0`).
    pub fn from_u64_ratio(sign: Sign, numer: u64, denom: PosMag) -> Q {
        Q::from_ratio(sign, Mag::from_u64(numer), denom)
    }

    pub fn sign(&self) -> Sign {
        self.sign
    }

    pub fn num(&self) -> &Mag {
        &self.numer
    }

    pub fn den(&self) -> &PosMag {
        &self.denom
    }

    pub fn is_zero(&self) -> bool {
        self.numer.is_zero()
    }

    pub fn is_positive(&self) -> bool {
        match self.sign {
            Sign::NonNeg => !self.numer.is_zero(),
            Sign::Neg => false,
        }
    }

    pub fn is_negative(&self) -> bool {
        match self.sign {
            Sign::NonNeg => false,
            Sign::Neg => !self.numer.is_zero(),
        }
    }

    pub fn neg(&self) -> Q {
        if self.numer.is_zero() {
            Q::zero()
        } else {
            Q {
                sign: self.sign.flip(),
                numer: self.numer.clone(),
                denom: self.denom.clone(),
            }
        }
    }

    pub fn abs(&self) -> Q {
        Q {
            sign: Sign::NonNeg,
            numer: self.numer.clone(),
            denom: self.denom.clone(),
        }
    }

    /// Total ordering on `Q` via exact cross-multiplication over `Mag`.
    pub fn compare(&self, other: &Q) -> Cmp {
        match (self.sign, other.sign) {
            (Sign::Neg, Sign::NonNeg) => Cmp::Less,
            (Sign::NonNeg, Sign::Neg) => Cmp::Greater,
            (Sign::NonNeg, Sign::NonNeg) => {
                let lhs = self.numer.mul(other.denom.as_mag());
                let rhs = other.numer.mul(self.denom.as_mag());
                lhs.compare(&rhs)
            }
            (Sign::Neg, Sign::Neg) => {
                let lhs = self.numer.mul(other.denom.as_mag());
                let rhs = other.numer.mul(self.denom.as_mag());
                rhs.compare(&lhs)
            }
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

    /// Exact total addition `self + other`.
    pub fn add(&self, other: &Q) -> Q {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        let lhs = self.numer.mul(other.denom.as_mag());
        let rhs = other.numer.mul(self.denom.as_mag());
        let common_den = self.denom.mul(&other.denom);
        match (self.sign, other.sign) {
            (Sign::NonNeg, Sign::NonNeg) => Q::from_ratio(Sign::NonNeg, lhs.add(&rhs), common_den),
            (Sign::Neg, Sign::Neg) => Q::from_ratio(Sign::Neg, lhs.add(&rhs), common_den),
            (Sign::NonNeg, Sign::Neg) => {
                let diff = lhs.sub_signed(&rhs);
                Q::from_ratio(diff.sign, diff.mag, common_den)
            }
            (Sign::Neg, Sign::NonNeg) => {
                let diff = rhs.sub_signed(&lhs);
                Q::from_ratio(diff.sign, diff.mag, common_den)
            }
        }
    }

    /// Exact total subtraction `self - other`.
    pub fn sub(&self, other: &Q) -> Q {
        self.add(&other.neg())
    }

    /// Exact total multiplication `self * other`.
    pub fn mul(&self, other: &Q) -> Q {
        if self.is_zero() || other.is_zero() {
            return Q::zero();
        }
        let sign = self.sign.combine(other.sign);
        let numer = self.numer.mul(&other.numer);
        let denom = self.denom.mul(&other.denom);
        Q::from_ratio(sign, numer, denom)
    }

    /// Exact total division matching `World/Amount.lean`'s `divOr`: returns `on_zero` when
    /// `divisor == 0`, otherwise exact `self / divisor`.
    pub fn div_or(&self, divisor: &Q, on_zero: &Q) -> Q {
        match PosMag::from_mag(divisor.numer.clone()) {
            None => on_zero.clone(),
            Some(div_num_pos) => {
                if self.is_zero() {
                    return Q::zero();
                }
                let sign = self.sign.combine(divisor.sign);
                let numer = self.numer.mul(divisor.denom.as_mag());
                let denom = self.denom.mul(&div_num_pos);
                Q::from_ratio(sign, numer, denom)
            }
        }
    }

    /// Exact floor decomposition `self = floor + rem / den` with `0 <= rem < den`.
    pub fn floor_decomp(&self) -> FloorDecomp {
        let dr = self.numer.div_rem(self.denom.as_mag());
        match self.sign {
            Sign::NonNeg => FloorDecomp {
                floor: SignedInt {
                    sign: Sign::NonNeg,
                    mag: dr.quot,
                },
                rem: dr.rem,
                den: self.denom.clone(),
            },
            Sign::Neg => {
                if dr.rem.is_zero() {
                    FloorDecomp {
                        floor: SignedInt {
                            sign: if dr.quot.is_zero() {
                                Sign::NonNeg
                            } else {
                                Sign::Neg
                            },
                            mag: dr.quot,
                        },
                        rem: Mag::zero(),
                        den: self.denom.clone(),
                    }
                } else {
                    FloorDecomp {
                        floor: SignedInt {
                            sign: Sign::Neg,
                            mag: dr.quot.add(&Mag::one()),
                        },
                        rem: self.denom.as_mag().sub_ge(&dr.rem),
                        den: self.denom.clone(),
                    }
                }
            }
        }
    }
}
