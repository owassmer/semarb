//! Exact checked reduced rational numbers (`i128` numerator, positive `u128` denominator).
//!
//! Zero floating-point drift and zero saturating arithmetic: every operation reduces by `gcd`
//! and returns `Err(DatasetError::Arithmetic(..))` on zero denominator or integer overflow.

use std::cmp::Ordering;
use std::fmt;

use crate::DatasetError;

/// An exact rational number `num / den` stored in lowest terms with `den > 0`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExactRat {
    num: i128,
    den: u128,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

impl ExactRat {
    pub const ZERO: ExactRat = ExactRat { num: 0, den: 1 };
    pub const ONE: ExactRat = ExactRat { num: 1, den: 1 };

    /// Construct a reduced rational `num / den`, refusing `den == 0` or `i128::MIN` sign flip.
    pub fn new(num: i128, den: i128) -> Result<Self, DatasetError> {
        if den == 0 {
            return Err(DatasetError::Arithmetic("zero denominator"));
        }
        let (signed_num, abs_den) = if den < 0 {
            let neg_num = num
                .checked_neg()
                .ok_or(DatasetError::Arithmetic("numerator negation overflow"))?;
            (neg_num, den.unsigned_abs())
        } else {
            (num, den.unsigned_abs())
        };
        Self::from_i128_u128(signed_num, abs_den)
    }

    /// Construct a reduced rational `num / den` with positive `u128` denominator.
    pub fn from_i128_u128(num: i128, den: u128) -> Result<Self, DatasetError> {
        if den == 0 {
            return Err(DatasetError::Arithmetic("zero denominator"));
        }
        if num == 0 {
            return Ok(Self::ZERO);
        }
        let g = gcd_u128(num.unsigned_abs(), den);
        let red_den = den / g;
        let red_abs_num = num.unsigned_abs() / g;
        let red_num = if num < 0 {
            let pos = i128::try_from(red_abs_num)
                .map_err(|_| DatasetError::Arithmetic("reduced numerator overflow"))?;
            pos.checked_neg().ok_or(DatasetError::Arithmetic(
                "reduced numerator negation overflow",
            ))?
        } else {
            i128::try_from(red_abs_num)
                .map_err(|_| DatasetError::Arithmetic("reduced numerator overflow"))?
        };
        Ok(ExactRat {
            num: red_num,
            den: red_den,
        })
    }

    pub fn from_int(value: i128) -> Self {
        ExactRat { num: value, den: 1 }
    }

    pub fn from_u64(value: u64) -> Self {
        ExactRat {
            num: i128::from(value),
            den: 1,
        }
    }

    pub fn num(self) -> i128 {
        self.num
    }

    pub fn den(self) -> u128 {
        self.den
    }

    pub fn is_zero(self) -> bool {
        self.num == 0
    }

    pub fn is_negative(self) -> bool {
        self.num < 0
    }

    pub fn checked_neg(self) -> Result<Self, DatasetError> {
        let num = self
            .num
            .checked_neg()
            .ok_or(DatasetError::Arithmetic("rational negation overflow"))?;
        Ok(ExactRat { num, den: self.den })
    }

    pub fn checked_add(self, rhs: Self) -> Result<Self, DatasetError> {
        // Reduce via gcd(den1, den2) before cross-multiplying to minimize intermediate magnitude.
        let g = gcd_u128(self.den, rhs.den);
        let lhs_scale = i128::try_from(rhs.den / g)
            .map_err(|_| DatasetError::Arithmetic("denominator scale overflow in add"))?;
        let rhs_scale = i128::try_from(self.den / g)
            .map_err(|_| DatasetError::Arithmetic("denominator scale overflow in add"))?;
        let t1 = self
            .num
            .checked_mul(lhs_scale)
            .ok_or(DatasetError::Arithmetic(
                "numerator multiply overflow in add",
            ))?;
        let t2 = rhs
            .num
            .checked_mul(rhs_scale)
            .ok_or(DatasetError::Arithmetic(
                "numerator multiply overflow in add",
            ))?;
        let num = t1
            .checked_add(t2)
            .ok_or(DatasetError::Arithmetic("numerator sum overflow in add"))?;
        let den = (self.den / g)
            .checked_mul(rhs.den)
            .ok_or(DatasetError::Arithmetic("denominator overflow in add"))?;
        Self::from_i128_u128(num, den)
    }

    pub fn checked_sub(self, rhs: Self) -> Result<Self, DatasetError> {
        self.checked_add(rhs.checked_neg()?)
    }

    pub fn checked_mul(self, rhs: Self) -> Result<Self, DatasetError> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        // Cross-cancel gcds before multiplying.
        let g1 = gcd_u128(self.num.unsigned_abs(), rhs.den);
        let g2 = gcd_u128(rhs.num.unsigned_abs(), self.den);
        let n1 =
            self.num / i128::try_from(g1).map_err(|_| DatasetError::Arithmetic("gcd overflow"))?;
        let n2 =
            rhs.num / i128::try_from(g2).map_err(|_| DatasetError::Arithmetic("gcd overflow"))?;
        let d1 = self.den / g2;
        let d2 = rhs.den / g1;
        let num = n1
            .checked_mul(n2)
            .ok_or(DatasetError::Arithmetic("numerator overflow in mul"))?;
        let den = d1
            .checked_mul(d2)
            .ok_or(DatasetError::Arithmetic("denominator overflow in mul"))?;
        Self::from_i128_u128(num, den)
    }

    pub fn checked_div(self, rhs: Self) -> Result<Self, DatasetError> {
        if rhs.num == 0 {
            return Err(DatasetError::Arithmetic("division by zero"));
        }
        let inv_num = i128::try_from(rhs.den)
            .map_err(|_| DatasetError::Arithmetic("reciprocal numerator overflow"))?;
        let inv = if rhs.num < 0 {
            let neg = inv_num
                .checked_neg()
                .ok_or(DatasetError::Arithmetic("reciprocal negation overflow"))?;
            Self::from_i128_u128(neg, rhs.num.unsigned_abs())?
        } else {
            Self::from_i128_u128(inv_num, rhs.num.unsigned_abs())?
        };
        self.checked_mul(inv)
    }

    pub fn checked_cmp(self, rhs: Self) -> Result<Ordering, DatasetError> {
        let diff = self.checked_sub(rhs)?;
        Ok(diff.num.cmp(&0))
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> Ordering {
        // Exact comparison without overflow using 256-bit cross-product via (hi, lo) u128 limbs.
        match (self.num.cmp(&0), other.num.cmp(&0)) {
            (Ordering::Less, Ordering::Equal | Ordering::Greater) => return Ordering::Less,
            (Ordering::Equal | Ordering::Greater, Ordering::Less) => return Ordering::Greater,
            (Ordering::Equal, Ordering::Equal) => return Ordering::Equal,
            (Ordering::Equal, Ordering::Greater) => return Ordering::Less,
            (Ordering::Greater, Ordering::Equal) => return Ordering::Greater,
            (Ordering::Less, Ordering::Less) | (Ordering::Greater, Ordering::Greater) => {}
        }
        let lhs = mul_u128_wide(self.num.unsigned_abs(), other.den);
        let rhs = mul_u128_wide(other.num.unsigned_abs(), self.den);
        if self.num < 0 {
            rhs.cmp(&lhs)
        } else {
            lhs.cmp(&rhs)
        }
    }
}

impl PartialOrd for ExactRat {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Exact 256-bit unsigned product `(hi, lo)` of two `u128` values using zero `as` casts.
fn mul_u128_wide(a: u128, b: u128) -> (u128, u128) {
    let mask = u128::from(u64::MAX);
    let a_lo = a & mask;
    let a_hi = a >> 64;
    let b_lo = b & mask;
    let b_hi = b >> 64;

    let p0 = a_lo * b_lo;
    let p1 = a_lo * b_hi;
    let p2 = a_hi * b_lo;
    let p3 = a_hi * b_hi;

    let mid = (p0 >> 64) + (p1 & mask) + (p2 & mask);
    let lo = (p0 & mask) | (mid << 64);
    let hi = p3 + (p1 >> 64) + (p2 >> 64) + (mid >> 64);
    (hi, lo)
}

impl fmt::Display for ExactRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

impl fmt::Debug for ExactRat {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
}
