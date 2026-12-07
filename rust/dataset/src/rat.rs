//! Exact checked reduced rational numbers (`i128` numerator, positive `u128` denominator).
//!
//! Zero floating-point drift, zero saturating arithmetic, and **zero spurious intermediate
//! overflow**: additions, subtractions, multiplications, and divisions compute exact 256-bit
//! intermediates, reduce by exact 256-bit GCD *before* narrowing back to `(i128, u128)`, and
//! fail ONLY when the reduced rational itself exceeds `(i128, u128)` bounds (or denominator is 0).

use std::cmp::Ordering;
use std::fmt;

use crate::DatasetError;

/// An exact rational number `num / den` stored in lowest terms with `den > 0`.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ExactRat {
    num: i128,
    den: u128,
}

// --- Exact 256-bit unsigned arithmetic `(hi, lo)` (zero unsafe, zero `as` casts) ------------------

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
struct U256 {
    hi: u128,
    lo: u128,
}

impl U256 {
    const ZERO: U256 = U256 { hi: 0, lo: 0 };

    fn from_u128(v: u128) -> Self {
        U256 { hi: 0, lo: v }
    }

    fn is_zero(self) -> bool {
        self.hi == 0 && self.lo == 0
    }

    fn to_u128(self) -> Option<u128> {
        if self.hi == 0 {
            Some(self.lo)
        } else {
            None
        }
    }

    fn checked_add(self, rhs: Self) -> Option<Self> {
        let (lo, carry) = self.lo.overflowing_add(rhs.lo);
        let hi = self.hi.checked_add(rhs.hi)?;
        let hi = if carry { hi.checked_add(1)? } else { hi };
        Some(U256 { hi, lo })
    }

    /// Exact `self - rhs` assuming `self >= rhs`.
    fn sub_ge(self, rhs: Self) -> Self {
        let (lo, borrow) = self.lo.overflowing_sub(rhs.lo);
        let hi = self.hi - rhs.hi - if borrow { 1 } else { 0 };
        U256 { hi, lo }
    }

    /// Exact 128×128 → 256 unsigned product.
    fn mul_u128(a: u128, b: u128) -> Self {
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
        U256 { hi, lo }
    }

    fn shl1(self) -> Self {
        let carry = self.lo >> 127;
        U256 {
            hi: (self.hi << 1) | carry,
            lo: self.lo << 1,
        }
    }

    fn shr1(self) -> Self {
        let carry = self.hi << 127;
        U256 {
            hi: self.hi >> 1,
            lo: (self.lo >> 1) | carry,
        }
    }

    fn is_even(self) -> bool {
        (self.lo & 1) == 0
    }

    /// Exact binary Euclidean GCD on 256-bit unsigned integers.
    fn gcd(mut a: Self, mut b: Self) -> Self {
        if a.is_zero() {
            return b;
        }
        if b.is_zero() {
            return a;
        }
        let mut shift = 0u32;
        while a.is_even() && b.is_even() {
            a = a.shr1();
            b = b.shr1();
            shift += 1;
        }
        while a.is_even() {
            a = a.shr1();
        }
        loop {
            while b.is_even() {
                b = b.shr1();
            }
            if a > b {
                std::mem::swap(&mut a, &mut b);
            }
            b = b.sub_ge(a);
            if b.is_zero() {
                break;
            }
        }
        for _ in 0..shift {
            a = a.shl1();
        }
        a
    }

    /// Exact restoring binary division `(quotient, remainder)` for `divisor != 0`.
    fn div_rem(self, divisor: Self) -> (Self, Self) {
        let mut q = Self::ZERO;
        let mut r = Self::ZERO;
        for bit_idx in (0..256u32).rev() {
            r = r.shl1();
            let bit = if bit_idx >= 128 {
                (self.hi >> (bit_idx - 128)) & 1
            } else {
                (self.lo >> bit_idx) & 1
            };
            r.lo |= bit;
            if r >= divisor {
                r = r.sub_ge(divisor);
                if bit_idx >= 128 {
                    q.hi |= 1u128 << (bit_idx - 128);
                } else {
                    q.lo |= 1u128 << bit_idx;
                }
            }
        }
        (q, r)
    }
}

/// Exact signed 256-bit integer `(neg, mag)`.
#[derive(Clone, Copy)]
struct I256 {
    neg: bool,
    mag: U256,
}

impl I256 {
    fn from_product(signed_a: i128, unsigned_b: u128) -> Self {
        let mag = U256::mul_u128(signed_a.unsigned_abs(), unsigned_b);
        I256 {
            neg: signed_a < 0 && !mag.is_zero(),
            mag,
        }
    }

    fn checked_add(self, rhs: Self) -> Option<Self> {
        if self.neg == rhs.neg {
            let mag = self.mag.checked_add(rhs.mag)?;
            Some(I256 {
                neg: self.neg && !mag.is_zero(),
                mag,
            })
        } else if self.mag >= rhs.mag {
            let mag = self.mag.sub_ge(rhs.mag);
            Some(I256 {
                neg: self.neg && !mag.is_zero(),
                mag,
            })
        } else {
            let mag = rhs.mag.sub_ge(self.mag);
            Some(I256 {
                neg: rhs.neg && !mag.is_zero(),
                mag,
            })
        }
    }
}

fn reduce_256(num: I256, den: U256) -> Result<ExactRat, DatasetError> {
    if den.is_zero() {
        return Err(DatasetError::Arithmetic("zero denominator"));
    }
    if num.mag.is_zero() {
        return Ok(ExactRat::ZERO);
    }
    let g = U256::gcd(num.mag, den);
    let (red_mag, _) = num.mag.div_rem(g);
    let (red_den_256, _) = den.div_rem(g);
    let red_den = red_den_256
        .to_u128()
        .ok_or(DatasetError::Arithmetic("reduced denominator exceeds u128"))?;
    let red_mag_u128 = red_mag
        .to_u128()
        .ok_or(DatasetError::Arithmetic("reduced numerator exceeds u128"))?;
    let red_num = if num.neg {
        if red_mag_u128 == i128::MIN.unsigned_abs() {
            i128::MIN
        } else {
            let pos = i128::try_from(red_mag_u128)
                .map_err(|_| DatasetError::Arithmetic("reduced numerator exceeds i128"))?;
            pos.checked_neg().ok_or(DatasetError::Arithmetic(
                "reduced numerator negation overflow",
            ))?
        }
    } else {
        i128::try_from(red_mag_u128)
            .map_err(|_| DatasetError::Arithmetic("reduced numerator exceeds i128"))?
    };
    Ok(ExactRat {
        num: red_num,
        den: red_den,
    })
}

impl ExactRat {
    pub const ZERO: ExactRat = ExactRat { num: 0, den: 1 };
    pub const ONE: ExactRat = ExactRat { num: 1, den: 1 };

    /// Construct a reduced rational `num / den`, refusing `den == 0`.
    pub fn new(num: i128, den: i128) -> Result<Self, DatasetError> {
        if den == 0 {
            return Err(DatasetError::Arithmetic("zero denominator"));
        }
        let neg = (num < 0) ^ (den < 0);
        reduce_256(
            I256 {
                neg,
                mag: U256::from_u128(num.unsigned_abs()),
            },
            U256::from_u128(den.unsigned_abs()),
        )
    }

    /// Construct a reduced rational `num / den` with positive `u128` denominator.
    pub fn from_i128_u128(num: i128, den: u128) -> Result<Self, DatasetError> {
        reduce_256(
            I256 {
                neg: num < 0,
                mag: U256::from_u128(num.unsigned_abs()),
            },
            U256::from_u128(den),
        )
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

    /// Exact addition using 256-bit intermediates reduced by GCD before narrowing to `(i128, u128)`.
    pub fn checked_add(self, rhs: Self) -> Result<Self, DatasetError> {
        let g_256 = U256::gcd(U256::from_u128(self.den), U256::from_u128(rhs.den));
        let g = g_256.to_u128().expect("gcd of u128 fits u128");
        let lhs_scale = rhs.den / g;
        let rhs_scale = self.den / g;
        let t1 = I256::from_product(self.num, lhs_scale);
        let t2 = I256::from_product(rhs.num, rhs_scale);
        let sum = t1.checked_add(t2).ok_or(DatasetError::Arithmetic(
            "256-bit numerator overflow in add",
        ))?;
        let den = U256::mul_u128(rhs_scale, rhs.den);
        reduce_256(sum, den)
    }

    /// Exact subtraction using 256-bit intermediates (handles `rhs.num == i128::MIN` without overflow!).
    pub fn checked_sub(self, rhs: Self) -> Result<Self, DatasetError> {
        let g_256 = U256::gcd(U256::from_u128(self.den), U256::from_u128(rhs.den));
        let g = g_256.to_u128().expect("gcd of u128 fits u128");
        let lhs_scale = rhs.den / g;
        let rhs_scale = self.den / g;
        let t1 = I256::from_product(self.num, lhs_scale);
        let mut t2 = I256::from_product(rhs.num, rhs_scale);
        if !t2.mag.is_zero() {
            t2.neg = !t2.neg;
        }
        let diff = t1.checked_add(t2).ok_or(DatasetError::Arithmetic(
            "256-bit numerator overflow in sub",
        ))?;
        let den = U256::mul_u128(rhs_scale, rhs.den);
        reduce_256(diff, den)
    }

    /// Exact multiplication using 256-bit intermediates reduced by GCD before narrowing.
    pub fn checked_mul(self, rhs: Self) -> Result<Self, DatasetError> {
        if self.num == 0 || rhs.num == 0 {
            return Ok(Self::ZERO);
        }
        let g1 = U256::gcd(
            U256::from_u128(self.num.unsigned_abs()),
            U256::from_u128(rhs.den),
        )
        .to_u128()
        .expect("gcd fits u128");
        let g2 = U256::gcd(
            U256::from_u128(rhs.num.unsigned_abs()),
            U256::from_u128(self.den),
        )
        .to_u128()
        .expect("gcd fits u128");
        let n1 = self.num.unsigned_abs() / g1;
        let n2 = rhs.num.unsigned_abs() / g2;
        let d1 = self.den / g2;
        let d2 = rhs.den / g1;
        let neg = (self.num < 0) ^ (rhs.num < 0);
        reduce_256(
            I256 {
                neg,
                mag: U256::mul_u128(n1, n2),
            },
            U256::mul_u128(d1, d2),
        )
    }

    /// Exact division using 256-bit intermediates reduced by GCD before narrowing.
    pub fn checked_div(self, rhs: Self) -> Result<Self, DatasetError> {
        if rhs.num == 0 {
            return Err(DatasetError::Arithmetic("division by zero"));
        }
        if self.num == 0 {
            return Ok(Self::ZERO);
        }
        let g1 = U256::gcd(
            U256::from_u128(self.num.unsigned_abs()),
            U256::from_u128(rhs.num.unsigned_abs()),
        )
        .to_u128()
        .expect("gcd fits u128");
        let g2 = U256::gcd(U256::from_u128(self.den), U256::from_u128(rhs.den))
            .to_u128()
            .expect("gcd fits u128");
        let n1 = self.num.unsigned_abs() / g1;
        let n2 = rhs.den / g2;
        let d1 = self.den / g2;
        let d2 = rhs.num.unsigned_abs() / g1;
        let neg = (self.num < 0) ^ (rhs.num < 0);
        reduce_256(
            I256 {
                neg,
                mag: U256::mul_u128(n1, n2),
            },
            U256::mul_u128(d1, d2),
        )
    }

    pub fn checked_cmp(self, rhs: Self) -> Result<Ordering, DatasetError> {
        Ok(self.cmp(&rhs))
    }

    /// Largest exact rational `k / grid_den <= self` (exact outward lower rounding onto `1/grid_den`).
    pub fn floor_on_grid(self, grid_den: u64) -> Result<Self, DatasetError> {
        if grid_den == 0 {
            return Err(DatasetError::Arithmetic("zero grid denominator"));
        }
        let mag = U256::mul_u128(self.num.unsigned_abs(), u128::from(grid_den));
        let (q, r) = mag.div_rem(U256::from_u128(self.den));
        let den_i = i128::from(grid_den);
        if self.num >= 0 {
            let q_u = q.to_u128().ok_or(DatasetError::Arithmetic(
                "floor_on_grid numerator exceeds u128",
            ))?;
            let q_i = i128::try_from(q_u)
                .map_err(|_| DatasetError::Arithmetic("floor_on_grid numerator exceeds i128"))?;
            Self::new(q_i, den_i)
        } else {
            let q_mag = if r.is_zero() {
                q
            } else {
                q.checked_add(U256::from_u128(1))
                    .ok_or(DatasetError::Arithmetic(
                        "floor_on_grid negative carry overflow",
                    ))?
            };
            let q_u = q_mag.to_u128().ok_or(DatasetError::Arithmetic(
                "floor_on_grid negative numerator exceeds u128",
            ))?;
            let q_i = if q_u == i128::MIN.unsigned_abs() {
                i128::MIN
            } else {
                -i128::try_from(q_u)
                    .map_err(|_| DatasetError::Arithmetic("floor_on_grid numerator exceeds i128"))?
            };
            Self::new(q_i, den_i)
        }
    }

    /// Smallest exact rational `k / grid_den >= self` (exact outward upper rounding onto `1/grid_den`).
    pub fn ceil_on_grid(self, grid_den: u64) -> Result<Self, DatasetError> {
        if grid_den == 0 {
            return Err(DatasetError::Arithmetic("zero grid denominator"));
        }
        let mag = U256::mul_u128(self.num.unsigned_abs(), u128::from(grid_den));
        let (q, r) = mag.div_rem(U256::from_u128(self.den));
        let den_i = i128::from(grid_den);
        if self.num >= 0 {
            let q_mag = if r.is_zero() {
                q
            } else {
                q.checked_add(U256::from_u128(1))
                    .ok_or(DatasetError::Arithmetic("ceil_on_grid carry overflow"))?
            };
            let q_u = q_mag.to_u128().ok_or(DatasetError::Arithmetic(
                "ceil_on_grid numerator exceeds u128",
            ))?;
            let q_i = i128::try_from(q_u)
                .map_err(|_| DatasetError::Arithmetic("ceil_on_grid numerator exceeds i128"))?;
            Self::new(q_i, den_i)
        } else {
            let q_u = q.to_u128().ok_or(DatasetError::Arithmetic(
                "ceil_on_grid negative numerator exceeds u128",
            ))?;
            let q_i = if q_u == i128::MIN.unsigned_abs() {
                i128::MIN
            } else {
                -i128::try_from(q_u)
                    .map_err(|_| DatasetError::Arithmetic("ceil_on_grid numerator exceeds i128"))?
            };
            Self::new(q_i, den_i)
        }
    }
}

impl Ord for ExactRat {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.num.cmp(&0), other.num.cmp(&0)) {
            (Ordering::Less, Ordering::Equal | Ordering::Greater) => return Ordering::Less,
            (Ordering::Equal | Ordering::Greater, Ordering::Less) => return Ordering::Greater,
            (Ordering::Equal, Ordering::Equal) => return Ordering::Equal,
            (Ordering::Equal, Ordering::Greater) => return Ordering::Less,
            (Ordering::Greater, Ordering::Equal) => return Ordering::Greater,
            (Ordering::Less, Ordering::Less) | (Ordering::Greater, Ordering::Greater) => {}
        }
        let lhs = U256::mul_u128(self.num.unsigned_abs(), other.den);
        let rhs = U256::mul_u128(other.num.unsigned_abs(), self.den);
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
