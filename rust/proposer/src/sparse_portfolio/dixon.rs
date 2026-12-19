//! Exact rational linear solver via Dixon p-adic lifting and Wang rational reconstruction.
//!
//! Replaces O(r^3) arbitrary-precision `Q` Gaussian elimination on coupled active simplex faces
//! (`r > 4`) with O(r^3) native `u64` modular inversion mod a 31-bit prime `p`, followed by
//! exact p-adic lifting (`31` bits per `O(r^2)` step) and exact integer verification
//! `A_int * z == b_int` before constructing `exact::num::Q` outputs.
//!
//! Zero floating-point arithmetic, zero `unsafe`, zero big-int pivoting; works identically on
//! ill-conditioned `1 +/- 1e-20` systems and dense decimal-fraction `phase_one` faces.

use crate::factored::check_deadline;
use crate::qmath::ProposerError;
use exact::num::{Mag, PosMag, Sign, Q};
use std::cmp::Ordering;
use std::collections::BTreeMap;

type Result<T> = std::result::Result<T, ProposerError>;

// classified(measured_machine): 31-bit primes (< 2^31) so products fit in u64 without overflow.
const PRIMES: [u64; 5] = [
    2_147_483_629,
    2_147_483_587,
    2_147_483_579,
    2_147_483_563,
    2_147_483_549,
];
// classified(measured_machine): maximum p-adic lifting steps (128 * 31 = 3968 exact bits).
const MAX_LIFT_STEPS: usize = 128;
// classified(wire_fact): bit width of one little-endian u64 limb.
const LIMB_BITS: usize = 64;
// classified(wire_fact): bit width of one u64 limb as u32 for shift arithmetic.
const LIMB_BITS_U32: u32 = 64;
// classified(wire_fact): bit mask selecting the lower 64 bits of a u128 product/sum.
const LIMB_MASK: u128 = 0xFFFF_FFFF_FFFF_FFFF;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct UBig {
    limbs: Vec<u64>,
}

impl UBig {
    fn zero() -> Self {
        Self { limbs: Vec::new() }
    }

    fn one() -> Self {
        Self { limbs: vec![1] }
    }

    fn from_u64(v: u64) -> Self {
        if v == 0 {
            Self::zero()
        } else {
            Self { limbs: vec![v] }
        }
    }

    fn from_mag(mag: &Mag) -> Self {
        let len = mag.limb_len();
        let mut limbs = Vec::with_capacity(len);
        for k in 0..len {
            limbs.push(mag.limb_at(k));
        }
        let mut out = Self { limbs };
        out.trim();
        out
    }

    fn to_mag(&self) -> Mag {
        Mag::from_limbs(self.limbs.clone())
    }

    fn trim(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn is_one(&self) -> bool {
        self.limbs.len() == 1 && self.limbs[0] == 1
    }

    fn bit_len(&self) -> usize {
        match self.limbs.last() {
            None => 0,
            Some(&top) => {
                let top_bits =
                    usize::try_from(LIMB_BITS_U32 - top.leading_zeros()).expect("u32 fits usize");
                (self.limbs.len() - 1) * LIMB_BITS + top_bits
            }
        }
    }

    fn cmp_mag(&self, other: &Self) -> Ordering {
        self.limbs.len().cmp(&other.limbs.len()).then_with(|| {
            for k in (0..self.limbs.len()).rev() {
                let c = self.limbs[k].cmp(&other.limbs[k]);
                if c != Ordering::Equal {
                    return c;
                }
            }
            Ordering::Equal
        })
    }

    fn add(&self, other: &Self) -> Self {
        let len = self.limbs.len().max(other.limbs.len());
        let mut out = Vec::with_capacity(len + 1);
        let mut carry: u128 = 0;
        for k in 0..len {
            let a = if k < self.limbs.len() {
                u128::from(self.limbs[k])
            } else {
                0
            };
            let b = if k < other.limbs.len() {
                u128::from(other.limbs[k])
            } else {
                0
            };
            let sum = a + b + carry;
            out.push(u64::try_from(sum & LIMB_MASK).expect("masked u64"));
            carry = sum >> LIMB_BITS;
        }
        if carry != 0 {
            out.push(u64::try_from(carry).expect("carry fits u64"));
        }
        Self { limbs: out }
    }

    // Precondition: self >= other.
    fn sub(&self, other: &Self) -> Self {
        let mut out = Vec::with_capacity(self.limbs.len());
        let mut borrow: u128 = 0;
        for k in 0..self.limbs.len() {
            let a = u128::from(self.limbs[k]);
            let b_limb = if k < other.limbs.len() {
                u128::from(other.limbs[k])
            } else {
                0
            };
            let b = b_limb + borrow;
            if a >= b {
                out.push(u64::try_from(a - b).expect("diff fits u64"));
                borrow = 0;
            } else {
                let diff = ((1u128 << LIMB_BITS) + a) - b;
                out.push(u64::try_from(diff).expect("borrowed diff fits u64"));
                borrow = 1;
            }
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn mul_u64(&self, k: u64) -> Self {
        if self.is_zero() || k == 0 {
            return Self::zero();
        }
        if k == 1 {
            return self.clone();
        }
        let km = u128::from(k);
        let mut out = Vec::with_capacity(self.limbs.len() + 1);
        let mut carry: u128 = 0;
        for &w in &self.limbs {
            let prod = u128::from(w) * km + carry;
            out.push(u64::try_from(prod & LIMB_MASK).expect("masked u64"));
            carry = prod >> LIMB_BITS;
        }
        if carry != 0 {
            out.push(u64::try_from(carry).expect("carry fits u64"));
        }
        Self { limbs: out }
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        if self.limbs.len() == 1 {
            return other.mul_u64(self.limbs[0]);
        }
        if other.limbs.len() == 1 {
            return self.mul_u64(other.limbs[0]);
        }
        let mut out = vec![0u64; self.limbs.len() + other.limbs.len()];
        for (i, &a) in self.limbs.iter().enumerate() {
            let am = u128::from(a);
            let mut carry: u128 = 0;
            for (j, &b) in other.limbs.iter().enumerate() {
                let acc = u128::from(out[i + j]) + am * u128::from(b) + carry;
                out[i + j] = u64::try_from(acc & LIMB_MASK).expect("masked u64");
                carry = acc >> LIMB_BITS;
            }
            out[i + other.limbs.len()] = u64::try_from(carry).expect("carry fits u64");
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn rem_u64(&self, d: u64) -> u64 {
        let dm = u128::from(d);
        let mut rem: u128 = 0;
        for &w in self.limbs.iter().rev() {
            rem = ((rem << LIMB_BITS) + u128::from(w)) % dm;
        }
        u64::try_from(rem).expect("remainder < d fits u64")
    }

    fn div_rem_u64(&self, d: u64) -> (Self, u64) {
        if self.is_zero() {
            return (Self::zero(), 0);
        }
        let dm = u128::from(d);
        let mut out = vec![0u64; self.limbs.len()];
        let mut rem: u128 = 0;
        for k in (0..self.limbs.len()).rev() {
            let cur = (rem << LIMB_BITS) + u128::from(self.limbs[k]);
            out[k] = u64::try_from(cur / dm).expect("quotient limb fits u64");
            rem = cur % dm;
        }
        let mut q = Self { limbs: out };
        q.trim();
        (q, u64::try_from(rem).expect("rem fits u64"))
    }

    fn shl_bits(&self, shift: usize) -> Self {
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        let word_shift = shift / LIMB_BITS;
        let bit_shift = u32::try_from(shift % LIMB_BITS).expect("rem < 64");
        let mut out = vec![0u64; word_shift + self.limbs.len() + usize::from(bit_shift != 0)];
        if bit_shift == 0 {
            out[word_shift..word_shift + self.limbs.len()].copy_from_slice(&self.limbs);
        } else {
            let mut carry: u64 = 0;
            for (i, &w) in self.limbs.iter().enumerate() {
                out[word_shift + i] = (w << bit_shift) | carry;
                carry = w >> (LIMB_BITS_U32 - bit_shift);
            }
            if carry != 0 {
                out[word_shift + self.limbs.len()] = carry;
            }
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn shr_bits(&self, shift: usize) -> Self {
        if self.is_zero() || shift == 0 {
            return self.clone();
        }
        let word_shift = shift / LIMB_BITS;
        if word_shift >= self.limbs.len() {
            return Self::zero();
        }
        let bit_shift = u32::try_from(shift % LIMB_BITS).expect("rem < 64");
        let len = self.limbs.len() - word_shift;
        let mut out = vec![0u64; len];
        if bit_shift == 0 {
            out.copy_from_slice(&self.limbs[word_shift..]);
        } else {
            for i in 0..len {
                let lo = self.limbs[word_shift + i] >> bit_shift;
                let hi = if word_shift + i + 1 < self.limbs.len() {
                    self.limbs[word_shift + i + 1] << (LIMB_BITS_U32 - bit_shift)
                } else {
                    0
                };
                out[i] = lo | hi;
            }
        }
        let mut res = Self { limbs: out };
        res.trim();
        res
    }

    fn set_bit(&mut self, bit: usize) {
        let word = bit / LIMB_BITS;
        let offset = u32::try_from(bit % LIMB_BITS).expect("rem < 64");
        if word >= self.limbs.len() {
            self.limbs.resize(word + 1, 0);
        }
        self.limbs[word] |= 1u64 << offset;
    }

    fn trailing_zeros(&self) -> usize {
        for (i, &w) in self.limbs.iter().enumerate() {
            if w != 0 {
                return i * LIMB_BITS + usize::try_from(w.trailing_zeros()).expect("tz fits usize");
            }
        }
        0
    }

    fn div_rem(&self, divisor: &Self) -> (Self, Self) {
        debug_assert!(!divisor.is_zero());
        if self.cmp_mag(divisor) == Ordering::Less {
            return (Self::zero(), self.clone());
        }
        if divisor.limbs.len() == 1 {
            let (q, r) = self.div_rem_u64(divisor.limbs[0]);
            return (q, Self::from_u64(r));
        }
        let diff = self.bit_len() - divisor.bit_len();
        let mut rem = self.clone();
        let mut q = Self::zero();
        let mut shifted = divisor.shl_bits(diff);
        for bit in (0..=diff).rev() {
            if rem.cmp_mag(&shifted) != Ordering::Less {
                rem = rem.sub(&shifted);
                q.set_bit(bit);
            }
            if bit > 0 {
                shifted = shifted.shr_bits(1);
            }
        }
        q.trim();
        (q, rem)
    }

    fn gcd(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        let tz = self.trailing_zeros().min(other.trailing_zeros());
        let mut u = self.shr_bits(self.trailing_zeros());
        let mut v = other.shr_bits(other.trailing_zeros());
        loop {
            match u.cmp_mag(&v) {
                Ordering::Equal => return u.shl_bits(tz),
                Ordering::Greater => {
                    u = u.sub(&v);
                    u = u.shr_bits(u.trailing_zeros());
                }
                Ordering::Less => {
                    v = v.sub(&u);
                    v = v.shr_bits(v.trailing_zeros());
                }
            }
        }
    }

    fn lcm(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        if self.is_one() {
            return other.clone();
        }
        if other.is_one() {
            return self.clone();
        }
        let g = self.gcd(other);
        let (q, _) = self.div_rem(&g);
        q.mul(other)
    }

    fn isqrt(&self) -> Self {
        if self.is_zero() {
            return Self::zero();
        }
        let mut x = Self::zero();
        // classified(wire_fact): ceil(bit_len / 2) upper-bounds floor(sqrt(self)).
        let half = self.bit_len().div_ceil(2);
        x.set_bit(half);
        loop {
            let (q, _) = self.div_rem(&x);
            let next = x.add(&q).shr_bits(1);
            if next.cmp_mag(&x) != Ordering::Less {
                return x;
            }
            x = next;
        }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct SignedBig {
    neg: bool,
    mag: UBig,
}

impl SignedBig {
    fn zero() -> Self {
        Self {
            neg: false,
            mag: UBig::zero(),
        }
    }

    fn one() -> Self {
        Self {
            neg: false,
            mag: UBig::one(),
        }
    }

    fn from_signed(neg: bool, mag: UBig) -> Self {
        if mag.is_zero() {
            Self::zero()
        } else {
            Self { neg, mag }
        }
    }

    fn is_zero(&self) -> bool {
        self.mag.is_zero()
    }

    fn neg(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                mag: self.mag.clone(),
            }
        }
    }

    fn add(&self, other: &Self) -> Self {
        if self.is_zero() {
            return other.clone();
        }
        if other.is_zero() {
            return self.clone();
        }
        if self.neg == other.neg {
            Self::from_signed(self.neg, self.mag.add(&other.mag))
        } else {
            match self.mag.cmp_mag(&other.mag) {
                Ordering::Equal => Self::zero(),
                Ordering::Greater => Self::from_signed(self.neg, self.mag.sub(&other.mag)),
                Ordering::Less => Self::from_signed(other.neg, other.mag.sub(&self.mag)),
            }
        }
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn mul_u64(&self, k: u64) -> Self {
        Self::from_signed(self.neg, self.mag.mul_u64(k))
    }

    fn mul(&self, other: &Self) -> Self {
        Self::from_signed(self.neg ^ other.neg, self.mag.mul(&other.mag))
    }

    fn rem_mod(&self, p: u64) -> u64 {
        let r = self.mag.rem_u64(p);
        if self.neg && r != 0 {
            p - r
        } else {
            r
        }
    }

    fn div_exact_u64(&self, d: u64) -> Option<Self> {
        let (q, r) = self.mag.div_rem_u64(d);
        if r != 0 {
            return None;
        }
        Some(Self::from_signed(self.neg, q))
    }
}

fn pow_mod(mut base: u64, mut exp: u64, p: u64) -> u64 {
    let mut acc: u64 = 1;
    let pm = u128::from(p);
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = u64::try_from((u128::from(acc) * u128::from(base)) % pm).expect("mod p fits u64");
        }
        base = u64::try_from((u128::from(base) * u128::from(base)) % pm).expect("mod p fits u64");
        exp >>= 1;
    }
    acc
}

fn inv_mod(a: u64, p: u64) -> u64 {
    // classified(wire_fact): Fermat little theorem exponent p - 2 for prime p.
    pow_mod(a, p - 2, p)
}

fn sub_mod(a: u64, b: u64, p: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        a + p - b
    }
}

fn mul_mod(a: u64, b: u64, p: u64) -> u64 {
    u64::try_from((u128::from(a) * u128::from(b)) % u128::from(p)).expect("mod p fits u64")
}

/// Select `n` linearly independent rows of `rows` (`m x n`, `m >= n`) modulo prime `p`
/// and return `(selected_row_indices, inverse_n_x_n_mod_p)`.
fn select_and_invert_mod_p(
    rows: &[Vec<(usize, u64)>],
    n: usize,
    p: u64,
) -> Option<(Vec<usize>, Vec<Vec<u64>>)> {
    let m = rows.len();
    if m < n {
        return None;
    }
    let selected = if m == n {
        (0..n).collect::<Vec<_>>()
    } else {
        let mut work = vec![vec![0u64; n]; m];
        for (i, row) in rows.iter().enumerate() {
            for &(j, v) in row {
                work[i][j] = v;
            }
        }
        let mut ids: Vec<usize> = (0..m).collect();
        for col in 0..n {
            let mut pivot = None;
            for (r, row) in work.iter().enumerate().skip(col) {
                if row[col] != 0 {
                    pivot = Some(r);
                    break;
                }
            }
            let piv_row = pivot?;
            if piv_row != col {
                work.swap(piv_row, col);
                ids.swap(piv_row, col);
            }
            let inv_piv = inv_mod(work[col][col], p);
            let mut piv_tail = Vec::with_capacity(n - col);
            for slot in work[col].iter_mut().skip(col) {
                let v = mul_mod(*slot, inv_piv, p);
                *slot = v;
                piv_tail.push(v);
            }
            for row in work.iter_mut().skip(col + 1) {
                let factor = row[col];
                if factor != 0 {
                    for (offset, &pv) in piv_tail.iter().enumerate() {
                        let c = col + offset;
                        row[c] = sub_mod(row[c], mul_mod(factor, pv, p), p);
                    }
                }
            }
        }
        ids.truncate(n);
        ids
    };

    let mut mat = vec![vec![0u64; n]; n];
    let mut inv = vec![vec![0u64; n]; n];
    for (local_i, &orig_i) in selected.iter().enumerate() {
        for &(j, v) in &rows[orig_i] {
            mat[local_i][j] = v;
        }
        inv[local_i][local_i] = 1;
    }
    for col in 0..n {
        let mut pivot = None;
        for (r, row) in mat.iter().enumerate().skip(col) {
            if row[col] != 0 {
                pivot = Some(r);
                break;
            }
        }
        let piv_row = pivot?;
        if piv_row != col {
            mat.swap(piv_row, col);
            inv.swap(piv_row, col);
        }
        let inv_piv = inv_mod(mat[col][col], p);
        for v in mat[col].iter_mut().skip(col) {
            *v = mul_mod(*v, inv_piv, p);
        }
        for v in &mut inv[col] {
            *v = mul_mod(*v, inv_piv, p);
        }
        let piv_mat = mat[col].clone();
        let piv_inv = inv[col].clone();
        for r in 0..n {
            if r == col {
                continue;
            }
            let factor = mat[r][col];
            if factor == 0 {
                continue;
            }
            for c in col..n {
                mat[r][c] = sub_mod(mat[r][c], mul_mod(factor, piv_mat[c], p), p);
            }
            for c in 0..n {
                inv[r][c] = sub_mod(inv[r][c], mul_mod(factor, piv_inv[c], p), p);
            }
        }
    }
    Some((selected, inv))
}

/// Wang rational reconstruction: given `0 <= u < m`, recover unique `(num, den)` with
/// `num ≡ den * u (mod m)`, `|num| <= bound`, `0 < den <= bound`, where `bound = floor(sqrt(m / 2))`.
fn wang_reconstruct(u: &UBig, m: &UBig, bound: &UBig) -> Option<(SignedBig, UBig)> {
    if u.is_zero() {
        return Some((SignedBig::zero(), UBig::one()));
    }
    let mut r0 = m.clone();
    let mut t0 = SignedBig::zero();
    let mut r1 = u.clone();
    let mut t1 = SignedBig::one();
    while r1.cmp_mag(bound) == Ordering::Greater {
        if r1.is_zero() {
            return None;
        }
        let (q, r2) = r0.div_rem(&r1);
        let qt1 = SignedBig::from_signed(false, q).mul(&t1);
        let t2 = t0.sub(&qt1);
        r0 = r1;
        t0 = t1;
        r1 = r2;
        t1 = t2;
    }
    if t1.is_zero() || t1.mag.cmp_mag(bound) == Ordering::Greater {
        return None;
    }
    let num = if t1.neg {
        SignedBig::from_signed(true, r1)
    } else {
        SignedBig::from_signed(false, r1)
    };
    let den = t1.mag;
    let g = num.mag.gcd(&den);
    if g.is_one() {
        Some((num, den))
    } else {
        let (rn, _) = num.mag.div_rem(&g);
        let (rd, _) = den.div_rem(&g);
        Some((SignedBig::from_signed(num.neg, rn), rd))
    }
}

fn verify_exact_integer_system(
    a_int: &[Vec<(usize, SignedBig)>],
    b_int: &[SignedBig],
    cand: &[(SignedBig, UBig)],
) -> bool {
    let mut common_den = UBig::one();
    for (_, den) in cand {
        common_den = common_den.lcm(den);
    }
    let scaled: Vec<SignedBig> = cand
        .iter()
        .map(|(num, den)| {
            let (factor, _) = common_den.div_rem(den);
            SignedBig::from_signed(num.neg, num.mag.mul(&factor))
        })
        .collect();
    for (row, rhs) in a_int.iter().zip(b_int) {
        let mut sum = SignedBig::zero();
        for (j, coeff) in row {
            sum = sum.add(&coeff.mul(&scaled[*j]));
        }
        let target = SignedBig::from_signed(rhs.neg, rhs.mag.mul(&common_den));
        if sum != target {
            return false;
        }
    }
    true
}

fn pair_to_q(num: &SignedBig, den: &UBig) -> Q {
    if num.is_zero() {
        return Q::zero();
    }
    let sign = if num.neg { Sign::Neg } else { Sign::Pos };
    let pos_den = PosMag::from_mag(den.to_mag()).expect("positive reconstructed denominator");
    Q::from_ratio(sign, num.mag.to_mag(), pos_den)
}

/// Solve an `m x n` (`m >= n`) coupled rational system via Dixon p-adic lifting.
/// Returns `Ok(true)` only after verifying `A * z == b` identically across all `m` equations;
/// returns `Ok(false)` if singular, inconsistent, or exceeding `MAX_LIFT_STEPS`.
pub(super) fn solve_coupled_dixon(
    equations: &BTreeMap<usize, (BTreeMap<usize, Q>, Q)>,
    out: &mut [Q],
) -> Result<bool> {
    let mut var_ids: Vec<usize> = Vec::new();
    let mut var_map: BTreeMap<usize, usize> = BTreeMap::new();
    for (row, _) in equations.values() {
        for &col in row.keys() {
            if let std::collections::btree_map::Entry::Vacant(e) = var_map.entry(col) {
                let idx = var_ids.len();
                e.insert(idx);
                var_ids.push(col);
            }
        }
    }
    let n = var_ids.len();
    let m = equations.len();
    if n == 0 {
        return Ok(equations.values().all(|(_, rhs)| rhs.is_zero()));
    }
    if m < n {
        return Ok(false);
    }

    // Scale each equation by the LCM of its rational denominators into exact SignedBig integers.
    let mut a_int: Vec<Vec<(usize, SignedBig)>> = Vec::with_capacity(m);
    let mut b_int: Vec<SignedBig> = Vec::with_capacity(m);
    for (row, rhs) in equations.values() {
        check_deadline()?;
        let mut row_lcm = UBig::one();
        let mut absorb_den = |q: &Q| {
            if let Q::Of { size, .. } = q {
                let den = UBig::from_mag(size.denom().as_mag());
                if !den.is_one() {
                    row_lcm = row_lcm.lcm(&den);
                }
            }
        };
        absorb_den(rhs);
        for q in row.values() {
            absorb_den(q);
        }
        let scale_q = |q: &Q| -> SignedBig {
            match q {
                Q::Zero => SignedBig::zero(),
                Q::Of { size, sign } => {
                    let num = UBig::from_mag(size.numer().as_mag());
                    let den = UBig::from_mag(size.denom().as_mag());
                    let (mult, _) = row_lcm.div_rem(&den);
                    SignedBig::from_signed(*sign == Sign::Neg, num.mul(&mult))
                }
            }
        };
        let mut int_row = Vec::with_capacity(row.len());
        for (&col, q) in row {
            let scaled = scale_q(q);
            if !scaled.is_zero() {
                int_row.push((var_map[&col], scaled));
            }
        }
        a_int.push(int_row);
        b_int.push(scale_q(rhs));
    }

    for &p in &PRIMES {
        check_deadline()?;
        let mut a_mod: Vec<Vec<(usize, u64)>> = Vec::with_capacity(m);
        for row in &a_int {
            let mut mrow = Vec::with_capacity(row.len());
            for (j, val) in row {
                let r = val.rem_mod(p);
                if r != 0 {
                    mrow.push((*j, r));
                }
            }
            a_mod.push(mrow);
        }
        let Some((selected, inv_mod_p)) = select_and_invert_mod_p(&a_mod, n, p) else {
            continue;
        };

        let mut rem: Vec<SignedBig> = selected.iter().map(|&idx| b_int[idx].clone()).collect();
        let mut acc: Vec<UBig> = vec![UBig::zero(); n];
        let mut modulus = UBig::one();
        let mut b_mod = vec![0u64; n];
        let mut x_step = vec![0u64; n];

        for step in 0..MAX_LIFT_STEPS {
            check_deadline()?;
            for i in 0..n {
                b_mod[i] = rem[i].rem_mod(p);
            }
            for j in 0..n {
                let mut sum: u128 = 0;
                let pm = u128::from(p);
                for i in 0..n {
                    if b_mod[i] != 0 && inv_mod_p[j][i] != 0 {
                        sum += u128::from(inv_mod_p[j][i]) * u128::from(b_mod[i]);
                    }
                }
                x_step[j] = u64::try_from(sum % pm).expect("mod p fits u64");
            }
            for j in 0..n {
                if x_step[j] != 0 {
                    acc[j] = acc[j].add(&modulus.mul_u64(x_step[j]));
                }
            }
            modulus = modulus.mul_u64(p);

            let mut all_rem_zero = true;
            for (local_i, &orig_i) in selected.iter().enumerate() {
                let mut dot = SignedBig::zero();
                for (j, coeff) in &a_int[orig_i] {
                    if x_step[*j] != 0 {
                        dot = dot.add(&coeff.mul_u64(x_step[*j]));
                    }
                }
                let diff = rem[local_i].sub(&dot);
                let Some(next_rem) = diff.div_exact_u64(p) else {
                    return Ok(false);
                };
                if !next_rem.is_zero() {
                    all_rem_zero = false;
                }
                rem[local_i] = next_rem;
            }

            // Check exact integer termination immediately, otherwise run Wang reconstruction
            // at geometric milestones (steps 0, 1, 2, 4, 6, 8, 12, 16, 24, 32, 48, 63).
            if all_rem_zero {
                let cand: Vec<(SignedBig, UBig)> = acc
                    .iter()
                    .map(|u| (SignedBig::from_signed(false, u.clone()), UBig::one()))
                    .collect();
                if verify_exact_integer_system(&a_int, &b_int, &cand) {
                    for (j, (num, den)) in cand.iter().enumerate() {
                        out[var_ids[j]] = pair_to_q(num, den);
                    }
                    return Ok(true);
                }
            }
            // classified(measured_machine): geometric checkpoints for Wang rational reconstruction during p-adic lifting.
            let check_now = matches!(
                step,
                0 | 1 | 2 | 4 | 6 | 8 | 12 | 16 | 24 | 32 | 48 | 64 | 95 | 127
            );
            if check_now {
                let half_mod = modulus.shr_bits(1);
                let bound = half_mod.isqrt();
                let mut cand = Vec::with_capacity(n);
                let mut ok = true;
                for u in &acc {
                    if let Some(pair) = wang_reconstruct(u, &modulus, &bound) {
                        cand.push(pair);
                    } else {
                        ok = false;
                        break;
                    }
                }
                if ok && verify_exact_integer_system(&a_int, &b_int, &cand) {
                    for (j, (num, den)) in cand.iter().enumerate() {
                        out[var_ids[j]] = pair_to_q(num, den);
                    }
                    return Ok(true);
                }
            }
        }
        return Ok(false);
    }
    Ok(false)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dixon_solves_35x35_dense_decimal_system_in_milliseconds() {
        let n = 35usize;
        let dec = |v: i64| -> Q {
            if v == 0 {
                return Q::zero();
            }
            let sign = if v < 0 { Sign::Neg } else { Sign::Pos };
            Q::from_u64_ratio(sign, v.unsigned_abs(), PosMag::from_u64(1000).unwrap())
        };
        let mut equations: BTreeMap<usize, (BTreeMap<usize, Q>, Q)> = BTreeMap::new();
        for i in 0..n {
            let mut row = BTreeMap::new();
            for j in 0..n {
                let v = i64::try_from((i * 31 + j * 17 + 7) % 199).unwrap() - 95
                    + if i == j { 250 } else { 0 };
                if v != 0 {
                    row.insert(j, dec(v));
                }
            }
            let rhs = if i == 0 { Q::one().neg() } else { Q::zero() };
            equations.insert(i, (row, rhs));
        }
        let mut out = vec![Q::zero(); n];
        let started = std::time::Instant::now();
        assert!(solve_coupled_dixon(&equations, &mut out).unwrap());
        let elapsed = started.elapsed();
        assert!(
            elapsed < std::time::Duration::from_millis(500),
            "35x35 dense decimal Dixon solve took {elapsed:?}"
        );
        // Independently verify every equation in exact Q.
        for (row, rhs) in equations.values() {
            let sum = row
                .iter()
                .fold(Q::zero(), |acc, (&j, a)| acc.add(&a.mul(&out[j])));
            assert!(sum == *rhs);
        }
    }

    #[test]
    fn dixon_resolves_one_plus_minus_1e_20_ill_conditioned_system_exactly() {
        // Two rows separated by 10^-20 — completely indistinguishable in binary64!
        let ten20 = UBig::from_u64(10_000_000_000).mul(&UBig::from_u64(10_000_000_000));
        let den = PosMag::from_mag(ten20.to_mag()).unwrap();
        let eps = Q::from_ratio(Sign::Pos, Mag::one(), den);
        let one_plus_eps = Q::one().add(&eps);

        let mut equations = BTreeMap::new();
        // x0 + x1 = 1
        // x0 + (1 + 1e-20) x1 = 1 + 1e-20  ==>  x0 = 0, x1 = 1 exactly!
        equations.insert(
            0,
            (BTreeMap::from([(0, Q::one()), (1, Q::one())]), Q::one()),
        );
        equations.insert(
            1,
            (
                BTreeMap::from([(0, Q::one()), (1, one_plus_eps.clone())]),
                one_plus_eps,
            ),
        );
        let mut out = vec![Q::zero(); 2];
        assert!(solve_coupled_dixon(&equations, &mut out).unwrap());
        assert!(out[0].is_zero());
        assert!(out[1] == Q::one());
    }

    #[test]
    fn dixon_handles_overdetermined_consistent_and_rejects_inconsistent() {
        // 3 equations in 2 unknowns: x0 + x1 = 3, x0 - x1 = 1, 2*x0 + x1 = 5 -> x0 = 2, x1 = 1.
        let mut consistent = BTreeMap::new();
        consistent.insert(
            0,
            (
                BTreeMap::from([(0, Q::one()), (1, Q::one())]),
                Q::from_u64(3),
            ),
        );
        consistent.insert(
            1,
            (
                BTreeMap::from([(0, Q::one()), (1, Q::one().neg())]),
                Q::one(),
            ),
        );
        consistent.insert(
            2,
            (
                BTreeMap::from([(0, Q::from_u64(2)), (1, Q::one())]),
                Q::from_u64(5),
            ),
        );
        let mut out = vec![Q::zero(); 2];
        assert!(solve_coupled_dixon(&consistent, &mut out).unwrap());
        assert!(out[0] == Q::from_u64(2) && out[1] == Q::one());

        // Change eq 2 RHS to 6 -> inconsistent -> must return Ok(false).
        consistent.get_mut(&2).unwrap().1 = Q::from_u64(6);
        let mut bad = vec![Q::zero(); 2];
        assert!(!solve_coupled_dixon(&consistent, &mut bad).unwrap());
    }
}
