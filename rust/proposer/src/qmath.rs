//! Total arbitrary-precision exact rational arithmetic helpers over Lean-proved
//! `exact::num::{Mag, PosMag, Int, PosQ, Q}` — zero floats, zero `as` casts, zero fallbacks.

use std::cmp::Ordering;
use std::fmt;

use exact::certificate::{RejectReason, Verdict};
use exact::num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q};

/// Map a `#![no_std]` `exact::certificate::Verdict<T>` into `Result<T, ProposerError>` without
/// wildcards or loss of failure identity.
pub fn verdict_to_result<T>(v: Verdict<T>) -> Result<T, ProposerError> {
    match v {
        Verdict::Established { checked } => Ok(checked),
        Verdict::Refuted {
            witness_index,
            violation,
        } => Err(ProposerError::VerificationFailed(format!(
            "refuted by witness #{witness_index} (violation={})",
            q_to_ratio_string(&violation)
        ))),
        Verdict::Rejected { reason } => match reason {
            RejectReason::EmptyWorldSet => Err(ProposerError::EmptyWorldSet),
            RejectReason::DimensionMismatch => Err(ProposerError::DimensionMismatch {
                expected: 0,
                actual: 0,
            }),
            RejectReason::EmptyInput => Err(ProposerError::InvalidInput("empty input".to_owned())),
            RejectReason::InvalidIndex => Err(ProposerError::VerificationFailed(
                "index out of bounds".to_owned(),
            )),
            RejectReason::NegativeQuantity => Err(ProposerError::InvalidInput(
                "negative quantity".to_owned(),
            )),
            RejectReason::NonPositiveWeight => Err(ProposerError::VerificationFailed(
                "non-positive dual weight".to_owned(),
            )),
            RejectReason::DepthExceeded => Err(ProposerError::VerificationFailed(
                "resting depth or inventory exceeded".to_owned(),
            )),
            RejectReason::WeightMismatch => Err(ProposerError::VerificationFailed(
                "fills do not sum to declared weights".to_owned(),
            )),
            RejectReason::CostMismatch => Err(ProposerError::VerificationFailed(
                "declared execution cost disagrees with fills".to_owned(),
            )),
            RejectReason::LowerBoundMismatch => Err(ProposerError::VerificationFailed(
                "lower_bound != worst_world_payoff - execution_cost".to_owned(),
            )),
            RejectReason::DualWeightSumInvalid => Err(ProposerError::VerificationFailed(
                "dual world-mixture weights do not sum to 1".to_owned(),
            )),
            RejectReason::ShadowPriceMismatch => Err(ProposerError::VerificationFailed(
                "dual shadow_prices does not match mixture over worlds and tail rays".to_owned(),
            )),
            RejectReason::BudgetMultiplierInvalid => Err(ProposerError::VerificationFailed(
                "invalid budget multiplier".to_owned(),
            )),
            RejectReason::BudgetExceeded => Err(ProposerError::VerificationFailed(
                "fills can lose more than budget".to_owned(),
            )),
            RejectReason::UpperBoundMismatch => Err(ProposerError::VerificationFailed(
                "dual upper_bound disagrees with conjugate sum".to_owned(),
            )),
            RejectReason::WeakDualityViolated => Err(ProposerError::VerificationFailed(
                "weak duality violated: L > U".to_owned(),
            )),
            RejectReason::KnotsNotOrdered => Err(ProposerError::InvalidInput(
                "piecewise knots must start at 0 and strictly increase".to_owned(),
            )),
            RejectReason::ConditioningUncovered => Err(ProposerError::VerificationFailed(
                "target conditioning regime is not covered by calibrated law".to_owned(),
            )),
            RejectReason::InvalidProbabilityLaw => Err(ProposerError::VerificationFailed(
                "invalid discrete probability law".to_owned(),
            )),
            RejectReason::OutwardPinskerViolated => Err(ProposerError::VerificationFailed(
                "outward Pinsker check failed: rho > 2 * d^2".to_owned(),
            )),
            RejectReason::PayoffRangeViolated => Err(ProposerError::VerificationFailed(
                "payoff vector outside [pay_lo, pay_hi]".to_owned(),
            )),
            RejectReason::DownsideRangeViolated => Err(ProposerError::VerificationFailed(
                "downside vector outside [down_lo, down_hi]".to_owned(),
            )),
            RejectReason::TransportedBoundMismatch => Err(ProposerError::VerificationFailed(
                "KR-shifted floor/downside mismatch".to_owned(),
            )),
            RejectReason::ExpectedFloorBelowTarget => Err(ProposerError::VerificationFailed(
                "KR transported payoff floor below min_expected".to_owned(),
            )),
            RejectReason::DownsideExceedsBudget => Err(ProposerError::VerificationFailed(
                "KR transported downside exceeds loss_budget".to_owned(),
            )),
            RejectReason::DuplicatePool => Err(ProposerError::InvalidInput(
                "duplicate pool in PoolBalance slice".to_owned(),
            )),
            RejectReason::PoolShortfall => Err(ProposerError::VerificationFailed(
                "segregated pool headroom insufficient".to_owned(),
            )),
            RejectReason::PoolMissing => Err(ProposerError::VerificationFailed(
                "required pool absent from authenticated balances".to_owned(),
            )),
            RejectReason::SameTransferPool => Err(ProposerError::InvalidInput(
                "transfer requires distinct pools".to_owned(),
            )),
            RejectReason::NonPositiveTransfer => Err(ProposerError::InvalidInput(
                "transfer amount must be positive".to_owned(),
            )),
            RejectReason::MigrationUnavailable => Err(ProposerError::VerificationFailed(
                "anti-Martingale gate: transfer exceeds provenance-matched mig_avail".to_owned(),
            )),
            RejectReason::EquityFloorViolated => Err(ProposerError::VerificationFailed(
                "transfer fee breaches total credal equity floor".to_owned(),
            )),
            RejectReason::VoiExceedsGap => Err(ProposerError::VerificationFailed(
                "claimed VoI exceeds bracket gap U - L".to_owned(),
            )),
            RejectReason::TooFewLegs => Err(ProposerError::InvalidInput(
                "proper subset partial-fill min requires at least 2 legs".to_owned(),
            )),
        },
    }
}

/// Explicit failure reasons inside `proposer` (positive, total, zero silent defaults).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProposerError {
    ZeroDivisor,
    EmptyWorldSet,
    InvalidInput(String),
    DimensionMismatch { expected: usize, actual: usize },
    VerificationFailed(String),
}

impl fmt::Display for ProposerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProposerError::ZeroDivisor => write!(f, "division by zero"),
            ProposerError::EmptyWorldSet => write!(f, "admissible world set is empty"),
            ProposerError::InvalidInput(msg) => write!(f, "invalid input: {msg}"),
            ProposerError::DimensionMismatch { expected, actual } => {
                write!(f, "dimension mismatch: expected {expected}, got {actual}")
            }
            ProposerError::VerificationFailed(msg) => {
                write!(f, "witness verification failed: {msg}")
            }
        }
    }
}

impl std::error::Error for ProposerError {}

pub fn cmp_to_ordering(c: Cmp) -> Ordering {
    match c {
        Cmp::Less => Ordering::Less,
        Cmp::Equal => Ordering::Equal,
        Cmp::Greater => Ordering::Greater,
    }
}

pub fn q_cmp(a: &Q, b: &Q) -> Ordering {
    cmp_to_ordering(a.compare(b))
}

pub fn q_lt(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less)
}

pub fn q_le(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Less | Cmp::Equal)
}

pub fn q_gt(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Greater)
}

pub fn q_ge(a: &Q, b: &Q) -> bool {
    matches!(a.compare(b), Cmp::Greater | Cmp::Equal)
}

pub fn q_is_nonneg(a: &Q) -> bool {
    !a.is_negative()
}

pub fn q_from_u64(v: u64) -> Q {
    Q::from_u64(v)
}

pub fn q_from_i64(v: i64) -> Q {
    let sign = if v < 0 { Sign::Neg } else { Sign::Pos };
    Int::of(sign, Mag::from_u64(v.unsigned_abs())).to_q()
}

pub fn pos_mag_two() -> PosMag {
    PosMag::after(&Mag::one())
}

pub fn pos_mag_ten() -> PosMag {
    PosMag::after(&Mag::from_u64(9))
}

pub fn q_ratio_i64(numer: i64, denom: u64) -> Result<Q, ProposerError> {
    let pos_den = match PosMag::from_u64(denom) {
        Some(p) => p,
        None => return Err(ProposerError::ZeroDivisor),
    };
    let sign = if numer < 0 { Sign::Neg } else { Sign::Pos };
    Ok(Q::from_ratio(
        sign,
        Mag::from_u64(numer.unsigned_abs()),
        pos_den,
    ))
}

pub fn q_ratio_u64(numer: u64, denom: u64) -> Result<Q, ProposerError> {
    let pos_den = match PosMag::from_u64(denom) {
        Some(p) => p,
        None => return Err(ProposerError::ZeroDivisor),
    };
    Ok(Q::from_u64_ratio(Sign::Pos, numer, pos_den))
}

pub fn q_div(lhs: &Q, rhs: &Q) -> Result<Q, ProposerError> {
    match rhs {
        Q::Zero => Err(ProposerError::ZeroDivisor),
        Q::Of { sign, size } => Ok(lhs.over(*sign, size)),
    }
}

pub fn q_pos_from_q(x: &Q) -> Result<PosQ, ProposerError> {
    match x {
        Q::Of {
            sign: Sign::Pos,
            size,
        } => Ok(size.clone()),
        Q::Zero
        | Q::Of {
            sign: Sign::Neg,
            size: _,
        } => Err(ProposerError::InvalidInput(
            "expected strictly positive rational".to_owned(),
        )),
    }
}

/// Exact outward floor onto rational grid `1 / grid`: `floor(x * grid) / grid`.
pub fn q_floor_on_grid(x: &Q, grid: &PosMag) -> Q {
    let scaled = x.scaled(Sign::Pos, &PosQ::whole(grid.clone()));
    let fl = scaled.floored();
    match fl.floor {
        Int::Zero => Q::zero(),
        Int::Of { sign, mag } => Q::from_ratio(sign, mag.into_mag(), grid.clone()),
    }
}

pub fn q_sum(items: &[Q]) -> Q {
    let mut acc = Q::zero();
    for item in items {
        acc = acc.add(item);
    }
    acc
}

pub fn q_dot(a: &[Q], b: &[Q]) -> Result<Q, ProposerError> {
    if a.len() != b.len() {
        return Err(ProposerError::DimensionMismatch {
            expected: a.len(),
            actual: b.len(),
        });
    }
    let mut acc = Q::zero();
    let mut i: usize = 0;
    while i < a.len() {
        acc = acc.add(&a[i].mul(&b[i]));
        i += 1;
    }
    Ok(acc)
}

/// Exact bit length of a non-negative integer `Mag`.
pub fn mag_bit_len(n: &Mag) -> usize {
    if n.is_zero() {
        return 0;
    }
    let len = n.limb_len();
    let mut v = n.limb_at(len - 1);
    let mut top_bits: usize = 0;
    while v > 0 {
        top_bits += 1;
        v >>= 1;
    }
    (len - 1) * 64 + top_bits
}

/// Exact power of two `2^exp` as a `Mag`.
pub fn mag_pow2(exp: usize) -> Mag {
    let limb_idx = exp / 64;
    let bit_idx = exp % 64;
    let mut limbs = vec![0u64; limb_idx + 1];
    limbs[limb_idx] = 1u64 << bit_idx;
    Mag::from_limbs(limbs)
}

/// Exact integer square root floor `isqrt_floor(n)`: largest `r` with `r * r <= n`.
/// Pure arbitrary-precision Newton's method on `Mag` — zero floating point.
pub fn mag_isqrt_floor(n: &Mag) -> Mag {
    if n.is_zero() {
        return Mag::zero();
    }
    if n.is_one() {
        return Mag::one();
    }
    let bits = mag_bit_len(n);
    let init_exp = bits.div_ceil(2);
    let mut x = mag_pow2(init_exp);
    let two = pos_mag_two();
    loop {
        let pos_x = match PosMag::from_mag(x.clone()) {
            Some(p) => p,
            None => return Mag::zero(),
        };
        let q = n.div_rem(&pos_x).quot;
        let next = x.add(&q).div_rem(&two).quot;
        if matches!(next.compare(&x), Cmp::Greater | Cmp::Equal) {
            return x;
        }
        x = next;
    }
}

/// Exact integer square root ceiling `isqrt_ceil(n)`: smallest `r` with `r * r >= n`.
pub fn mag_isqrt_ceil(n: &Mag) -> Mag {
    let r = mag_isqrt_floor(n);
    if matches!(r.mul(&r).compare(n), Cmp::Less) {
        r.add(&Mag::one())
    } else {
        r
    }
}

/// **Zero-float outward-conservative rational Pinsker TV radius (`Statement.lean::outward_pinsker_tv_bound`):**
/// Given exact rational KL budget `rho >= 0` and positive rational grid scale `grid_scale`,
/// returns `d = M / (2 * grid_scale)` such that `2 * d^2 >= rho` holds **by exact integer construction**.
pub fn q_outward_pinsker_tv(rho: &Q, grid_scale: &PosMag) -> Result<Q, ProposerError> {
    match rho {
        Q::Zero => Ok(Q::zero()),
        Q::Of {
            sign: Sign::Neg,
            size: _,
        } => Err(ProposerError::InvalidInput(
            "KL budget rho must be non-negative".to_owned(),
        )),
        Q::Of {
            sign: Sign::Pos,
            size,
        } => {
            let two = pos_mag_two();
            let s_sq = grid_scale.mul(grid_scale);
            let two_s_sq = two.mul(&s_sq);
            let scaled_numer = size.numer().as_mag().mul(two_s_sq.as_mag());
            let dr = scaled_numer.div_rem(size.denom());
            let ceil_target = if dr.rem.is_zero() {
                dr.quot
            } else {
                dr.quot.add(&Mag::one())
            };
            let m = mag_isqrt_ceil(&ceil_target);
            let denom = two.mul(grid_scale);
            Ok(Q::from_ratio(Sign::Pos, m, denom))
        }
    }
}

fn decimal_digit(rem: u64) -> Option<char> {
    match rem {
        0 => Some('0'),
        1 => Some('1'),
        2 => Some('2'),
        3 => Some('3'),
        4 => Some('4'),
        5 => Some('5'),
        6 => Some('6'),
        7 => Some('7'),
        8 => Some('8'),
        9 => Some('9'),
        10..=u64::MAX => None,
    }
}

/// Exact human-readable decimal/ratio debug string for a `Mag` (base 10 via exact division).
pub fn mag_to_decimal_string(m: &Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    let ten = pos_mag_ten();
    let mut cur = m.clone();
    let mut rev_digits: Vec<char> = Vec::new();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        if let Some(ch) = decimal_digit(dr.rem.limb_at(0)) {
            rev_digits.push(ch);
        }
        cur = dr.quot;
    }
    rev_digits.reverse();
    rev_digits.into_iter().collect()
}

/// Exact ratio formatting `"0"` or `"-p/q"` / `"p"` for diagnostics.
pub fn q_to_ratio_string(x: &Q) -> String {
    match x {
        Q::Zero => "0".to_owned(),
        Q::Of { sign, size } => {
            let prefix = match sign {
                Sign::Pos => "",
                Sign::Neg => "-",
            };
            let n = mag_to_decimal_string(size.numer().as_mag());
            if size.denom().is_one() {
                format!("{prefix}{n}")
            } else {
                let d = mag_to_decimal_string(size.denom().as_mag());
                format!("{prefix}{n}/{d}")
            }
        }
    }
}

/// Exact non-negative integer power `base^exp` in `exact::num::Q` via binary exponentiation.
pub fn q_pow_u64(base: &Q, mut exp: u64) -> Q {
    let mut acc = Q::one();
    let mut cur = base.clone();
    while exp > 0 {
        if (exp & 1) == 1 {
            acc = acc.mul(&cur);
        }
        exp >>= 1;
        if exp > 0 {
            cur = cur.mul(&cur);
        }
    }
    acc
}

/// Exact rational bracket `(lo, hi)` for `ln(u)` via `t = (u - 1) / (u + 1)`:
/// `ln(u) = 2 * sum_{j=0}^infty t^{2j+1} / (2j+1)`.
/// Because `|t| < 1`, the tail satisfies
/// `|ln(u) - S_K(t)| <= 2 * |t|^{2K+1} / ((2K+1) * (1 - t^2))`,
/// proving `lo <= ln(u) <= hi` with zero floating-point arithmetic.
fn ln_bracket_reduced(u: &Q, terms: u64) -> (Q, Q) {
    if *u == Q::one() {
        return (Q::zero(), Q::zero());
    }
    let num = u.sub(&Q::one());
    let den = u.add(&Q::one());
    let den_pos = match q_pos_from_q(&den) {
        Ok(p) => p,
        Err(_e) => return (Q::zero(), Q::zero()),
    };
    let t = num.over(Sign::Pos, &den_pos);
    let t_sq = t.mul(&t);
    let mut pow = t.clone();
    let mut sum = Q::zero();
    let mut j: u64 = 0;
    while j < terms {
        let odd_u64 = 2 * j + 1;
        let denom_odd = PosQ::whole(PosMag::after(&Mag::from_u64(odd_u64 - 1)));
        sum = sum.add(&pow.over(Sign::Pos, &denom_odd));
        pow = pow.mul(&t_sq);
        j += 1;
    }
    let two = Q::from_u64(2);
    let approx = two.mul(&sum);

    // Exact geometric remainder bound `rem = 2 * |t|^{2*terms+1} / ((2*terms+1) * (1 - t^2))`.
    let next_odd = PosQ::whole(PosMag::after(&Mag::from_u64(2 * terms)));
    let one_minus_t_sq = Q::one().sub(&t_sq);
    let rem_denom = next_odd.to_q().mul(&one_minus_t_sq);
    let abs_pow = pow.abs();
    let rem = match q_pos_from_q(&rem_denom) {
        Ok(rd_pos) => two.mul(&abs_pow).over(Sign::Pos, &rd_pos),
        Err(_e) => Q::zero(),
    };
    if t.is_negative() {
        (approx.sub(&rem), approx)
    } else {
        (approx.clone(), approx.add(&rem))
    }
}

/// **Zero-float provably sound exact rational bracket `(ln_lo, ln_hi)` for `ln(u)` (`u > 0`):**
/// Scales `u = 2^e * m` with `m in [2/3, 4/3]` so `|t| <= 1/5`, then adds `e * bracket(ln 2)`
/// to `bracket(ln m)`. Guarantees `ln_lo <= ln(u) <= ln_hi` for EVERY positive rational `u`!
pub fn q_ln_bracket(u: &PosQ, terms: u64) -> (Q, Q) {
    let k = if terms == 0 { 1 } else { terms };
    let two = Q::from_u64(2);
    let two_pos = PosQ::whole(pos_mag_two());
    let three_pos = PosQ::whole(PosMag::after(&Mag::from_u64(2)));
    let lo_band = Q::from_u64(2).over(Sign::Pos, &three_pos); // 2/3
    let hi_band = Q::from_u64(4).over(Sign::Pos, &three_pos); // 4/3

    let mut m = u.to_q();
    let mut exp_two: i64 = 0;
    while q_gt(&m, &hi_band) {
        m = m.over(Sign::Pos, &two_pos);
        exp_two += 1;
    }
    while q_lt(&m, &lo_band) {
        m = m.mul(&two);
        exp_two -= 1;
    }

    let (m_lo, m_hi) = ln_bracket_reduced(&m, k);
    if exp_two == 0 {
        return (m_lo, m_hi);
    }
    let (ln2_lo, ln2_hi) = ln_bracket_reduced(&two, k + 2);
    let e_q = q_from_i64(exp_two);
    if exp_two > 0 {
        (m_lo.add(&e_q.mul(&ln2_lo)), m_hi.add(&e_q.mul(&ln2_hi)))
    } else {
        // `e_q < 0` flips the inequality order!
        (m_lo.add(&e_q.mul(&ln2_hi)), m_hi.add(&e_q.mul(&ln2_lo)))
    }
}
