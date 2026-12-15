//! Total arbitrary-precision exact rational arithmetic helpers over Lean-proved
//! `exact::num::{Mag, PosMag, Int, PosQ, Q}` — zero floats, zero `as` casts, zero fallbacks.

use std::cmp::Ordering;
use std::fmt;

use exact::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use exact::num::{Cmp, Int, Mag, PosMag, PosQ, Sign, Q};

pub fn witness_kind_name(kind: WitnessKind) -> &'static str {
    match kind {
        WitnessKind::WorldPayoff => "WorldPayoff",
        WitnessKind::RightTailRay => "RightTailRay",
        WitnessKind::LeftTailRay => "LeftTailRay",
        WitnessKind::PayoutCap => "PayoutCap",
        WitnessKind::PayoutFloor => "PayoutFloor",
        WitnessKind::BudgetExceeded => "BudgetExceeded",
        WitnessKind::GridQty => "GridQty",
        WitnessKind::GridPrice => "GridPrice",
        WitnessKind::FeeUnderstated => "FeeUnderstated",
        WitnessKind::PartialFillExposure => "PartialFillExposure",
        WitnessKind::PoolShortfall => "PoolShortfall",
        WitnessKind::DownsideUncoupled => "DownsideUncoupled",
        WitnessKind::HardSolvencyWorld => "HardSolvencyWorld",
        WitnessKind::ConditioningSupport => "ConditioningSupport",
        WitnessKind::AnchorPayoff => "AnchorPayoff",
        WitnessKind::AnchorDownside => "AnchorDownside",
        WitnessKind::GrowMartingale => "GrowMartingale",
        WitnessKind::GrowNegativeWealth => "GrowNegativeWealth",
        WitnessKind::LpPrimalNegative => "LpPrimalNegative",
        WitnessKind::LpPrimalEquality => "LpPrimalEquality",
        WitnessKind::LpDualInfeasible => "LpDualInfeasible",
        WitnessKind::LpDualityGap => "LpDualityGap",
        WitnessKind::LpFarkasDual => "LpFarkasDual",
        WitnessKind::LpFarkasObjective => "LpFarkasObjective",
        WitnessKind::LpUnboundedPointNegative => "LpUnboundedPointNegative",
        WitnessKind::LpUnboundedPointEquality => "LpUnboundedPointEquality",
        WitnessKind::LpUnboundedRayNegative => "LpUnboundedRayNegative",
        WitnessKind::LpUnboundedRayEquality => "LpUnboundedRayEquality",
        WitnessKind::LpUnboundedObjective => "LpUnboundedObjective",
        WitnessKind::CashResidual => "CashResidual",
        WitnessKind::PositionResidual => "PositionResidual",
        WitnessKind::PostingTermMismatch => "PostingTermMismatch",
        WitnessKind::ReserveTransition => "ReserveTransition",
        WitnessKind::NonPositiveWealth => "NonPositiveWealth",
        WitnessKind::InvalidProbabilityProjection => "InvalidProbabilityProjection",
        WitnessKind::PolicyProbabilityNegative => "PolicyProbabilityNegative",
        WitnessKind::PolicyProbabilityMass => "PolicyProbabilityMass",
        WitnessKind::PolicyOccupancyNegative => "PolicyOccupancyNegative",
        WitnessKind::PolicyStationarity => "PolicyStationarity",
        WitnessKind::PolicyTimeNormalization => "PolicyTimeNormalization",
        WitnessKind::PolicyActionWeight => "PolicyActionWeight",
        WitnessKind::PolicyBellmanLower => "PolicyBellmanLower",
        WitnessKind::PolicyBellmanUpper => "PolicyBellmanUpper",
        WitnessKind::PolicyGrowthGap => "PolicyGrowthGap",
        WitnessKind::PolicySuccessorAllocation => "PolicySuccessorAllocation",
        WitnessKind::LiquidityRouteCapacity => "LiquidityRouteCapacity",
        WitnessKind::LiquidityResourceCapacity => "LiquidityResourceCapacity",
    }
}

pub fn witness_loc_string(loc: WitnessLoc) -> String {
    match loc {
        WitnessLoc::Index { index } => format!("#{index}"),
        WitnessLoc::Pair { primary, secondary } => format!("({primary}, {secondary})"),
        WitnessLoc::Pool { pool_id } => format!("pool:{pool_id}"),
        WitnessLoc::Triple {
            primary,
            secondary,
            tertiary,
        } => format!("({primary}, {secondary}, {tertiary})"),
        WitnessLoc::PolicyPath {
            action,
            outcome,
            pool,
            prefix,
        } => format!("action:{action}, outcome:{outcome}, pool:{pool}, prefix:{prefix}"),
    }
}

pub fn reject_reason_name(reason: RejectReason) -> &'static str {
    match reason {
        RejectReason::EmptyWorldSet => "EmptyWorldSet",
        RejectReason::EmptyInput => "EmptyInput",
        RejectReason::DimensionMismatch => "DimensionMismatch",
        RejectReason::InvalidIndex => "InvalidIndex",
        RejectReason::NegativeQuantity => "NegativeQuantity",
        RejectReason::NonPositiveWeight => "NonPositiveWeight",
        RejectReason::DepthExceeded => "DepthExceeded",
        RejectReason::WeightMismatch => "WeightMismatch",
        RejectReason::CostMismatch => "CostMismatch",
        RejectReason::LowerBoundMismatch => "LowerBoundMismatch",
        RejectReason::DualWeightSumInvalid => "DualWeightSumInvalid",
        RejectReason::ShadowPriceMismatch => "ShadowPriceMismatch",
        RejectReason::BudgetMultiplierInvalid => "BudgetMultiplierInvalid",
        RejectReason::UpperBoundMismatch => "UpperBoundMismatch",
        RejectReason::WeakDualityViolated => "WeakDualityViolated",
        RejectReason::KnotsNotOrdered => "KnotsNotOrdered",
        RejectReason::InvalidBasis => "InvalidBasis",
        RejectReason::ConditioningUncovered => "ConditioningUncovered",
        RejectReason::ConditioningCausalLeak => "ConditioningCausalLeak",
        RejectReason::InvalidProbabilityLaw => "InvalidProbabilityLaw",
        RejectReason::OutwardPinskerViolated => "OutwardPinskerViolated",
        RejectReason::PayoffRangeViolated => "PayoffRangeViolated",
        RejectReason::DownsideRangeViolated => "DownsideRangeViolated",
        RejectReason::TransportedBoundMismatch => "TransportedBoundMismatch",
        RejectReason::ExpectedFloorBelowTarget => "ExpectedFloorBelowTarget",
        RejectReason::DownsideExceedsBudget => "DownsideExceedsBudget",
        RejectReason::PayoffWorldMismatch => "PayoffWorldMismatch",
        RejectReason::InvalidGrowAlpha => "InvalidGrowAlpha",
        RejectReason::GrowWealthMismatch => "GrowWealthMismatch",
        RejectReason::DuplicatePool => "DuplicatePool",
        RejectReason::PoolMissing => "PoolMissing",
        RejectReason::CancelIncreasesExposure => "CancelIncreasesExposure",
        RejectReason::InvalidClearingRule => "InvalidClearingRule",
        RejectReason::SameTransferPool => "SameTransferPool",
        RejectReason::NonPositiveTransfer => "NonPositiveTransfer",
        RejectReason::MigrationUnavailable => "MigrationUnavailable",
        RejectReason::EquityFloorViolated => "EquityFloorViolated",
        RejectReason::InvalidEscrowTransition => "InvalidEscrowTransition",
        RejectReason::ConservationViolated => "ConservationViolated",
        RejectReason::VoiExceedsGap => "VoiExceedsGap",
        RejectReason::VoiNotExceedingCost => "VoiNotExceedingCost",
        RejectReason::InvalidFeeSchedule => "InvalidFeeSchedule",
        RejectReason::IncompleteHistory => "IncompleteHistory",
        RejectReason::AccountConflict => "AccountConflict",
        RejectReason::AttestationMissing => "AttestationMissing",
        RejectReason::PostingTermMissing => "PostingTermMissing",
        RejectReason::DuplicatePosting => "DuplicatePosting",
        RejectReason::InvalidContinuation => "InvalidContinuation",
        RejectReason::LogDomain => "LogDomain",
        RejectReason::GrowthGapTooWide => "GrowthGapTooWide",
        RejectReason::InvalidProjection => "InvalidProjection",
        RejectReason::PolicyInformationMismatch => "PolicyInformationMismatch",
        RejectReason::PolicyModelMismatch => "PolicyModelMismatch",
        RejectReason::PolicyDurationNonPositive => "PolicyDurationNonPositive",
        RejectReason::PolicyWealthNonPositive => "PolicyWealthNonPositive",
        RejectReason::PolicyLawUncovered => "PolicyLawUncovered",
        RejectReason::PolicyScalingUnestablished => "PolicyScalingUnestablished",
        RejectReason::PolicyTermConflict => "PolicyTermConflict",
        RejectReason::PolicyOccurrenceConflict => "PolicyOccurrenceConflict",
        RejectReason::LiquidityIdentityMissing => "LiquidityIdentityMissing",
        RejectReason::LiquidityIdentityConflict => "LiquidityIdentityConflict",
        RejectReason::LiquidityObservationMismatch => "LiquidityObservationMismatch",
        RejectReason::LiquidityUnitNonPositive => "LiquidityUnitNonPositive",
        RejectReason::LiquidityCapacityNegative => "LiquidityCapacityNegative",
        RejectReason::LiquidityUseUnresolved => "LiquidityUseUnresolved",
        RejectReason::SparseCoordinateOrder => "SparseCoordinateOrder",
    }
}

/// Map a `#![no_std]` `exact::certificate::Verdict<T>` into `Result<T, ProposerError>` losslessly,
/// preserving exact `WitnessKind`, non-colliding `WitnessLoc`, `violation`, and `RejectReason`.
pub fn verdict_to_result<T>(v: Verdict<T>) -> Result<T, ProposerError> {
    match v {
        Verdict::Established { checked } => Ok(checked),
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => Err(ProposerError::Refuted {
            kind,
            loc,
            violation,
        }),
        Verdict::Rejected { reason } => {
            if matches!(reason, RejectReason::EmptyWorldSet) {
                Err(ProposerError::EmptyWorldSet)
            } else if matches!(reason, RejectReason::DimensionMismatch) {
                Err(ProposerError::DimensionMismatch {
                    expected: 0,
                    actual: 0,
                })
            } else {
                Err(ProposerError::Rejected(reason))
            }
        }
    }
}

/// Explicit failure reasons inside `proposer` (positive, total, zero silent defaults).
#[derive(Clone, PartialEq, Eq)]
pub enum ProposerError {
    ZeroDivisor,
    EmptyWorldSet,
    InvalidInput(String),
    DimensionMismatch {
        expected: usize,
        actual: usize,
    },
    Refuted {
        kind: WitnessKind,
        loc: WitnessLoc,
        violation: Q,
    },
    Rejected(RejectReason),
    VerificationFailed(String),
    BudgetExceeded,
}

impl fmt::Debug for ProposerError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self}")
    }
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
            ProposerError::Refuted {
                kind,
                loc,
                violation,
            } => write!(
                f,
                "kernel refuted ({} {}, violation={})",
                witness_kind_name(*kind),
                witness_loc_string(*loc),
                q_to_ratio_string(violation)
            ),
            ProposerError::Rejected(reason) => {
                write!(f, "kernel rejected ({})", reject_reason_name(*reason))
            }
            ProposerError::VerificationFailed(msg) => {
                write!(f, "witness verification failed: {msg}")
            }
            ProposerError::BudgetExceeded => write!(f, "search wall-clock budget exceeded"),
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
        // Invariant: for `n >= 2`, Newton iterates `x_k >= isqrt_floor(n) >= 1`, so `x` is
        // strictly positive (`PosMag::from_mag` is total here).
        let pos_x = match PosMag::from_mag(x.clone()) {
            Some(p) => p,
            None => unreachable!("Newton iterate for n >= 2 is strictly positive"),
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

/// The pure kernel computes the interval used by proposal construction and verification.
/// Series order controls work; the returned interval, including dyadic scale error, controls
/// precision. One additional term preserves the proposer's existing accuracy controls when
/// using the kernel's proved symmetric geometric remainder. The caller never substitutes an
/// unverified floating-point logarithm.
pub fn q_ln_bracket(u: &PosQ, terms: u64) -> (Q, Q) {
    let kernel_terms = match terms.checked_add(1) {
        Some(value) => value,
        None => panic!("logarithm series order exceeds the u64 work bound"),
    };
    match exact::logarithm::log_interval(&u.to_q(), kernel_terms) {
        exact::opt::Opt::Some { value } => (value.lower, value.upper),
        exact::opt::Opt::None => {
            unreachable!("a positive canonical rational has a logarithm interval")
        }
    }
}
