//! Push forward ONE distribution on a published fixing through every claim reading it.
//! The joint atoms are the refinement of their payout partitions, never the Cartesian
//! product of independently priced claims. All statements here belong to K, not Γ.
pub(in crate::outcome) mod conditional;
pub(super) mod cross;
mod lognormal;
pub use lognormal::Lognormal;

use super::{
    credal::{At, Law},
    observation::{
        grid_q, grid_q_cached, q_f64, up_grid, Calibrated, ClaimRegions, LinearPayoff, Program,
        Refusal, Series, GRID,
    },
    Resolution,
};
use exact::num::{Cmp, Int, PosMag, PosQ, Sign, Q};
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap};
use std::sync::{Arc, OnceLock};
use view::{encoding::Encoded, Key};

/// One boundary of a CDF box on the exact `2^-60` integer grid (`0..=GRID`). Entry i is the CDF
/// immediately before elementary cell i. Separate left and right limits preserve atoms, including
/// those introduced by rounding, with zero big-integer rational allocations in the hot path.
struct Distribution {
    edges: Vec<(u64, u64)>,
    arbitrary: u64,
}

impl Distribution {
    fn of_with_rounding(
        knots: &[Q],
        calibrated: &Calibrated,
        rounding: Option<view::terms::FixingRounding>,
    ) -> Result<Self, Refusal> {
        let mut edges = Vec::with_capacity(2 * knots.len() + 2);
        edges.push((0, 0));
        for knot in knots {
            edges.push(recorded_below_with_rounding(calibrated, rounding, knot, true)?);
            edges.push(recorded_below_with_rounding(calibrated, rounding, knot, false)?);
        }
        edges.push((GRID, GRID));
        // Intersect with CDF monotonicity, never truncate a contradiction to zero width.
        let mut floor = 0u64;
        for (low, _) in &mut edges {
            if *low < floor {
                *low = floor;
            } else {
                floor = *low;
            }
        }
        let mut arbitrary = calibrated.arbitrary_mass_grid();
        let mut ceiling = GRID;
        for (low, high) in edges.iter_mut().rev() {
            if *high > ceiling {
                *high = ceiling;
            } else {
                ceiling = *high;
            }
            if *low > ceiling {
                return Err("inconsistent fixing CDF");
            }
            // Only reclaim the mass common to all unresolved CDF bands after
            // rounding and monotonicity. A realized crossing has no such band.
            if *high != 0 && *low != GRID {
                let width = *high - *low;
                if width < arbitrary {
                    arbitrary = width;
                }
            }
        }
        Ok(Self { edges, arbitrary })
    }

    fn of(knots: &[Q], calibrated: &Calibrated) -> Result<Self, Refusal> {
        Self::of_with_rounding(knots, calibrated, None)
    }

    /// The same arbitrary draw cannot be below L and above R. The structured
    /// CDF at L is at most high(L) - arbitrary. A deterministic endpoint
    /// already gives the one-sided bound with the uncertainty counted once.
    fn interval(&self, start: usize, end: usize) -> u64 {
        let left = self.edges[start].1;
        let right = self.edges[end].0;
        if left == 0 || right == GRID {
            return right - left;
        }
        let diff = i128::from(right) - i128::from(left) + i128::from(self.arbitrary);
        if diff <= 0 {
            0
        } else {
            u64::try_from(diff).expect("CDF interval fits u64")
        }
    }

    /// Sweep the possible mass across consecutive runs. Disconnected intervals share a
    /// probability budget: compute the upper bound from the forced mass of the complement.
    /// Between i and j, at least max(0, F_lo(j) - F_hi(i)) has to occur, even when the
    /// conditional variance yielding F_lo(j) lies strictly inside the model's domain.
    fn forced(&self, mut holds: impl FnMut(usize) -> bool) -> u128 {
        let mut mass = 0u128;
        let mut i = 0;
        while i + 1 < self.edges.len() {
            if !holds(i) {
                i += 1;
                continue;
            }
            let start = i;
            i += 1;
            while i + 1 < self.edges.len() && holds(i) {
                i += 1;
            }
            mass += u128::from(self.interval(start, i));
        }
        mass
    }
}

pub(super) type GridBound = (Resolution, (u64, u64));

// classified(wire_fact): Decimal64 finest supported exponent magnitude 10^-18..10^18.
const DECIMAL_EXPONENT_LIMIT: usize = 18;

fn recorded_below_with_rounding(
    calibrated: &Calibrated,
    rounding: Option<view::terms::FixingRounding>,
    k: &Q,
    strict: bool,
) -> Result<(u64, u64), Refusal> {
    let Some(round) = rounding.filter(|_| calibrated.law.program.rounding.is_none()) else {
        return calibrated.recorded_below_grid(k, strict);
    };
    let (boundary, exclude_tie) = round.boundary(k, strict);
    match exclude_tie {
        Some(ex) => calibrated.recorded_below_grid(&boundary, ex),
        None => {
            let (lo_s, _) = calibrated.recorded_below_grid(&boundary, true)?;
            let (_, hi_ns) = calibrated.recorded_below_grid(&boundary, false)?;
            Ok((lo_s, hi_ns))
        }
    }
}

fn int_to_i128(v: &Int) -> i128 {
    match v {
        Int::Zero => 0,
        Int::Of { sign, mag } => {
            let m = mag.as_mag();
            let lo = u128::from(m.limb_at(0));
            let hi = if m.limb_len() > 1 {
                u128::from(m.limb_at(1))
            } else {
                0
            };
            // classified(wire_fact): 64-bit word width for two-limb u128 assembly.
            let combined = lo | (hi << 64);
            let val = i128::try_from(combined).expect("grid integer fits i128");
            match sign {
                Sign::Pos => val,
                Sign::Neg => -val,
            }
        }
    }
}

fn q_floor_grid(val: &Q) -> i128 {
    int_to_i128(&val.mul(&Q::from_u64(GRID)).floored().floor)
}

fn q_ceil_grid(val: &Q) -> i128 {
    -int_to_i128(&val.neg().mul(&Q::from_u64(GRID)).floored().floor)
}

fn compact_positive_q(v: f64) -> Option<Q> {
    if !v.is_finite() || v <= 0.0 {
        return None;
    }
    let text = format!("{v:.4e}");
    exact::decimal::read(
        text.as_bytes(),
        exact::decimal::Exponents::UpTo {
            greatest: DECIMAL_EXPONENT_LIMIT,
        },
    )
    .filter(Q::is_positive)
}

#[derive(Clone)]
struct AdaptiveSeg {
    slack: u128,
    a: Q,
    b: Q,
    fa_lo: u64,
    fa_hi: u64,
    fb_lo: u64,
    fb_hi: u64,
}

impl PartialEq for AdaptiveSeg {
    fn eq(&self, other: &Self) -> bool {
        self.slack == other.slack
    }
}

impl Eq for AdaptiveSeg {}

impl PartialOrd for AdaptiveSeg {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for AdaptiveSeg {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.slack.cmp(&other.slack)
    }
}

type LinearGridBounds = (Q, (u64, u64));

/// Exact cap-free adaptive outward Riemann–Stieltjes / Abel-summation bounds over
/// `{Determined(0), Determined(U)}` for a bounded piecewise-affine [`LinearPayoff`].
/// Splits sloped sub-intervals at exact rational midpoints strictly until discretization slack
/// drops below the distribution's own irreducible CDF-box/measurement uncertainty (zero fixed
/// bin cap; zero splits on resolved fixings or zero-mass tails; 100% outward-sound at every step).
fn adaptive_linear_bounds_grid(
    linear: &LinearPayoff,
    calibrated: &Calibrated,
    error_f64: f64,
) -> Result<Option<LinearGridBounds>, Refusal> {
    let Some((upper, upper_pos)) = linear.upper.as_ref().and_then(|u| match u {
        Q::Of { sign: Sign::Pos, size } => Some((u, size)),
        Q::Zero | Q::Of { .. } => None,
    }) else {
        return Ok(None);
    };
    let error = i128::from(up_grid(error_f64)) + i128::from(up_grid(calibrated.measurement()));
    let full = i128::from(GRID);
    let norm = |v: &Q| -> Q { v.max(&Q::zero()).min(upper).over(Sign::Pos, upper_pos) };

    // Exact resolved fixing: zero quadrature needed, exact rational payoff evaluated directly.
    if let Some(raw_mean) = calibrated.exact_fixing()? {
        let round = linear.rounding.or(calibrated.law.program.rounding);
        let (v1, v2) = match round {
            Some(r) => r.apply(&raw_mean),
            None => (raw_mean, None),
        };
        let p1 = linear.eval_point(&v1);
        let (mut lo_raw, mut hi_raw) = (p1.clone(), p1);
        if let Some(alt) = v2 {
            let p2 = linear.eval_point(&alt);
            lo_raw = lo_raw.min(&p2);
            hi_raw = hi_raw.max(&p2);
        }
        let (lo_b, hi_b) = linear.range_with_bases(&lo_raw, &hi_raw);
        let lo = u64::try_from((q_floor_grid(&norm(&lo_b)) - error).clamp(0, full))
            .expect("grid bound");
        let hi = u64::try_from((q_ceil_grid(&norm(&hi_b)) + error).clamp(0, full))
            .expect("grid bound");
        return Ok(Some((upper.clone(), (lo, hi))));
    }

    let base_knots = linear.base_knots();
    let base_dist = Distribution::of_with_rounding(&base_knots, calibrated, linear.rounding)?;
    // classified(wire_fact): exact midpoint divisor 2.
    let two = PosQ::whole(PosMag::from_u64(2).expect("positive"));
    let ramp_slack = |a: &Q, b: &Q, fa_lo: u64, fb_hi: u64| -> u128 {
        if fb_hi <= fa_lo {
            return 0;
        }
        let vl = linear.eval_right_limit(a);
        let vr = linear.eval_left_limit(b);
        let diff = norm(&vl.max(&vr)).sub(&norm(&vl.min(&vr)));
        let mass = u128::from(fb_hi - fa_lo);
        let diff_grid = u128::try_from(q_ceil_grid(&diff).max(0)).expect("nonneg grid");
        diff_grid.mul_div_grid_ceil(mass)
    };

    let mut extra_knots = Vec::new();
    let mut heap: BinaryHeap<AdaptiveSeg> = BinaryHeap::new();
    let mut total_disc_slack = 0u128;
    for (idx, a) in base_knots.iter().enumerate() {
        let Some(b) = base_knots.get(idx + 1) else {
            break;
        };
        if linear.slope_on_interval(Some(a)).is_zero() {
            continue;
        }
        // In `base_dist`, `edges[2 * idx + 2]` is `P(X <= a)` and `edges[2 * idx + 3]` is `P(X < b)`.
        let (fa_lo, fa_hi) = base_dist.edges[2 * idx + 2];
        let (fb_lo, fb_hi) = base_dist.edges[2 * idx + 3];
        let slack = ramp_slack(a, b, fa_lo, fb_hi);
        if slack > 0 {
            total_disc_slack += slack;
            heap.push(AdaptiveSeg {
                slack,
                a: a.clone(),
                b: b.clone(),
                fa_lo,
                fa_hi,
                fb_lo,
                fb_hi,
            });
        }
    }

    // Endogenous target slack driven strictly by the distribution's own irreducible uncertainty:
    // measurement/authority error + CDF-box arbitrary mass (or 2^-12 of the unit interval only
    // when both are identically zero on an exact synthetic distribution).
    let irreducible = u128::try_from(error.max(0))
        .expect("nonneg")
        .max(u128::from(base_dist.arbitrary));
    // classified(estimated_band): refine discretization slack strictly below 1/16 of irreducible
    // error, or 2^-12 (~0.024% of payout cap) when irreducible error is identically zero.
    let target_slack = if irreducible > 0 {
        (irreducible >> 4).max(1)
    } else {
        u128::from(GRID >> 12)
    };

    while total_disc_slack > target_slack {
        let Some(seg) = heap.pop() else {
            break;
        };
        total_disc_slack -= seg.slack;
        if seg.slack == 0 {
            break;
        }
        let mid = seg.a.add(&seg.b).over(Sign::Pos, &two);
        if q_f64(&mid) == q_f64(&seg.a) || q_f64(&mid) == q_f64(&seg.b) {
            continue;
        }
        let (ml_lo_raw, ml_hi_raw) =
            recorded_below_with_rounding(calibrated, linear.rounding, &mid, true)?;
        let (mr_lo_raw, mr_hi_raw) =
            recorded_below_with_rounding(calibrated, linear.rounding, &mid, false)?;
        let ml_lo = ml_lo_raw.max(seg.fa_lo).min(seg.fb_lo);
        let ml_hi = ml_hi_raw.max(seg.fa_hi).min(seg.fb_hi);
        let mr_lo = mr_lo_raw.max(ml_lo).min(seg.fb_lo);
        let mr_hi = mr_hi_raw.max(ml_hi).min(seg.fb_hi);
        extra_knots.push(mid.clone());
        let left_slack = ramp_slack(&seg.a, &mid, seg.fa_lo, ml_hi);
        if left_slack > 0 {
            total_disc_slack += left_slack;
            heap.push(AdaptiveSeg {
                slack: left_slack,
                a: seg.a,
                b: mid.clone(),
                fa_lo: seg.fa_lo,
                fa_hi: seg.fa_hi,
                fb_lo: ml_lo,
                fb_hi: ml_hi,
            });
        }
        let right_slack = ramp_slack(&mid, &seg.b, mr_lo, seg.fb_hi);
        if right_slack > 0 {
            total_disc_slack += right_slack;
            heap.push(AdaptiveSeg {
                slack: right_slack,
                a: mid,
                b: seg.b,
                fa_lo: mr_lo,
                fa_hi: mr_hi,
                fb_lo: seg.fb_lo,
                fb_hi: seg.fb_hi,
            });
        }
    }

    let mut knots = base_knots;
    knots.extend(extra_knots);
    knots.sort_by(order);
    knots.dedup();
    let dist = Distribution::of_with_rounding(&knots, calibrated, linear.rounding)?;

    // Build exact normalized `[a_i, b_i] ⊆ [0, 1]` per elementary cell `0..(2*knots.len() + 1)`.
    let cell_count = 2 * knots.len() + 1;
    let mut ranges: Vec<(Q, Q)> = Vec::with_capacity(cell_count);
    if linear.slope_on_interval(None).is_zero() {
        let v = match knots.first() {
            Some(first) => linear.eval_left_limit(first),
            None => Q::zero(),
        };
        let (lo_b, hi_b) = linear.range_with_bases(&v, &v);
        ranges.push((norm(&lo_b), norm(&hi_b)));
    } else {
        ranges.push((Q::zero(), Q::one()));
    }
    for (idx, k) in knots.iter().enumerate() {
        let at_v = linear.eval_point(k);
        let (lo_pt, hi_pt) = linear.range_with_bases(&at_v, &at_v);
        ranges.push((norm(&lo_pt), norm(&hi_pt)));
        if linear.slope_on_interval(Some(k)).is_zero() {
            let v = linear.eval_right_limit(k);
            let (lo_r, hi_r) = linear.range_with_bases(&v, &v);
            ranges.push((norm(&lo_r), norm(&hi_r)));
        } else if let Some(next_k) = knots.get(idx + 1) {
            let vl = linear.eval_right_limit(k);
            let vr = linear.eval_left_limit(next_k);
            let (lo_r, hi_r) = linear.range_with_bases(&vl.min(&vr), &vl.max(&vr));
            ranges.push((norm(&lo_r), norm(&hi_r)));
        } else {
            ranges.push((Q::zero(), Q::one()));
        }
    }

    // Exact Abel summation (summation by parts) over the monotone CDF box `[L_k, H_k]`:
    //   sum_{i=0}^{N-1} c_i (F_{i+1} - F_i) = c_{N-1} + sum_{k=1}^{N-1} (c_{k-1} - c_k) F_k.
    // Sound for BOTH monotone and non-monotone payoffs, exact/attained on monotone ramps.
    let grid_q_den = PosQ::whole(PosMag::from_u64(GRID).expect("positive"));
    let mut p_lo = ranges[cell_count - 1].0.clone();
    let mut p_hi = ranges[cell_count - 1].1.clone();
    for k in 1..cell_count {
        let (lo_k, hi_k) = dist.edges[k];
        let da = ranges[k - 1].0.sub(&ranges[k].0);
        if !da.is_zero() {
            let f_edge = if da.is_positive() { lo_k } else { hi_k };
            let fk = Q::from_u64(f_edge).over(Sign::Pos, &grid_q_den);
            p_lo = p_lo.add(&da.mul(&fk));
        }
        let db = ranges[k - 1].1.sub(&ranges[k].1);
        if !db.is_zero() {
            let f_edge = if db.is_positive() { hi_k } else { lo_k };
            let fk = Q::from_u64(f_edge).over(Sign::Pos, &grid_q_den);
            p_hi = p_hi.add(&db.mul(&fk));
        }
    }
    let lo_grid = u64::try_from((q_floor_grid(&p_lo) - error).clamp(0, full)).expect("grid bound");
    let hi_grid = u64::try_from((q_ceil_grid(&p_hi) + error).clamp(0, full)).expect("grid bound");
    let lo_grid = lo_grid.min(hi_grid);
    Ok(Some((upper.clone(), (lo_grid, hi_grid))))
}

trait MulDivGrid {
    fn mul_div_grid_ceil(self, other: u128) -> u128;
}

impl MulDivGrid for u128 {
    fn mul_div_grid_ceil(self, other: u128) -> u128 {
        // Both `self` and `other` are <= GRID = 2^60, so `self * other <= 2^120 < u128::MAX`.
        // Exact ceiling `(self * other + GRID - 1) / GRID` with zero overflow.
        let grid = u128::from(GRID);
        let prod = self.checked_mul(other).expect("grid product fits u128");
        prod.div_ceil(grid)
    }
}

enum PayoffCeiling {
    Finite(Q),
    Unbounded,
}

impl PayoffCeiling {
    fn le_q(&self, target: &Q) -> bool {
        match self {
            Self::Finite(v) => v.compare(target) != Cmp::Greater,
            Self::Unbounded => false,
        }
    }

    fn is_zero(&self) -> bool {
        match self {
            Self::Finite(v) => v.is_zero(),
            Self::Unbounded => false,
        }
    }
}

/// Emit exact multi-milestone Local-Jensen + Stochastic-Dominance credal laws for any sloped
/// [`LinearPayoff`] (both bounded `upper = Some(U)` and unbounded nonnegative `upper = None`),
/// eliminating 2-point `{0, U}` artificial variance while preserving 100% outward soundness.
pub(super) fn push_linear_laws(
    linear: &LinearPayoff,
    claims: &[(String, Key)],
    calibrated: &Calibrated,
    error_f64: f64,
    laws: &mut Vec<Law>,
    q_cache: &mut HashMap<u64, Q>,
) -> Result<bool, Refusal> {
    if claims.is_empty() {
        return Ok(false);
    }
    let error = i128::from(up_grid(error_f64)) + i128::from(up_grid(calibrated.measurement()));
    let full = i128::from(GRID);
    if error >= full {
        return Ok(false);
    }

    // 1. Resolved exact fixing: zero approximation, zero truncation slack.
    if let Some(raw_mean) = calibrated.exact_fixing()? {
        let round = linear.rounding.or(calibrated.law.program.rounding);
        let (v1, v2) = match round {
            Some(r) => r.apply(&raw_mean),
            None => (raw_mean, None),
        };
        let mut admitted = vec![linear.eval_point(&v1)];
        if let Some(alt) = v2 {
            admitted.push(linear.eval_point(&alt));
        }
        if let Some(d) = &linear.delayed {
            admitted.push(d.clone());
        }
        if let Some((d_lo, d_hi)) = &linear.determination {
            admitted.push(d_lo.clone());
            admitted.push(d_hi.clone());
        }
        admitted.sort_by(order);
        admitted.dedup();
        let lower = u64::try_from((full - error).clamp(0, full)).expect("grid bound");
        if lower == 0 {
            return Ok(false);
        }
        let lower_q = grid_q_cached(lower, q_cache);
        if let [only] = admitted.as_slice() {
            for (origin, listing) in claims {
                laws.push(Law::World {
                    at: Arc::from([(
                        origin.clone(),
                        listing.clone(),
                        Resolution::Determined(only.clone()),
                    )]),
                    lower: lower_q.clone(),
                    upper: Q::one(),
                });
            }
        } else {
            let rows: Vec<Vec<Option<Resolution>>> = admitted
                .into_iter()
                .map(|y| vec![Some(Resolution::Determined(y))])
                .collect();
            for (_, listing) in claims {
                laws.push(Law::Rows {
                    claims: vec![listing.clone()],
                    rows: rows.clone(),
                    lower: lower_q.clone(),
                });
            }
        }
        return Ok(true);
    }

    // 2. Endogenous adaptive CDF-mass × payoff-spacing milestone placement derived strictly from
    // `Calibrated`'s own CDF box (zero fixed quantile array, zero ±3σ cutoff, zero hardcoded
    // dollar caps). Expands by exact dyadic steps until both tails drop below the irreducible
    // uncertainty, then bisects highest `(payoff_gap * probability_mass)` segments adaptively.
    let base_knots = linear.base_knots();
    let base_dist = Distribution::of_with_rounding(&base_knots, calibrated, linear.rounding)?;
    let irreducible = u128::try_from(error.max(0))
        .expect("nonneg")
        .max(u128::from(base_dist.arbitrary));
    // classified(estimated_band): tail cutoff at 1/8 of irreducible uncertainty (or 2^-10 when 0).
    let tail_tol: u64 = if irreducible > 0 {
        u64::try_from((irreducible >> 3).max(1)).expect("fits u64")
    } else {
        GRID >> 10
    };
    // `Stratum::calibrated` always reserves `jump = arbitrary_mass_grid()` on both tails
    // (`c_lo = (1 - jump) * lo`, `c_hi = (1 - jump) * hi + jump`), so `GRID - f_lo >= jump_grid`
    // and `f_hi >= jump_grid` hold for every finite `x`. Measure remaining structured tail mass
    // strictly above `jump_grid` (plus a flat-improvement guard once past the median so empirical
    // breach slack can never drive doubling/halving toward extreme 10^308 / 10^-308 exponents).
    let jump_grid = calibrated.arbitrary_mass_grid();
    let tail_ceiling = jump_grid.min(GRID - tail_tol) + tail_tol;
    // classified(wire_fact): exact dyadic midpoint / doubling factor 2.
    let two_q = Q::from_u64(2);
    // classified(wire_fact): exact midpoint divisor 2.
    let two_pos = PosQ::whole(PosMag::from_u64(2).expect("positive"));

    let mut sample_x = base_knots.clone();
    // Bracket the active support `[x_lo, x_hi]` dynamically from `Calibrated`'s own CDF.
    let mut active_lo: Option<Q> = None;
    let mut active_hi: Option<Q> = None;
    if let Some((center, _)) = calibrated.support_scale() {
        if let Some(c_q) = compact_positive_q(center) {
            sample_x.push(c_q.clone());
            // Expand upward by exact powers of 2 until remaining structured tail <= `tail_tol`.
            let mut hi = c_q.clone();
            let (mut prev_f_lo, _) =
                recorded_below_with_rounding(calibrated, linear.rounding, &hi, false)?;
            loop {
                if GRID - prev_f_lo <= tail_ceiling {
                    break;
                }
                let next = hi.mul(&two_q);
                if !q_f64(&next).is_finite() || q_f64(&next) == q_f64(&hi) {
                    break;
                }
                let (next_f_lo, _) =
                    recorded_below_with_rounding(calibrated, linear.rounding, &next, false)?;
                let flat_tail = prev_f_lo > (GRID >> 1)
                    && next_f_lo <= prev_f_lo.min(GRID - tail_tol) + tail_tol;
                hi = next;
                prev_f_lo = next_f_lo;
                if flat_tail {
                    break;
                }
            }
            // Expand downward by exact halves until remaining structured left tail <= `tail_tol`.
            let mut lo = c_q;
            let (_, mut prev_f_hi) =
                recorded_below_with_rounding(calibrated, linear.rounding, &lo, true)?;
            loop {
                if prev_f_hi <= tail_ceiling {
                    break;
                }
                let next = lo.over(Sign::Pos, &two_pos);
                if !q_f64(&next).is_finite() || q_f64(&next) <= 0.0 || q_f64(&next) == q_f64(&lo) {
                    break;
                }
                let (_, next_f_hi) =
                    recorded_below_with_rounding(calibrated, linear.rounding, &next, true)?;
                let flat_tail = prev_f_hi < (GRID >> 1)
                    && prev_f_hi <= next_f_hi.min(GRID - tail_tol) + tail_tol;
                lo = next;
                prev_f_hi = next_f_hi;
                if flat_tail {
                    break;
                }
            }
            sample_x.push(lo.clone());
            sample_x.push(hi.clone());
            active_lo = Some(lo);
            active_hi = Some(hi);
        }
    }

    // Build initial sloped intervals clipped to active support `[active_lo, active_hi]` for
    // unbounded rays, keeping full contractual `[k_i, k_{i+1}]` for bounded sloped pieces.
    let mut initial_knots = base_knots.clone();
    if let Some(lo) = &active_lo {
        initial_knots.push(lo.clone());
    }
    if let Some(hi) = &active_hi {
        initial_knots.push(hi.clone());
    }
    initial_knots.sort_by(order);
    initial_knots.dedup();

    // Scale payoff for dimensionless `(gap / scale_payoff) * mass` priority scoring:
    let scale_payoff = match &linear.upper {
        Some(u) if u.is_positive() => u.clone(),
        Some(_) | None => {
            let mut best = Q::zero();
            for x in &initial_knots {
                if !matches!(linear.domain, exact::certificate::UnderlyingDomain::NonNegative)
                    || !x.is_negative()
                {
                    best = best.max(&linear.eval_point(x));
                }
            }
            if best.is_positive() {
                best
            } else {
                Q::one()
            }
        }
    };
    let scale_pos = match &scale_payoff {
        Q::Of { sign: Sign::Pos, size } => size.clone(),
        Q::Zero | Q::Of { .. } => PosQ::one(),
    };
    let seg_slack = |a: &Q, b: &Q, fa_lo: u64, fb_hi: u64| -> u128 {
        if fb_hi <= fa_lo {
            return 0;
        }
        let vl = linear.eval_right_limit(a).max(&Q::zero());
        let vr = linear.eval_left_limit(b).max(&Q::zero());
        let diff = vl.max(&vr).sub(&vl.min(&vr)).over(Sign::Pos, &scale_pos).min(&Q::one());
        let mass = u128::from(fb_hi - fa_lo);
        let diff_grid = u128::try_from(q_ceil_grid(&diff).max(0)).expect("nonneg grid");
        diff_grid.mul_div_grid_ceil(mass)
    };

    let init_dist = Distribution::of_with_rounding(&initial_knots, calibrated, linear.rounding)?;
    let mut heap: BinaryHeap<AdaptiveSeg> = BinaryHeap::new();
    for (idx, a) in initial_knots.iter().enumerate() {
        let Some(b) = initial_knots.get(idx + 1) else {
            break;
        };
        if matches!(linear.domain, exact::certificate::UnderlyingDomain::NonNegative)
            && a.is_negative()
        {
            continue;
        }
        if linear.slope_on_interval(Some(a)).is_zero() {
            continue;
        }
        let (fa_lo, fa_hi) = init_dist.edges[2 * idx + 2];
        let (fb_lo, fb_hi) = init_dist.edges[2 * idx + 3];
        let slack = seg_slack(a, b, fa_lo, fb_hi);
        if slack > 0 {
            heap.push(AdaptiveSeg {
                slack,
                a: a.clone(),
                b: b.clone(),
                fa_lo,
                fa_hi,
                fb_lo,
                fb_hi,
            });
        }
    }

    // Adaptively refine the highest `(payoff_gap * probability_mass)` segments until each
    // individual segment's discretization slack drops below the distribution's own irreducible
    // uncertainty (or `2^-6` of unit payoff when irreducible error is identically zero), keeping
    // WorldDomain discrete milestone cardinality compact while concentrating precision where mass
    // actually sits.
    let seg_floor = u128::from(GRID >> 7);
    // classified(estimated_band): per-segment milestone slack tolerance relative to irreducible uncertainty.
    let seg_target: u128 = if irreducible > 0 {
        (irreducible >> 2).max(seg_floor)
    } else {
        u128::from(GRID >> 6)
    };
    while let Some(seg) = heap.pop() {
        if seg.slack <= seg_target {
            break;
        }
        let raw_mid = seg.a.add(&seg.b).over(Sign::Pos, &two_pos);
        let mid = match compact_positive_q(q_f64(&raw_mid)) {
            Some(c)
                if c.compare(&seg.a) == Cmp::Greater && c.compare(&seg.b) == Cmp::Less =>
            {
                c
            }
            Some(_) | None => raw_mid,
        };
        if q_f64(&mid) == q_f64(&seg.a) || q_f64(&mid) == q_f64(&seg.b) {
            continue;
        }
        let (ml_lo_raw, ml_hi_raw) =
            recorded_below_with_rounding(calibrated, linear.rounding, &mid, true)?;
        let (mr_lo_raw, mr_hi_raw) =
            recorded_below_with_rounding(calibrated, linear.rounding, &mid, false)?;
        let ml_lo = ml_lo_raw.max(seg.fa_lo).min(seg.fb_lo);
        let ml_hi = ml_hi_raw.max(seg.fa_hi).min(seg.fb_hi);
        let mr_lo = mr_lo_raw.max(ml_lo).min(seg.fb_lo);
        let mr_hi = mr_hi_raw.max(ml_hi).min(seg.fb_hi);
        sample_x.push(mid.clone());
        let left_slack = seg_slack(&seg.a, &mid, seg.fa_lo, ml_hi);
        if left_slack > seg_target {
            heap.push(AdaptiveSeg {
                slack: left_slack,
                a: seg.a,
                b: mid.clone(),
                fa_lo: seg.fa_lo,
                fa_hi: seg.fa_hi,
                fb_lo: ml_lo,
                fb_hi: ml_hi,
            });
        }
        let right_slack = seg_slack(&mid, &seg.b, mr_lo, seg.fb_hi);
        if right_slack > seg_target {
            heap.push(AdaptiveSeg {
                slack: right_slack,
                a: mid,
                b: seg.b,
                fa_lo: mr_lo,
                fa_hi: mr_hi,
                fb_lo: seg.fb_lo,
                fb_hi: seg.fb_hi,
            });
        }
    }

    let mut milestones: Vec<Q> = vec![Q::zero()];
    if let Some(upper) = &linear.upper {
        milestones.push(upper.clone());
    }
    if let Some(d) = &linear.delayed {
        milestones.push(d.clone());
    }
    if let Some((d_lo, d_hi)) = &linear.determination {
        milestones.push(d_lo.clone());
        milestones.push(d_hi.clone());
    }
    for x in &sample_x {
        if matches!(linear.domain, exact::certificate::UnderlyingDomain::NonNegative)
            && x.is_negative()
        {
            continue;
        }
        let mut y = linear.eval_point(x).max(&Q::zero());
        if let Some(upper) = &linear.upper {
            y = y.min(upper);
        }
        milestones.push(y);
    }
    milestones.sort_by(order);
    milestones.dedup();
    if milestones.len() <= 1 {
        return Ok(false);
    }

    // 3. Exact rational inverse crossings `f(x) == y_j` across every sloped piece + base knots.
    let mut all_knots = base_knots;
    for y in &milestones {
        all_knots.extend(linear.inverse_crossings(y));
    }
    all_knots.sort_by(order);
    all_knots.dedup();
    let dist = Distribution::of_with_rounding(&all_knots, calibrated, linear.rounding)?;

    // 4. Exact per-cell `[cell_lo, cell_hi]` payoff range across nominal + fallback bases.
    let cell_count = 2 * all_knots.len() + 1;
    let mut cell_lo: Vec<Q> = Vec::with_capacity(cell_count);
    let mut cell_hi: Vec<PayoffCeiling> = Vec::with_capacity(cell_count);

    let left_slope = linear.slope_on_interval(None);
    if left_slope.is_zero() {
        let v = match all_knots.first() {
            Some(first) => linear.eval_left_limit(first),
            None => Q::zero(),
        };
        let (lo_b, hi_b) = linear.range_with_bases(&v, &v);
        cell_lo.push(lo_b);
        cell_hi.push(PayoffCeiling::Finite(hi_b));
    } else if let Some(upper) = &linear.upper {
        cell_lo.push(Q::zero());
        cell_hi.push(PayoffCeiling::Finite(upper.clone()));
    } else {
        cell_lo.push(Q::zero());
        cell_hi.push(PayoffCeiling::Unbounded);
    }

    for (idx, k) in all_knots.iter().enumerate() {
        let at_v = linear.eval_point(k);
        let (lo_pt, hi_pt) = linear.range_with_bases(&at_v, &at_v);
        cell_lo.push(lo_pt);
        cell_hi.push(PayoffCeiling::Finite(hi_pt));

        let interval_slope = linear.slope_on_interval(Some(k));
        if interval_slope.is_zero() {
            let v = linear.eval_right_limit(k);
            let (lo_r, hi_r) = linear.range_with_bases(&v, &v);
            cell_lo.push(lo_r);
            cell_hi.push(PayoffCeiling::Finite(hi_r));
        } else if let Some(next_k) = all_knots.get(idx + 1) {
            let vl = linear.eval_right_limit(k);
            let vr = linear.eval_left_limit(next_k);
            let (lo_r, hi_r) = linear.range_with_bases(&vl.min(&vr), &vl.max(&vr));
            cell_lo.push(lo_r);
            cell_hi.push(PayoffCeiling::Finite(hi_r));
        } else if interval_slope.is_positive() {
            // Unbounded right ray `(k_last, +inf)` with positive slope: `f(x) > f(k_last^+)` everywhere.
            let vl = linear.eval_right_limit(k);
            let (lo_r, _) = linear.range_with_bases(&vl, &vl);
            cell_lo.push(lo_r);
            cell_hi.push(PayoffCeiling::Unbounded);
        } else {
            cell_lo.push(Q::zero());
            cell_hi.push(PayoffCeiling::Unbounded);
        }
    }

    // 5. Emit exact cumulative survival bounds `P(Y >= y_j) >= forced_ge - error` (`j = 1..k`),
    //    exact cumulative CDF bounds `P(Y <= y_j) >= forced_le - error` (`j = 0..k-1`, bounded only),
    //    and exact worthless-expiry bound `P(Y == 0)` for unbounded claims.
    let mut emitted = false;
    let unique_listings: BTreeSet<Key> = claims.iter().map(|(_, k)| k.clone()).collect();
    let mut first_survival_lower = 0u64;

    for j in 1..milestones.len() {
        let target = &milestones[j];
        let forced_ge = i128::try_from(
            dist.forced(|c| cell_lo[c].compare(target) != Cmp::Less),
        )
        .expect("grid mass fits i128");
        let lower = u64::try_from((forced_ge - error).clamp(0, full)).expect("grid bound");
        if j == 1 {
            first_survival_lower = lower;
        }
        if lower > 0 {
            let rows: Vec<Vec<Option<Resolution>>> = milestones[j..]
                .iter()
                .map(|y| vec![Some(Resolution::Determined(y.clone()))])
                .collect();
            let lower_q = grid_q_cached(lower, q_cache);
            for listing in &unique_listings {
                laws.push(Law::Rows {
                    claims: vec![listing.clone()],
                    rows: rows.clone(),
                    lower: lower_q.clone(),
                });
            }
            emitted = true;
        }
    }

    if linear.upper.is_some() {
        for j in 0..(milestones.len() - 1) {
            let target = &milestones[j];
            let forced_le =
                i128::try_from(dist.forced(|c| cell_hi[c].le_q(target)))
                    .expect("grid mass fits i128");
            let lower = u64::try_from((forced_le - error).clamp(0, full)).expect("grid bound");
            if lower > 0 {
                let rows: Vec<Vec<Option<Resolution>>> = milestones[..=j]
                    .iter()
                    .map(|y| vec![Some(Resolution::Determined(y.clone()))])
                    .collect();
                let lower_q = grid_q_cached(lower, q_cache);
                for listing in &unique_listings {
                    laws.push(Law::Rows {
                        claims: vec![listing.clone()],
                        rows: rows.clone(),
                        lower: lower_q.clone(),
                    });
                }
                emitted = true;
            }
        }
    } else {
        // Unbounded nonnegative award (`upper == None`): emit exact flat-wing `Y == 0` probability
        // without imposing any artificial upper cap on the positive tail.
        let forced_zero =
            i128::try_from(dist.forced(|c| cell_hi[c].is_zero())).expect("grid mass fits i128");
        let lower_zero = u64::try_from((forced_zero - error).clamp(0, full)).expect("grid bound");
        let upper_zero = GRID - first_survival_lower;
        if lower_zero > 0 || upper_zero < GRID {
            let lower_zero = lower_zero.min(upper_zero);
            let lo_q = grid_q_cached(lower_zero, q_cache);
            let hi_q = grid_q_cached(upper_zero, q_cache);
            for (origin, listing) in claims {
                laws.push(Law::World {
                    at: Arc::from([(
                        origin.clone(),
                        listing.clone(),
                        Resolution::Determined(Q::zero()),
                    )]),
                    lower: lo_q.clone(),
                    upper: hi_q.clone(),
                });
            }
            emitted = true;
        }
    }
    Ok(emitted)
}

pub(super) fn marginal_grid(
    regions: &ClaimRegions,
    calibrated: &Calibrated,
    error: f64,
) -> Result<Vec<GridBound>, Refusal> {
    if let Some(linear) = &regions.linear {
        if let Some((upper, (p_lo, p_hi))) = adaptive_linear_bounds_grid(linear, calibrated, error)?
        {
            return Ok(vec![
                (Resolution::Determined(Q::zero()), (GRID - p_hi, GRID - p_lo)),
                (Resolution::Determined(upper), (p_lo, p_hi)),
            ]);
        }
    }
    let distribution = Distribution::of(&regions.knots, calibrated)?;
    let mut distinct = Vec::new();
    for outcome in regions.cells.iter().flatten().flatten() {
        if !distinct.contains(&outcome) {
            distinct.push(outcome);
        }
    }
    // On measurement failure the entire fixing can move. Its probability bounds
    // lost mass once for any event, including both tails of a range.
    let error = i128::from(up_grid(error)) + i128::from(up_grid(calibrated.measurement()));
    let full = i128::from(GRID);
    Ok(distinct
        .into_iter()
        .map(|outcome| {
            let forced = |i: usize, matches: bool| {
                let cell = &regions.cells[i];
                !cell.is_empty()
                    && cell
                        .iter()
                        .all(|r| r.as_ref().is_some_and(|x| (x == outcome) == matches))
            };
            let forced_true = i128::try_from(distribution.forced(|i| forced(i, true)))
                .expect("grid mass fits i128");
            let forced_false = i128::try_from(distribution.forced(|i| forced(i, false)))
                .expect("grid mass fits i128");
            let lower = u64::try_from((forced_true - error).clamp(0, full)).expect("grid bound");
            let upper =
                u64::try_from((full - forced_false + error).clamp(0, full)).expect("grid bound");
            (outcome.clone(), (lower, upper))
        })
        .collect())
}

type SingleAtom = Arc<[At]>;
type MarginalAtoms = (Resolution, Vec<SingleAtom>);
pub(super) type MarginalBound<'a> = (&'a [SingleAtom], u64, u64);

pub(super) fn marginal_grid_with_atoms<'a>(
    regions: &ClaimRegions,
    atoms: &'a [MarginalAtoms],
    calibrated: &Calibrated,
    error: f64,
) -> Result<Vec<MarginalBound<'a>>, Refusal> {
    if let Some(linear) = &regions.linear {
        if let Some((upper, (p_lo, p_hi))) = adaptive_linear_bounds_grid(linear, calibrated, error)?
        {
            let zero = Resolution::Determined(Q::zero());
            let cap = Resolution::Determined(upper);
            return Ok(atoms
                .iter()
                .map(|(outcome, targets)| {
                    if *outcome == zero {
                        (targets.as_slice(), GRID - p_hi, GRID - p_lo)
                    } else if *outcome == cap {
                        (targets.as_slice(), p_lo, p_hi)
                    } else {
                        (targets.as_slice(), 0, GRID)
                    }
                })
                .collect());
        }
    }
    let distribution = Distribution::of(&regions.knots, calibrated)?;
    // On measurement failure the entire fixing can move. Its probability bounds
    // lost mass once for any event, including both tails of a range.
    let error = i128::from(up_grid(error)) + i128::from(up_grid(calibrated.measurement()));
    let full = i128::from(GRID);
    Ok(atoms
        .iter()
        .map(|(outcome, targets)| {
            let forced = |i: usize, matches: bool| {
                let cell = &regions.cells[i];
                !cell.is_empty()
                    && cell
                        .iter()
                        .all(|r| r.as_ref().is_some_and(|x| (x == outcome) == matches))
            };
            let forced_true = i128::try_from(distribution.forced(|i| forced(i, true)))
                .expect("grid mass fits i128");
            let forced_false = i128::try_from(distribution.forced(|i| forced(i, false)))
                .expect("grid mass fits i128");
            let lower = u64::try_from((forced_true - error).clamp(0, full)).expect("grid bound");
            let upper =
                u64::try_from((full - forced_false + error).clamp(0, full)).expect("grid bound");
            (targets.as_slice(), lower, upper)
        })
        .collect())
}

pub(super) fn marginal(
    regions: &ClaimRegions,
    calibrated: &Calibrated,
    error: f64,
) -> Result<Vec<super::observation::ResolutionBound>, Refusal> {
    Ok(marginal_grid(regions, calibrated, error)?
        .into_iter()
        .map(|(outcome, (lo, hi))| (outcome, (grid_q(lo), grid_q(hi))))
        .collect())
}

#[derive(Clone)]
struct Reading {
    claims: Vec<(String, Key)>,
    regions: ClaimRegions,
    error: f64,
    single_atoms: OnceLock<Vec<MarginalAtoms>>,
}

impl PartialEq for Reading {
    fn eq(&self, other: &Self) -> bool {
        self.claims == other.claims && self.regions == other.regions && self.error == other.error
    }
}

impl Reading {
    fn single_atoms(&self) -> &[MarginalAtoms] {
        self.single_atoms.get_or_init(|| {
            let mut distinct = Vec::new();
            for outcome in self.regions.cells.iter().flatten().flatten() {
                if !distinct.contains(outcome) {
                    distinct.push(outcome.clone());
                }
            }
            if let Some(linear) = &self.regions.linear {
                let zero = Resolution::Determined(Q::zero());
                if !distinct.contains(&zero) {
                    distinct.push(zero);
                }
                if let Some(upper) = &linear.upper {
                    let cap = Resolution::Determined(upper.clone());
                    if !distinct.contains(&cap) {
                        distinct.push(cap);
                    }
                }
            }
            distinct
                .into_iter()
                .map(|outcome| {
                    let targets = self
                        .claims
                        .iter()
                        .map(|(origin, key)| {
                            Arc::from([(origin.clone(), key.clone(), outcome.clone())])
                        })
                        .collect();
                    (outcome, targets)
                })
                .collect()
        })
    }
}

/// Claims on one measured statistic. Contract rounding belongs to the
/// individual reading and is pulled back before the shared draw is priced.
struct Group {
    calibrated: Calibrated,
    readings: Vec<Reading>,
    partition: OnceLock<Arc<Partition>>,
}

type GroupKey = (Series, Program);

struct Partition {
    knots: Vec<Q>,
    atoms: Vec<Atom>,
    /// True when at least one cell fixes a strict subset of readings while another reading is
    /// ambiguous (e.g. a mixed `TieOpen` + `HalfUp` exact tie). When false, every atom fixes all
    /// readings and atoms are pairwise disjoint.
    has_partial: bool,
}

type DefiniteRow = (Vec<u8>, Vec<At>, Vec<(usize, Q)>);

struct Atom {
    at: Arc<[At]>,
    intervals: Vec<(usize, usize)>,
    /// Runs of elementary cells that refute this atom (populated when `Partition::has_partial`).
    refuted: Vec<(usize, usize)>,
    /// For a strict partial atom (`assigned.len() < readings.len()`), the runs of strictly partial
    /// cells where this atom is the exact definite assignment. Empty for full atoms.
    partial_cells: Vec<(usize, usize)>,
}

impl Default for Atom {
    fn default() -> Self {
        Self {
            at: Arc::from([]),
            intervals: Vec::new(),
            refuted: Vec::new(),
            partial_cells: Vec::new(),
        }
    }
}

#[derive(Default)]
pub(super) struct Joint(BTreeMap<GroupKey, Group>);

impl Program {
    pub(super) fn measurement(&self) -> Self {
        let mut raw = self.clone();
        raw.rounding = None;
        raw
    }
}

// On the raw axis each reported knot contributes two transitions, into
// and out of equality. Coincident transitions skip unattainable prices.
// At a half tick, tie-breaking follows the fixing's declared rounding mode.
fn raw_regions(
    law: &super::observation::Law,
    regions: ClaimRegions,
) -> Result<ClaimRegions, Refusal> {
    let Some(round) = law.program.rounding else {
        return Ok(regions);
    };
    let unit = round.scale();
    let mut edges = Vec::new();
    for k in &regions.knots {
        edges.push(law.boundary(k, true)?);
        edges.push(law.boundary(k, false)?);
    }
    let mut knots = Vec::new();
    let mut cells = vec![regions.cells[0].clone()];
    let mut start = 0;
    while start < edges.len() {
        let boundary = &edges[start];
        let mut end = start + 1;
        while end < edges.len() && &edges[end] == boundary {
            end += 1;
        }
        knots.push(boundary.clone());
        let below_floor = boundary.mul(&unit.to_q()).floored().floor;
        let tie = match round.tie_excludes_below(&below_floor) {
            Some(false) => regions.cells[start].clone(),
            Some(true) => regions.cells[end].clone(),
            None => {
                let mut both = regions.cells[start].clone();
                both.extend_from_slice(&regions.cells[end]);
                both
            }
        };
        cells.push(tie);
        cells.push(regions.cells[end].clone());
        start = end;
    }
    let linear = regions.linear.map(|mut lin| {
        lin.rounding = Some(round);
        lin
    });
    Ok(ClaimRegions {
        knots,
        cells,
        linear,
    })
}

impl Joint {
    pub(super) fn add(
        &mut self,
        series: Series,
        mut calibrated: Calibrated,
        origins: &[String],
        key: Key,
        regions: ClaimRegions,
        error: f64,
    ) -> Result<(), Refusal> {
        let regions = raw_regions(&calibrated.law, regions)?;
        calibrated.law.program.rounding = None;
        let group = self
            .0
            .entry((series, calibrated.law.program.clone()))
            .and_modify(|group| group.calibrated.market.extend(&calibrated.market))
            .or_insert_with(|| Group {
                calibrated,
                readings: Vec::new(),
                partition: OnceLock::new(),
            });
        group.readings.push(Reading {
            claims: origins.iter().map(|o| (o.clone(), key.clone())).collect(),
            regions,
            error,
            single_atoms: OnceLock::new(),
        });
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn shares_partition(&self, other: &Self) -> bool {
        self.0.iter().any(|(key, group)| {
            group
                .partition
                .get()
                .zip(other.0.get(key).and_then(|g| g.partition.get()))
                .is_some_and(|(a, b)| Arc::ptr_eq(a, b))
        })
    }

    /// Compile only new or structurally changed payout partitions. The
    /// current joint holds the surviving groups, including unedited windows.
    pub(super) fn prepare(&self, previous: &Self) {
        for (key, group) in &self.0 {
            // classified(objective_output): a joint payout partition relates at least two readings.
            if group.readings.len() < 2 {
                continue;
            }
            group.partition.get_or_init(|| {
                match previous
                    .0
                    .get(key)
                    .filter(|prior| prior.readings == group.readings)
                    .and_then(|prior| prior.partition.get())
                {
                    Some(shared) => shared.clone(),
                    None => group.compile(),
                }
            });
        }
    }

    pub(super) fn replace(&mut self, series: &Series, programs: &BTreeSet<Program>, changes: Self) {
        changes.prepare(self);
        for program in programs {
            self.0.remove(&(series.clone(), program.clone()));
        }
        self.0.extend(changes.0);
    }

    pub(super) fn group_laws(
        &self,
        program: &Program,
        series: &Series,
        laws: &mut Vec<Law>,
        q_cache: &mut HashMap<u64, Q>,
    ) -> Result<(), Refusal> {
        if let Some(group) = self.0.get(&(series.clone(), program.clone())) {
            if group.readings.len() > 1 {
                group.push_forward(&group.calibrated, laws, q_cache)?;
            }
        }
        Ok(())
    }

    #[cfg(test)]
    pub(super) fn extend(self, laws: &mut Vec<Law>, mut refuse: impl FnMut(&str)) {
        let mut q_cache = HashMap::new();
        for group in self.0.into_values() {
            if group.readings.len() > 1 {
                if let Err(why) = group.push_forward(&group.calibrated, laws, &mut q_cache) {
                    refuse(why);
                }
            }
        }
    }
}

fn order(a: &Q, b: &Q) -> std::cmp::Ordering {
    match a.compare(b) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    }
}

impl Group {
    fn push_forward(
        &self,
        calibrated: &Calibrated,
        laws: &mut Vec<Law>,
        q_cache: &mut HashMap<u64, Q>,
    ) -> Result<(), Refusal> {
        let full = u128::from(GRID);
        let common = u128::from(up_grid(calibrated.measurement()));
        let error = self
            .readings
            .iter()
            .fold(common, |e, r| e + u128::from(up_grid(r.error)));
        if error >= full {
            return Err("joint fixing measurement and authority errors cover the unit interval");
        }
        let partition = self.partition.get_or_init(|| self.compile());
        let distribution = Distribution::of(&partition.knots, calibrated)?;
        let masses: Vec<u128> = partition
            .atoms
            .iter()
            .map(|atom| {
                atom.intervals.iter().fold(0u128, |sum, &(start, end)| {
                    sum + u128::from(distribution.interval(start, end))
                })
            })
            .collect();
        if !partition.has_partial {
            // Disjoint full-assignment atoms: ambiguous cells place no forced mass.
            let total: u128 = masses.iter().copied().sum();
            if total > full {
                return Err("inconsistent joint probability mass");
            }
            for (atom, mass) in partition.atoms.iter().zip(masses) {
                let lower = if mass > error {
                    u64::try_from(mass - error).expect("grid bound")
                } else {
                    0
                };
                let upper = u64::try_from((full - (total - mass) + error).min(full))
                    .expect("grid bound");
                if lower > 0 || upper < GRID {
                    laws.push(Law::World {
                        at: atom.at.clone(),
                        lower: grid_q_cached(lower, q_cache),
                        upper: grid_q_cached(upper, q_cache),
                    });
                }
            }
            return Ok(());
        }
        // Partial-tie partition: each atom (full or partial) takes its own forced lower bound
        // across every cell that forces it, and its forced upper bound from cells that refute it.
        // A strict partial atom is emitted only when its strictly partial tie cells carry positive
        // forced mass; when continuous CDF mass on singleton tie points is zero, full atoms and
        // per-claim marginals already capture every constraint without redundant rows.
        for (atom, mass) in partition.atoms.iter().zip(masses) {
            if !atom.partial_cells.is_empty() {
                let tie_mass = atom.partial_cells.iter().fold(0u128, |sum, &(start, end)| {
                    sum + u128::from(distribution.interval(start, end))
                });
                if tie_mass == 0 {
                    continue;
                }
            }
            let refuted = atom.refuted.iter().fold(0u128, |sum, &(start, end)| {
                sum + u128::from(distribution.interval(start, end))
            });
            if mass + refuted > full {
                return Err("inconsistent joint probability mass");
            }
            let lower = if mass > error {
                u64::try_from(mass - error).expect("grid bound")
            } else {
                0
            };
            let upper = u64::try_from((full - refuted + error).min(full)).expect("grid bound");
            if lower > 0 || upper < GRID {
                laws.push(Law::World {
                    at: atom.at.clone(),
                    lower: grid_q_cached(lower, q_cache),
                    upper: grid_q_cached(upper, q_cache),
                });
            }
        }
        Ok(())
    }

    fn compile(&self) -> Arc<Partition> {
        let mut knots: Vec<Q> = self
            .readings
            .iter()
            .flat_map(|r| r.regions.knots.iter().cloned())
            .collect();
        knots.sort_by(order);
        knots.dedup();
        let cells = 2 * knots.len() + 1;
        let cell_states: Vec<Vec<CellValue>> = (0..cells)
            .map(|i| self.cell_values(&knots, i))
            .collect();
        let has_partial = cell_states.iter().any(|row| {
            let fixed = row.iter().filter(|v| matches!(v, CellValue::Fixed(_))).count();
            fixed > 0 && fixed < row.len()
        });
        if !has_partial {
            let mut atoms = BTreeMap::<Vec<u8>, Atom>::new();
            // Merge adjacent identical cells before differencing their CDF
            // bounds. Ambiguous cells break the run and force no mass.
            let mut previous: Option<Vec<u8>> = None;
            let mut start = 0;
            for boundary in 0..=cells {
                let row = cell_states
                    .get(boundary)
                    .and_then(|state| self.definite_row(state));
                if previous.as_ref() == row.as_ref().map(|(id, _, _)| id) {
                    continue;
                }
                if let Some(id) = previous.take() {
                    atoms
                        .entry(id)
                        .or_default()
                        .intervals
                        .push((start, boundary));
                }
                start = boundary;
                if let Some((id, at, _)) = row {
                    atoms.entry(id.clone()).or_default().at = Arc::from(at);
                    previous = Some(id);
                }
            }
            return Arc::new(Partition {
                knots,
                atoms: atoms.into_values().collect(),
                has_partial: false,
            });
        }
        // Collect every distinct non-empty definite assignment (full or partial) across all cells.
        let mut specs = BTreeMap::<Vec<u8>, (Vec<At>, Vec<(usize, Q)>)>::new();
        for state in &cell_states {
            if let Some((id, at, assigned)) = self.definite_row(state) {
                specs.entry(id).or_insert((at, assigned));
            }
        }
        let runs = |pred: &dyn Fn(usize) -> bool| -> Vec<(usize, usize)> {
            let mut out = Vec::new();
            let mut i = 0;
            while i < cells {
                if !pred(i) {
                    i += 1;
                    continue;
                }
                let start = i;
                i += 1;
                while i < cells && pred(i) {
                    i += 1;
                }
                out.push((start, i));
            }
            out
        };
        let reading_count = self.readings.len();
        let atoms = specs
            .into_values()
            .map(|(at, assigned)| {
                let intervals = runs(&|i| {
                    assigned.iter().all(|(r, val)| matches!(&cell_states[i][*r], CellValue::Fixed(v) if v == val))
                });
                let refuted = runs(&|i| {
                    assigned.iter().any(|(r, val)| !cell_states[i][*r].admits(val))
                });
                let partial_cells = if assigned.len() < reading_count {
                    runs(&|i| {
                        let fixed = cell_states[i]
                            .iter()
                            .filter(|v| matches!(v, CellValue::Fixed(_)))
                            .count();
                        fixed == assigned.len()
                            && assigned.iter().all(|(r, val)| {
                                matches!(&cell_states[i][*r], CellValue::Fixed(v) if v == val)
                            })
                    })
                } else {
                    Vec::new()
                };
                Atom {
                    at: Arc::from(at),
                    intervals,
                    refuted,
                    partial_cells,
                }
            })
            .collect();
        Arc::new(Partition {
            knots,
            atoms,
            has_partial: true,
        })
    }

    fn cell_values(&self, knots: &[Q], i: usize) -> Vec<CellValue> {
        // classified(wire_fact): knot partition alternates open intervals and singleton points
        let stride = 2;
        self.readings
            .iter()
            .map(|reading| {
                let partition = &reading.regions;
                let local = match knots.get(i / stride) {
                    None => stride * partition.knots.len(),
                    Some(knot) => match partition.knots.binary_search_by(|k| order(k, knot)) {
                        Ok(j) => stride * j + i % stride,
                        Err(j) => stride * j,
                    },
                };
                let cell = &partition.cells[local];
                if cell.is_empty() {
                    return CellValue::Open;
                }
                let mut possible = Vec::new();
                for entry in cell {
                    let Some(Resolution::Determined(amount)) = entry else {
                        return CellValue::Open;
                    };
                    if !possible.contains(amount) {
                        possible.push(amount.clone());
                    }
                }
                match possible.as_slice() {
                    [only] => CellValue::Fixed(only.clone()),
                    _ => CellValue::Possible(possible),
                }
            })
            .collect()
    }

    fn definite_row(&self, state: &[CellValue]) -> Option<DefiniteRow> {
        let mut id = Vec::new();
        let mut at = Vec::new();
        let mut assigned = Vec::new();
        for (idx, (reading, value)) in self.readings.iter().zip(state).enumerate() {
            let CellValue::Fixed(amount) = value else {
                continue;
            };
            u64::try_from(idx).expect("reading index fits u64").encode(&mut id);
            amount.encode(&mut id);
            assigned.push((idx, amount.clone()));
            let result = Resolution::Determined(amount.clone());
            for (origin, listing) in &reading.claims {
                at.push((origin.clone(), listing.clone(), result.clone()));
            }
        }
        (!assigned.is_empty()).then_some((id, at, assigned))
    }
}

enum CellValue {
    Fixed(Q),
    Possible(Vec<Q>),
    Open,
}

impl CellValue {
    fn admits(&self, target: &Q) -> bool {
        match self {
            CellValue::Fixed(v) => v == target,
            CellValue::Possible(vs) => vs.contains(target),
            CellValue::Open => true,
        }
    }
}
