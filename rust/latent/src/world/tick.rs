//! Bounded discrete-tick probability mass, hurdle mixture, inverse CDF, and PIT for the
//! heavy-tailed `asinh`-logistic family.
//!
//! Prices and cash outcomes sit on discrete venue grids (tick size or balance grid), often
//! landing at the exact quote on short horizons. Scoring discrete outcomes with a continuous
//! density has no lower bound on its negative log-likelihood: shrinking `sigma -> 0` on quiet
//! rows drives loss to `-inf` and mean gradients `~ 1/sigma` to explosion.
//!
//! Instead, each continuous target is scored by the exact probability mass on its grid cell
//! `[lo, hi]` under the `asinh`-logistic CDF:
//!
//! ```text
//! s(x) = alpha * asinh((x - mu) / (alpha * sigma)),    F(x) = sigmoid(s(x))
//! ```
//!
//! Properties:
//! - Heavy power-law tails `1 - F(x) ~ (2 |x - mu| / (alpha * sigma))^(-alpha)` for arbitrary
//!   `alpha > 0` with no finite-variance floor (`alpha <= 2` has infinite variance, `alpha <= 1`
//!   infinite mean, `alpha -> inf` recovers the Logistic distribution).
//! - Closed-form three-term log cell mass (zero cancellation even at `+/-1e3 sigma` and
//!   `sigma = 1e-30`):
//!   `log(F(hi) - F(lo)) = -softplus(-s_hi) - softplus(s_lo) + log(1 - exp(-(s_hi - s_lo)))`.
//! - Open left (`(-inf, hi]`) and open right (`[lo, +inf)`) sides let the floor and cap ticks
//!   of a bounded price take the remaining tails so any grid partition sums identically to `1`.
//! - Optional hurdle atom at the anchor's tick cell (`has_anchor`, `at_anchor`): unchanged means
//!   the realized cell is the anchor's cell, never `delta == 0` in model space, and reads with no
//!   anchor (opening/closing cash) carry no atom.
//! - Closed-form inverse CDF `F^-1(p) = mu + sigma * alpha * sinh(logit(p) / alpha)` and exact
//!   discrete/randomized PIT intervals for calibration scoring (`score.rs`).

use burn::prelude::*;

// classified(measured_machine): half-unit midpoint for boolean mask thresholds and Taylor series
const HALF_F32: f32 = 0.5;
// classified(measured_machine): factor of 2 in exp(-2*L) and close-same-sign ratio d_b < 2*d_a
const TWO_F32: f32 = 2.0;
// classified(measured_machine): IEEE 754 f32 safe exponent bound (e^80 = 5.5e34 < f32::MAX = 3.4e38)
const EXP_SAFE_F32: f32 = 80.0;
// classified(measured_machine): small-d Taylor crossover for log(1 - exp(-d)); 4-term error < 2e-9 at 0.25
const LOG1MEXP_SMALL_F32: f32 = 0.25;
// classified(measured_machine): Bernoulli B_2/(2*2!) = 1/24 coefficient in log(1 - exp(-d)) series
const INV_24_F32: f32 = 1.0 / 24.0;
// classified(measured_machine): Bernoulli -B_4/(4*4!) = 1/2880 coefficient in log(1 - exp(-d)) series
const INV_2880_F32: f32 = 1.0 / 2880.0;
// classified(measured_machine): safe dummy upper distance (> 1) for unselected same-sign branch entries
const DUMMY_HI_F32: f32 = 1.5;

// classified(measured_machine): factor of 2 in f64 close-same-sign ratio and exp(-2*L)
const TWO_F64: f64 = 2.0;
// classified(measured_machine): half-unit midpoint in f64
const HALF_F64: f64 = 0.5;

/// A tick or balance-grid cell `[lo, hi]` in model (scaled) coordinates for `f64` scoring.
///
/// `None` denotes an open tail (`-inf` for `lo`, `+inf` for `hi`) so the floor and cap ticks of
/// a bounded venue grid absorb the remaining tails and the grid sums to `1`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Cell {
    pub lo: Option<f64>,
    pub hi: Option<f64>,
}

/// Optional hurdle atom at the anchor's cell for `f64` scoring.
///
/// Pass `None` when a read has no anchor (e.g. opening or closing cash): no atom enters the law.
/// When `Some(hurdle)`, `hurdle.at_anchor` states whether the observed label's cell is the
/// anchor's cell.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Hurdle {
    pub logit: f64,
    pub at_anchor: bool,
}

/// Position of an anchored read's anchor cell relative to the observed label's cell, for exact
/// discrete/randomized PIT intervals.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AnchorCell {
    /// The anchor's cell lies strictly below the observed cell (`anchor_hi <= cell_lo`).
    Below,
    /// The observed cell is the anchor's cell itself.
    Same,
    /// The anchor's cell lies strictly above the observed cell (`anchor_lo >= cell_hi`).
    Above,
}

/// Vectorized batch of grid cells `[n, 1]` for differentiable training in Burn.
///
/// `has_lo` and `has_hi` carry `1.0` for a closed edge and `0.0` for an open tail. Any entry
/// with `has_lo == 0.0` (resp. `has_hi == 0.0`) ignores `lo` (resp. `hi`), provided the tensor
/// holds finite placeholder values.
pub struct CellTensors {
    pub lo: Tensor<2>,
    pub hi: Tensor<2>,
    pub has_lo: Tensor<2>,
    pub has_hi: Tensor<2>,
}

/// Vectorized hurdle inputs `[n, 1]` for differentiable training in Burn.
///
/// - `logit`: unconstrained hurdle logit (`p_0 = sigmoid(logit)`).
/// - `has_anchor`: `1.0` when the read has a quoted anchor cell, `0.0` otherwise (no atom and
///   exact zero gradient into `logit`).
/// - `at_anchor`: `1.0` when the realized label's cell equals the anchor's cell, `0.0` otherwise.
pub struct HurdleTensors {
    pub logit: Tensor<2>,
    pub has_anchor: Tensor<2>,
    pub at_anchor: Tensor<2>,
}

// ============================================================================
// Tensor implementation (f32 / Burn autodiff)
// ============================================================================

/// Smooth `softplus(x) = ln(1 + exp(x))` with exact derivative `0.5` at `x = 0` and zero overflow.
fn softplus_smooth(x: Tensor<2>) -> Tensor<2> {
    let is_pos = x.clone().greater_equal_scalar(0.0);
    let xp = x.clone().clamp_min(0.0);
    let pos_branch = xp.clone() + xp.neg().exp().log1p();
    let xn = x.clamp_max(0.0);
    let neg_branch = xn.exp().log1p();
    neg_branch.mask_where(is_pos, pos_branch)
}

/// Smooth `logaddexp(a, b) = ln(exp(a) + exp(b))` with exact derivative `(0.5, 0.5)` at `a = b`.
fn logaddexp(a: Tensor<2>, b: Tensor<2>) -> Tensor<2> {
    let a_ge_b = a.clone().greater_equal(b.clone());
    let diff_ab = (b.clone() - a.clone()).clamp_max(0.0);
    let branch_a = a.clone() + diff_ab.exp().log1p();
    let diff_ba = (a - b.clone()).clamp_max(0.0);
    let branch_b = b + diff_ba.exp().log1p();
    branch_b.mask_where(a_ge_b, branch_a)
}

/// Overflow-proof, smooth `s = alpha * asinh(dx / (alpha * sigma))` for all `dx`, `log_sigma`,
/// and `alpha > 0`, including `sigma = 1e-30` and `|dx / sigma| = 1e30+`.
///
/// For `|dx| >= alpha * sigma`, works strictly in log-space via
/// `asinh(|t|) = L + ln(1 + sqrt(1 + exp(-2 L)))` with `L = ln|dx| - log_sigma - ln(alpha) >= 0`,
/// so `exp(-2 L)` stays in `[0, 1]` and never squares a large ratio. For `|dx| < alpha * sigma`,
/// evaluates `ln(t + sqrt(1 + t^2))` directly on `t in [-1, 1]` with no `abs()` corner at `0`.
fn scaled_asinh(dx: Tensor<2>, log_sigma: Tensor<2>, alpha: Tensor<2>) -> Tensor<2> {
    let scale_eff = log_sigma + alpha.clone().log();
    let dx_pos = dx.clone().clamp_min(f32::MIN_POSITIVE);
    let dx_neg = dx.clone().neg().clamp_min(f32::MIN_POSITIVE);

    let lp_raw = dx_pos.log() - scale_eff.clone();
    let ln_raw = dx_neg.log() - scale_eff.clone();

    let is_large_pos = dx
        .clone()
        .greater_scalar(0.0)
        .bool_and(lp_raw.clone().greater_scalar(0.0));
    let is_large_neg = dx
        .clone()
        .lower_scalar(0.0)
        .bool_and(ln_raw.clone().greater_scalar(0.0));

    let lp = lp_raw.clamp_min(0.0);
    let large_pos = lp.clone()
        + (lp
            .mul_scalar(-TWO_F32)
            .exp()
            .add_scalar(1.0)
            .sqrt()
            .add_scalar(1.0))
        .log();

    let ln_m = ln_raw.clamp_min(0.0);
    let large_neg = (ln_m.clone()
        + (ln_m
            .mul_scalar(-TWO_F32)
            .exp()
            .add_scalar(1.0)
            .sqrt()
            .add_scalar(1.0))
        .log())
    .neg();

    let inv_s = scale_eff.neg().clamp(-EXP_SAFE_F32, EXP_SAFE_F32).exp();
    let t_small = (dx * inv_s).clamp(-1.0, 1.0);
    let small = (t_small.clone() + t_small.square().add_scalar(1.0).sqrt()).log();

    let base = small
        .mask_where(is_large_pos, large_pos)
        .mask_where(is_large_neg, large_neg);
    alpha * base
}

/// Cancellation-free positive difference `delta_s = s(hi) - s(lo)` for `lo < hi`.
///
/// - When `lo <= mu <= hi` (opposite signs) or the two same-sign distances differ by at least a
///   factor of `2`, `s_hi - s_lo` has no cancellation.
/// - When both edges lie on the same side of `mu` with `0 < d_a < d_b < 2 d_a`, uses the exact
///   rationalized identity `asinh(b) - asinh(a) = ln(1 + q)` where every summand is strictly
///   positive and `q` is scaled by `1 / (a b)` whenever `a >= 1` so `sigma = 1e-30` never
///   overflows.
#[allow(clippy::too_many_arguments)]
fn scaled_asinh_diff(
    dx_lo: Tensor<2>,
    dx_hi: Tensor<2>,
    w: Tensor<2>,
    s_lo: Tensor<2>,
    s_hi: Tensor<2>,
    log_sigma: Tensor<2>,
    alpha: Tensor<2>,
) -> Tensor<2> {
    let same_pos = dx_lo.clone().greater_scalar(0.0);
    let same_neg = dx_hi.clone().lower_scalar(0.0);
    let same_sign = same_pos.clone().bool_or(same_neg.clone());

    let ones = Tensor::ones_like(&dx_lo);
    let dummy_hi = ones.clone().mul_scalar(DUMMY_HI_F32);

    let d_a_pos = dx_lo.clone().clamp_min(f32::MIN_POSITIVE);
    let d_b_pos = dx_hi.clone().clamp_min(f32::MIN_POSITIVE);
    let d_a_neg = dx_hi.neg().clamp_min(f32::MIN_POSITIVE);
    let d_b_neg = dx_lo.neg().clamp_min(f32::MIN_POSITIVE);

    let d_a = ones
        .mask_where(same_pos.clone(), d_a_pos)
        .mask_where(same_neg.clone(), d_a_neg);
    let d_b = dummy_hi
        .mask_where(same_pos, d_b_pos)
        .mask_where(same_neg, d_b_neg);

    let close_same = same_sign.bool_and(d_b.clone().lower(d_a.clone().mul_scalar(TWO_F32)));

    let scale_eff = log_sigma + alpha.clone().log();
    let l_a_raw = d_a.clone().log() - scale_eff.clone();
    let l_b_raw = d_b.clone().log() - scale_eff.clone();

    let use_large = close_same
        .clone()
        .bool_and(l_a_raw.clone().greater_equal_scalar(0.0));
    let use_small = close_same.bool_and(l_a_raw.clone().lower_scalar(0.0));

    // Exact log-space rationalized branch for `1 <= a < b < 2a`:
    // q = (w / d_a) * (1 + c_b + rho * (1 + c_a)) / ((1 + c_a) * (c_b + rho * c_a))
    // where c_a = sqrt(1 + a^-2), c_b = sqrt(1 + b^-2), rho = d_a / d_b in [0.5, 1].
    let l_a = l_a_raw.clamp_min(0.0);
    let l_b = l_b_raw.clamp_min(0.0);
    let c_a = l_a.mul_scalar(-TWO_F32).exp().add_scalar(1.0).sqrt();
    let c_b = l_b.mul_scalar(-TWO_F32).exp().add_scalar(1.0).sqrt();
    let rho = (d_a.clone() / d_b).clamp(HALF_F32, 1.0);
    let ratio_w = (w.clone() / d_a.clone()).clamp(0.0, 1.0);
    let one_plus_ca = c_a.clone().add_scalar(1.0);
    let num_large = c_b.clone().add_scalar(1.0) + rho.clone() * one_plus_ca.clone();
    let den_large = one_plus_ca * (c_b + rho * c_a);
    let q_large = ratio_w * num_large / den_large;
    let diff_large = alpha.clone() * q_large.log1p();

    // Exact direct rationalized branch for `0 < a < 1`, `b < 2a < 2`:
    // q = (b - a) * (sqrt(1+b^2) + sqrt(1+a^2) + b + a) / ((a + sqrt(1+a^2)) * (sqrt(1+b^2) + sqrt(1+a^2)))
    let inv_s = scale_eff.neg().clamp(-EXP_SAFE_F32, EXP_SAFE_F32).exp();
    let a_s = (d_a * inv_s.clone()).clamp(0.0, 1.0);
    let w_s = (w * inv_s).clamp(0.0, 1.0);
    let b_s = (a_s.clone() + w_s.clone()).clamp(0.0, TWO_F32);
    let sa = a_s.clone().square().add_scalar(1.0).sqrt();
    let sb = b_s.clone().square().add_scalar(1.0).sqrt();
    let sum_s = sa.clone() + sb;
    let num_small = sum_s.clone() + a_s.clone() + b_s;
    let den_small = (a_s + sa) * sum_s;
    let q_small = w_s * num_small / den_small;
    let diff_small = alpha * q_small.log1p();

    let diff_direct = (s_hi - s_lo).clamp_min(0.0);

    diff_direct
        .mask_where(use_large, diff_large)
        .mask_where(use_small, diff_small)
}

/// Exact `log(1 - exp(-d))` for `d > 0`, using a 4-term Bernoulli series for `d <= 0.25`
/// (`ln(d) - d/2 + d^2/24 - d^4/2880`, max error `< 2e-9`) and `ln(1 - exp(-d))` for `d > 0.25`.
fn log1mexp(d: Tensor<2>) -> Tensor<2> {
    let d_safe = d.clamp_min(f32::MIN_POSITIVE);
    let is_small = d_safe.clone().lower_equal_scalar(LOG1MEXP_SMALL_F32);

    let ds = d_safe.clone().clamp_max(LOG1MEXP_SMALL_F32);
    let ds2 = ds.clone().square();
    let ds4 = ds2.clone().square();
    let small = ds.clone().log() - ds.mul_scalar(HALF_F32) + ds2.mul_scalar(INV_24_F32)
        - ds4.mul_scalar(INV_2880_F32);

    let db = d_safe.clamp_min(LOG1MEXP_SMALL_F32);
    let large = db.neg().exp().neg().log1p();

    large.mask_where(is_small, small)
}

/// Differentiable CDF `F(x) = sigmoid(alpha * asinh((x - mu) / (alpha * sigma)))`.
pub fn cdf(x: Tensor<2>, mu: Tensor<2>, log_sigma: Tensor<2>, alpha: Tensor<2>) -> Tensor<2> {
    let s = scaled_asinh(x - mu, log_sigma, alpha);
    softplus_smooth(s.neg()).neg().exp()
}

/// Differentiable inverse CDF `F^-1(p) = mu + sigma * alpha * sinh(logit(p) / alpha)` for
/// `p in (0, 1)`.
pub fn inv_cdf(p: Tensor<2>, mu: Tensor<2>, log_sigma: Tensor<2>, alpha: Tensor<2>) -> Tensor<2> {
    let logit = p.clone().log() - p.neg().log1p();
    mu + log_sigma.exp() * alpha.clone() * (logit / alpha).sinh()
}

/// Differentiable log probability mass `log P_cont(Y in cell)` (`<= 0`) of each cell in `cell`
/// under `asinh`-logistic`(mu, exp(log_sigma), alpha)`.
///
/// Closed edges (`has_lo = 1, has_hi = 1`) use the exact three-term identity:
/// `log(F(hi) - F(lo)) = -softplus(-s_hi) - softplus(s_lo) + log1mexp(s_hi - s_lo)`.
/// Open left (`has_lo = 0, has_hi = 1`) gives `log F(hi) = -softplus(-s_hi)`.
/// Open right (`has_lo = 1, has_hi = 0`) gives `log(1 - F(lo)) = -softplus(s_lo)`.
/// Both open (`has_lo = 0, has_hi = 0`) gives `0`.
pub fn cell_log_mass(
    cell: &CellTensors,
    mu: Tensor<2>,
    log_sigma: Tensor<2>,
    alpha: Tensor<2>,
) -> Tensor<2> {
    let open_lo = cell.has_lo.clone().lower_scalar(HALF_F32);
    let open_hi = cell.has_hi.clone().lower_scalar(HALF_F32);

    // Guarantee `safe_lo < safe_hi` even on open sides so masked-out branches stay finite.
    let safe_lo = cell
        .lo
        .clone()
        .mask_where(open_lo, cell.hi.clone().sub_scalar(1.0));
    let safe_hi = cell
        .hi
        .clone()
        .mask_where(open_hi, safe_lo.clone().add_scalar(1.0));

    let dx_lo = safe_lo.clone() - mu.clone();
    let dx_hi = safe_hi.clone() - mu;
    let w = (safe_hi - safe_lo).clamp_min(f32::MIN_POSITIVE);

    let s_lo = scaled_asinh(dx_lo.clone(), log_sigma.clone(), alpha.clone());
    let s_hi = scaled_asinh(dx_hi.clone(), log_sigma.clone(), alpha.clone());
    let delta_s = scaled_asinh_diff(dx_lo, dx_hi, w, s_lo.clone(), s_hi.clone(), log_sigma, alpha);

    let term_hi = softplus_smooth(s_hi.neg()).neg() * cell.has_hi.clone();
    let term_lo = softplus_smooth(s_lo).neg() * cell.has_lo.clone();
    let both_closed = cell.has_lo.clone() * cell.has_hi.clone();
    let term_diff = log1mexp(delta_s) * both_closed;

    (term_hi + term_lo + term_diff).clamp_max(0.0)
}

/// Differentiable hurdle mixture log probability mass `log P_mix(cell)` (`<= 0`).
///
/// For anchored reads (`has_anchor = 1`), places atom `p_0 = sigmoid(logit)` on the anchor's
/// cell and `(1 - p_0)` on the continuous cell law:
/// - `at_anchor = 1`: `log(p_0 + (1 - p_0) * P_cont) = logaddexp(logit, cont_log_mass) - softplus(logit)`
/// - `at_anchor = 0`: `log((1 - p_0) * P_cont) = cont_log_mass - softplus(logit)`
///
/// For unanchored reads (`has_anchor = 0`), returns `cont_log_mass` unchanged with exact zero
/// gradient into `hurdle.logit`.
pub fn hurdle_log_mass(cont_log_mass: Tensor<2>, hurdle: &HurdleTensors) -> Tensor<2> {
    let sp_h = softplus_smooth(hurdle.logit.clone());
    let at_anchor_log = logaddexp(hurdle.logit.clone(), cont_log_mass.clone()) - sp_h.clone();
    let off_anchor_log = cont_log_mass.clone() - sp_h;

    let is_at_anchor = hurdle.at_anchor.clone().greater_equal_scalar(HALF_F32);
    let anchored_log = off_anchor_log.mask_where(is_at_anchor, at_anchor_log);

    let is_anchored = hurdle.has_anchor.clone().greater_equal_scalar(HALF_F32);
    cont_log_mass
        .mask_where(is_anchored, anchored_log)
        .clamp_max(0.0)
}

/// Differentiable bounded negative log-likelihood `-log P(Y in cell) >= 0` (continuous cell law,
/// optionally mixed with a hurdle atom at the anchor's cell).
pub fn cell_nll(
    cell: &CellTensors,
    mu: Tensor<2>,
    log_sigma: Tensor<2>,
    alpha: Tensor<2>,
    hurdle: Option<&HurdleTensors>,
) -> Tensor<2> {
    let cont = cell_log_mass(cell, mu, log_sigma, alpha);
    let log_mass = match hurdle {
        Some(h) => hurdle_log_mass(cont, h),
        None => cont,
    };
    log_mass.neg()
}

// ============================================================================
// f64 twins for score.rs
// ============================================================================

fn check_params_f64(mu: f64, log_sigma: f64, alpha: f64) -> Result<(), String> {
    if !mu.is_finite() || !log_sigma.is_finite() || !alpha.is_finite() || alpha <= 0.0 {
        return Err("invalid asinh-logistic parameters".into());
    }
    Ok(())
}

fn softplus_f64(x: f64) -> f64 {
    if x >= 0.0 {
        x + (-x).exp().ln_1p()
    } else {
        x.exp().ln_1p()
    }
}

fn logaddexp_f64(a: f64, b: f64) -> f64 {
    if a >= b {
        a + (b - a).exp().ln_1p()
    } else {
        b + (a - b).exp().ln_1p()
    }
}

fn log1mexp_f64(d: f64) -> f64 {
    if d <= 0.0 {
        return f64::NEG_INFINITY;
    }
    if d <= std::f64::consts::LN_2 {
        (-(-d).exp_m1()).ln()
    } else {
        (-(-d).exp()).ln_1p()
    }
}

/// Overflow-proof `alpha * asinh(dx / (alpha * sigma))` in `f64`, even when `dx / sigma`
/// overflows `f64::MAX`.
fn scaled_asinh_f64(dx: f64, log_sigma: f64, alpha: f64) -> f64 {
    if dx == 0.0 {
        return 0.0;
    }
    let abs_dx = dx.abs();
    let scale_eff = log_sigma + alpha.ln();
    let l = abs_dx.ln() - scale_eff;
    let mag = if l >= 0.0 {
        l + (1.0 + (1.0 + (-TWO_F64 * l).exp()).sqrt()).ln()
    } else {
        l.exp().asinh()
    };
    alpha * mag.copysign(dx)
}

/// Cancellation-free `s(hi) - s(lo)` in `f64` for `lo < hi`.
fn scaled_asinh_diff_f64(lo: f64, hi: f64, mu: f64, log_sigma: f64, alpha: f64) -> f64 {
    let dx_lo = lo - mu;
    let dx_hi = hi - mu;
    let w = hi - lo;
    let same_pos = dx_lo > 0.0;
    let same_neg = dx_hi < 0.0;
    if same_pos || same_neg {
        let (d_a, d_b) = if same_pos {
            (dx_lo, dx_hi)
        } else {
            (-dx_hi, -dx_lo)
        };
        if d_b < TWO_F64 * d_a {
            let scale_eff = log_sigma + alpha.ln();
            let l_a = d_a.ln() - scale_eff;
            let l_b = d_b.ln() - scale_eff;
            if l_a >= 0.0 {
                let c_a = (1.0 + (-TWO_F64 * l_a).exp()).sqrt();
                let c_b = (1.0 + (-TWO_F64 * l_b).exp()).sqrt();
                let rho = d_a / d_b;
                let q = (w / d_a) * (1.0 + c_b + rho * (1.0 + c_a))
                    / ((1.0 + c_a) * (c_b + rho * c_a));
                return alpha * q.ln_1p();
            }
            let a = l_a.exp();
            let b = l_b.exp();
            let w_s = (w.ln() - scale_eff).exp();
            let sa = (1.0 + a * a).sqrt();
            let sb = (1.0 + b * b).sqrt();
            let sum_s = sa + sb;
            let q = w_s * (sum_s + a + b) / ((a + sa) * sum_s);
            return alpha * q.ln_1p();
        }
    }
    let s_lo = scaled_asinh_f64(dx_lo, log_sigma, alpha);
    let s_hi = scaled_asinh_f64(dx_hi, log_sigma, alpha);
    (s_hi - s_lo).max(0.0)
}

/// Exact `f64` CDF `F(x) = sigmoid(alpha * asinh((x - mu) / (alpha * sigma)))`.
pub fn cdf_f64(x: f64, mu: f64, log_sigma: f64, alpha: f64) -> Result<f64, String> {
    if !x.is_finite() {
        return Err("nonfinite evaluation point".into());
    }
    check_params_f64(mu, log_sigma, alpha)?;
    let s = scaled_asinh_f64(x - mu, log_sigma, alpha);
    Ok((-softplus_f64(-s)).exp())
}

/// Exact `f64` inverse CDF `F^-1(p) = mu + sigma * alpha * sinh(logit(p) / alpha)` for
/// `p in (0, 1)`.
pub fn inv_cdf_f64(p: f64, mu: f64, log_sigma: f64, alpha: f64) -> Result<f64, String> {
    if !p.is_finite() || p <= 0.0 || p >= 1.0 {
        return Err("quantile probability must lie strictly inside (0, 1)".into());
    }
    check_params_f64(mu, log_sigma, alpha)?;
    let logit = p.ln() - (-p).ln_1p();
    let scaled = log_sigma.exp() * alpha * (logit / alpha).sinh();
    let x = mu + scaled;
    if !x.is_finite() {
        return Err("nonfinite quantile".into());
    }
    Ok(x)
}

/// Exact `f64` inverse CDF of the continuous distribution optionally mixed with a point atom
/// `p_0 = sigmoid(hurdle_logit)` at `anchor_value`.
pub fn inv_cdf_mixture_f64(
    p: f64,
    mu: f64,
    log_sigma: f64,
    alpha: f64,
    anchor: Option<(f64, f64)>,
) -> Result<f64, String> {
    if !p.is_finite() || p <= 0.0 || p >= 1.0 {
        return Err("quantile probability must lie strictly inside (0, 1)".into());
    }
    check_params_f64(mu, log_sigma, alpha)?;
    let Some((anchor_value, hurdle_logit)) = anchor else {
        return inv_cdf_f64(p, mu, log_sigma, alpha);
    };
    if !anchor_value.is_finite() || !hurdle_logit.is_finite() {
        return Err("nonfinite hurdle anchor or logit".into());
    }
    let p0 = (-softplus_f64(-hurdle_logit)).exp();
    let one_minus_p0 = (-softplus_f64(hurdle_logit)).exp();
    let f_anchor = cdf_f64(anchor_value, mu, log_sigma, alpha)?;
    let lower_jump = one_minus_p0 * f_anchor;
    let upper_jump = lower_jump + p0;
    if p < lower_jump {
        inv_cdf_f64(p / one_minus_p0, mu, log_sigma, alpha)
    } else if p <= upper_jump {
        Ok(anchor_value)
    } else {
        inv_cdf_f64((p - p0) / one_minus_p0, mu, log_sigma, alpha)
    }
}

/// Exact `f64` log probability mass `log P_cont(Y in cell)` (`<= 0`).
pub fn cell_log_mass_f64(
    cell: Cell,
    mu: f64,
    log_sigma: f64,
    alpha: f64,
) -> Result<f64, String> {
    check_params_f64(mu, log_sigma, alpha)?;
    match (cell.lo, cell.hi) {
        (Some(lo), Some(hi)) => {
            if !lo.is_finite() || !hi.is_finite() || lo >= hi {
                return Err("closed cell requires finite lo < hi".into());
            }
            let s_lo = scaled_asinh_f64(lo - mu, log_sigma, alpha);
            let s_hi = scaled_asinh_f64(hi - mu, log_sigma, alpha);
            let delta_s = scaled_asinh_diff_f64(lo, hi, mu, log_sigma, alpha);
            let log_p = -softplus_f64(-s_hi) - softplus_f64(s_lo) + log1mexp_f64(delta_s);
            Ok(log_p.min(0.0))
        }
        (None, Some(hi)) => {
            if !hi.is_finite() {
                return Err("open-left cell requires finite hi".into());
            }
            let s_hi = scaled_asinh_f64(hi - mu, log_sigma, alpha);
            Ok((-softplus_f64(-s_hi)).min(0.0))
        }
        (Some(lo), None) => {
            if !lo.is_finite() {
                return Err("open-right cell requires finite lo".into());
            }
            let s_lo = scaled_asinh_f64(lo - mu, log_sigma, alpha);
            Ok((-softplus_f64(s_lo)).min(0.0))
        }
        (None, None) => Ok(0.0),
    }
}

/// Exact `f64` hurdle mixture log probability mass `log P_mix(cell)` (`<= 0`).
pub fn hurdle_log_mass_f64(cont_log_mass: f64, hurdle: Option<Hurdle>) -> Result<f64, String> {
    if !cont_log_mass.is_finite() || cont_log_mass > 0.0 {
        return Err("continuous log mass must be finite and <= 0".into());
    }
    let Some(h) = hurdle else {
        return Ok(cont_log_mass);
    };
    if !h.logit.is_finite() {
        return Err("nonfinite hurdle logit".into());
    }
    let sp = softplus_f64(h.logit);
    let log_p = if h.at_anchor {
        logaddexp_f64(h.logit, cont_log_mass) - sp
    } else {
        cont_log_mass - sp
    };
    Ok(log_p.min(0.0))
}

/// Exact `f64` bounded negative log-likelihood `-log P_mix(cell) >= 0` for `score.rs`.
pub fn cell_nll_f64(
    cell: Cell,
    mu: f64,
    log_sigma: f64,
    alpha: f64,
    hurdle: Option<Hurdle>,
) -> Result<f64, String> {
    let cont = cell_log_mass_f64(cell, mu, log_sigma, alpha)?;
    let log_p = hurdle_log_mass_f64(cont, hurdle)?;
    Ok((-log_p).max(0.0))
}

/// Exact discrete PIT interval `[p_lo, p_hi] <= [0, 1]` for an observed cell under the
/// `asinh`-logistic law optionally mixed with a hurdle atom at the anchor's cell.
///
/// - `p_lo = P_mix(Y < cell)` is the cumulative probability strictly below `cell`.
/// - `p_hi = P_mix(Y <= cell) = p_lo + P_mix(cell)`.
/// - For any grid partition of the support, these intervals telescope from `0` to `1` with
///   zero overlap and zero gaps, supporting both Czado-Gneiting-Held non-randomized PIT
///   histograms and [`randomized_pit_f64`].
pub fn pit_interval_f64(
    cell: Cell,
    mu: f64,
    log_sigma: f64,
    alpha: f64,
    anchor: Option<(f64, AnchorCell)>,
) -> Result<(f64, f64), String> {
    check_params_f64(mu, log_sigma, alpha)?;
    let (hurdle, p0, one_minus_p0, atom_below) = match anchor {
        Some((logit, relation)) => {
            if !logit.is_finite() {
                return Err("nonfinite hurdle logit".into());
            }
            let p0 = (-softplus_f64(-logit)).exp();
            let one_minus_p0 = (-softplus_f64(logit)).exp();
            let (at_anchor, below) = match relation {
                AnchorCell::Below => (false, true),
                AnchorCell::Same => (true, false),
                AnchorCell::Above => (false, false),
            };
            (Some(Hurdle { logit, at_anchor }), p0, one_minus_p0, below)
        }
        None => (None, 0.0, 1.0, false),
    };
    let cont_below = match cell.lo {
        Some(lo) => {
            if !lo.is_finite() {
                return Err("nonfinite cell lower edge".into());
            }
            cdf_f64(lo, mu, log_sigma, alpha)?
        }
        None => 0.0,
    };
    let p_lo = (one_minus_p0 * cont_below + if atom_below { p0 } else { 0.0 }).clamp(0.0, 1.0);
    let p_hi = match cell.hi {
        Some(hi) => {
            if !hi.is_finite() {
                return Err("nonfinite cell upper edge".into());
            }
            let atom_at_or_below = match anchor {
                Some((_, AnchorCell::Below | AnchorCell::Same)) => p0,
                Some((_, AnchorCell::Above)) | None => 0.0,
            };
            let cont_hi = cdf_f64(hi, mu, log_sigma, alpha)?;
            let direct = (one_minus_p0 * cont_hi + atom_at_or_below).clamp(p_lo, 1.0);
            // When `p_hi` and `p_lo` are close in the tails, add the exact cell mass directly
            // so `p_hi - p_lo` never loses precision to cancellation.
            let cell_mass = hurdle_log_mass_f64(cell_log_mass_f64(cell, mu, log_sigma, alpha)?, hurdle)?.exp();
            if (direct - p_lo) < HALF_F64 * cell_mass {
                (p_lo + cell_mass).min(1.0)
            } else {
                direct
            }
        }
        None => 1.0,
    };
    Ok((p_lo, p_hi))
}

/// Randomized PIT value `p_lo + u * (p_hi - p_lo)` in `[0, 1]` for a uniform draw `u in [0, 1]`.
pub fn randomized_pit_f64(p_lo: f64, p_hi: f64, u: f64) -> Result<f64, String> {
    if !p_lo.is_finite()
        || !p_hi.is_finite()
        || !u.is_finite()
        || !(0.0..=1.0).contains(&p_lo)
        || !(0.0..=1.0).contains(&p_hi)
        || p_lo > p_hi
        || !(0.0..=1.0).contains(&u)
    {
        return Err("invalid PIT interval or uniform draw".into());
    }
    Ok(p_lo + u * (p_hi - p_lo))
}

// classified(measured_machine): direct discrete grid summation limit before continuous-endpoint integration
const MAX_EXACT_GRID_TICKS: f64 = 2_048.0;
// classified(measured_machine): 16-point Gauss-Legendre panels for wide bounded tick grids
const WIDE_GRID_PANELS: usize = 32;

/// True expected tick shift `E[Delta_k] = (1 - p_stay) * E_cont[Delta_k]` of the hurdle-mixture
/// `asinh`-logistic law in frame coordinates (where the staying atom sits at `0.0`).
///
/// - When `grid_bounds = Some((lo_tick, hi_tick))` (a bounded venue grid whose floor tick `lo_tick`
///   absorbs `(-inf, lo_tick + 0.5]` and cap tick `hi_tick` absorbs `[hi_tick - 0.5, +inf)`), the
///   expectation is ALWAYS finite (even for `alpha <= 1.0`) and computed directly over the grid.
/// - When `grid_bounds = None` (an unbounded grid), symmetry of the `asinh`-logistic law gives
///   exact `E_cont[Delta_k] = mu` whenever `alpha > 1.0`, and `Ok(None)` when `alpha <= 1.0`
///   (nonexistent first moment, per `CONSTITUTION.md` §5.2).
pub fn mixture_mean_f64(
    mu: f64,
    log_sigma: f64,
    alpha: f64,
    stays_logit: Option<f64>,
    grid_bounds: Option<(f64, f64)>,
) -> Result<Option<f64>, String> {
    check_params_f64(mu, log_sigma, alpha)?;
    let one_minus_p0 = match stays_logit {
        Some(logit) => {
            if !logit.is_finite() {
                return Err("nonfinite hurdle logit".into());
            }
            (-softplus_f64(logit)).exp()
        }
        None => 1.0,
    };
    let Some((lo_tick, hi_tick)) = grid_bounds else {
        if alpha <= 1.0 {
            return Ok(None);
        }
        let mean = one_minus_p0 * mu;
        if !mean.is_finite() {
            return Err("nonfinite mixture expectation".into());
        }
        return Ok(Some(mean));
    };
    if !lo_tick.is_finite() || !hi_tick.is_finite() || lo_tick > hi_tick {
        return Err("invalid bounded grid endpoints".into());
    }
    // classified(measured_machine): degenerate zero-span tick grid threshold
    const ZERO_SPAN_EPS: f64 = 1e-12;
    if (hi_tick - lo_tick).abs() < ZERO_SPAN_EPS {
        return Ok(Some(one_minus_p0 * lo_tick));
    }
    let span = hi_tick - lo_tick;
    let e_cont = if span <= MAX_EXACT_GRID_TICKS {
        let mut acc = 0.0f64;
        let mut n_intervals = 0u32;
        while f64::from(n_intervals) + HALF_F64 < span {
            n_intervals += 1;
        }
        let mut step = 0u32;
        while step <= n_intervals {
            let k = if step == n_intervals {
                hi_tick
            } else {
                lo_tick + f64::from(step)
            };
            let lo = if step == 0 { None } else { Some(k - HALF_F64) };
            let hi = if step == n_intervals {
                None
            } else {
                Some(k + HALF_F64)
            };
            let mass = cell_log_mass_f64(Cell { lo, hi }, mu, log_sigma, alpha)?.exp();
            acc += k * mass;
            step += 1;
        }
        acc
    } else {
        // Exact integration by parts on [lo_tick, hi_tick] with endpoint tail atoms:
        // E[clamp(X, a, b)] = b - integral_a^b F(x) dx.
        // classified(measured_machine): 8 positive abscissae of 16-point Gauss-Legendre rule on [-1, 1]
        const GL_NODES: [f64; 8] = [
            0.09501250983763744, 0.2816035507792589, 0.45801677765722737, 0.6178762444026438,
            0.755404408355003, 0.8656312023878318, 0.9445750230732326, 0.9894009349916499,
        ];
        // classified(measured_machine): corresponding weights of 16-point Gauss-Legendre rule on [-1, 1]
        const GL_WEIGHTS: [f64; 8] = [
            0.1894506104550685, 0.18260341504492358, 0.16915651939500254, 0.14959598881657674,
            0.12462897125553388, 0.09515851168249279, 0.062253523938647894, 0.027152459411754095,
        ];
        let panels_f = f64::from(u32::try_from(WIDE_GRID_PANELS).map_err(|_| "panels")?);
        let h = span / panels_f;
        let mut integral_cdf = 0.0f64;
        for p in 0..WIDE_GRID_PANELS {
            let p_f = f64::from(u32::try_from(p).map_err(|_| "panel")?);
            let mid = lo_tick + (p_f + HALF_F64) * h;
            let half = HALF_F64 * h;
            for (&node, &weight) in GL_NODES.iter().zip(&GL_WEIGHTS) {
                let f_l = cdf_f64(mid - half * node, mu, log_sigma, alpha)?;
                let f_r = cdf_f64(mid + half * node, mu, log_sigma, alpha)?;
                integral_cdf += half * weight * (f_l + f_r);
            }
        }
        hi_tick - integral_cdf
    };
    let mean = one_minus_p0 * e_cont;
    if !mean.is_finite() {
        return Err("nonfinite bounded mixture expectation".into());
    }
    Ok(Some(mean))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::world::network::floats;
    use burn::tensor::TensorData;

    fn col(vals: &[f32], d: &Device) -> Tensor<2> {
        Tensor::from_data(TensorData::new(vals.to_vec(), [vals.len(), 1]), d)
    }

    fn t_scalar(v: f32, d: &Device) -> Tensor<2> {
        Tensor::from_data(TensorData::new(vec![v], [1, 1]), d)
    }

    /// Exact analytical PDF of the `asinh`-logistic family:
    /// `p(x) = (1 / (sigma * sqrt(1 + ((x - mu) / (alpha * sigma))^2))) * sigmoid(s) * sigmoid(-s)`.
    fn pdf_f64(x: f64, mu: f64, log_sigma: f64, alpha: f64) -> f64 {
        let sigma = log_sigma.exp();
        let u = (x - mu) / (alpha * sigma);
        let s = alpha * u.asinh();
        let p = (-softplus_f64(-s)).exp();
        let q = (-softplus_f64(s)).exp();
        (p * q) / (sigma * (1.0 + u * u).sqrt())
    }

    /// 16-point Gauss-Legendre quadrature over `[a, b]` as an independent high-precision reference.
    fn gauss_legendre_integrate(f: impl Fn(f64) -> f64, a: f64, b: f64, panels: usize) -> f64 {
        const NODES: [f64; 8] = [
            0.09501250983763744,
            0.2816035507792589,
            0.45801677765722737,
            0.6178762444026438,
            0.755404408355003,
            0.8656312023878318,
            0.9445750230732326,
            0.9894009349916499,
        ];
        const WEIGHTS: [f64; 8] = [
            0.1894506104550685,
            0.18260341504492358,
            0.16915651939500254,
            0.14959598881657674,
            0.12462897125553388,
            0.09515851168249279,
            0.062253523938647894,
            0.027152459411754095,
        ];
        let mut total = 0.0;
        let h = (b - a) / f64::from(u32::try_from(panels).expect("panels"));
        for k in 0..panels {
            let x0 = a + f64::from(u32::try_from(k).expect("k")) * h;
            let mid = x0 + 0.5 * h;
            let half = 0.5 * h;
            for (&node, &weight) in NODES.iter().zip(&WEIGHTS) {
                total += half * weight * (f(mid - half * node) + f(mid + half * node));
            }
        }
        total
    }

    /// Finite-difference gradients w.r.t. `mu`, `log_sigma`, `alpha`, and `hurdle_logit` must
    /// match Burn autodiff across closed interior (straddling, same-sign positive/negative,
    /// close/far), open-left, open-right, both-open, anchored (at/off anchor), unanchored (exact
    /// zero hurdle grad), and both infinite-variance (`alpha <= 2`) and finite-variance regimes.
    #[test]
    fn finite_difference_gradients_match_autodiff_across_regimes() {
        let d = Device::flex().autodiff();
        #[derive(Clone, Copy)]
        struct Case {
            name: &'static str,
            lo: f32,
            hi: f32,
            has_lo: f32,
            has_hi: f32,
            mu: f32,
            log_sigma: f32,
            alpha: f32,
            hurdle_logit: f32,
            has_anchor: f32,
            at_anchor: f32,
        }
        let cases = [
            // Straddling mu, infinite variance (alpha = 0.7), anchored at anchor
            Case {
                name: "straddle_at_anchor_heavy",
                lo: -0.05,
                hi: 0.05,
                has_lo: 1.0,
                has_hi: 1.0,
                mu: 0.01,
                log_sigma: -2.0,
                alpha: 0.7,
                hurdle_logit: 0.4,
                has_anchor: 1.0,
                at_anchor: 1.0,
            },
            // Same-sign positive, close ratio (triggers rationalized small-a branch)
            Case {
                name: "same_pos_small_a",
                lo: 0.30,
                hi: 0.36,
                has_lo: 1.0,
                has_hi: 1.0,
                mu: 0.10,
                log_sigma: -0.5,
                alpha: 1.2,
                hurdle_logit: -0.8,
                has_anchor: 1.0,
                at_anchor: 0.0,
            },
            // Same-sign positive, large a (triggers log-space rationalized branch)
            Case {
                name: "same_pos_large_a",
                lo: 2.50,
                hi: 2.60,
                has_lo: 1.0,
                has_hi: 1.0,
                mu: 0.10,
                log_sigma: -1.5,
                alpha: 2.5,
                hurdle_logit: 0.2,
                has_anchor: 1.0,
                at_anchor: 0.0,
            },
            // Same-sign negative, large a, unanchored (opening/closing cash: hurdle grad == 0)
            Case {
                name: "same_neg_large_a_unanchored",
                lo: -3.20,
                hi: -3.05,
                has_lo: 1.0,
                has_hi: 1.0,
                mu: 0.20,
                log_sigma: -1.2,
                alpha: 1.8,
                hurdle_logit: 0.9,
                has_anchor: 0.0,
                at_anchor: 1.0,
            },
            // Same-sign positive, wide ratio d_b >= 2 d_a (direct branch)
            Case {
                name: "same_pos_wide",
                lo: 0.40,
                hi: 1.60,
                has_lo: 1.0,
                has_hi: 1.0,
                mu: 0.10,
                log_sigma: -0.8,
                alpha: 4.0,
                hurdle_logit: -0.3,
                has_anchor: 1.0,
                at_anchor: 1.0,
            },
            // Open left (floor tick taking left tail)
            Case {
                name: "open_left_floor",
                lo: 999.0,
                hi: 0.005,
                has_lo: 0.0,
                has_hi: 1.0,
                mu: 0.12,
                log_sigma: -1.8,
                alpha: 1.5,
                hurdle_logit: -0.5,
                has_anchor: 1.0,
                at_anchor: 0.0,
            },
            // Open right (cap tick taking right tail)
            Case {
                name: "open_right_cap",
                lo: 0.995,
                hi: -999.0,
                has_lo: 1.0,
                has_hi: 0.0,
                mu: 0.72,
                log_sigma: -1.4,
                alpha: 0.9,
                hurdle_logit: 1.1,
                has_anchor: 1.0,
                at_anchor: 1.0,
            },
            // Near-logistic large alpha, exact mu == lo boundary
            Case {
                name: "boundary_mu_eq_lo",
                lo: 0.50,
                hi: 0.55,
                has_lo: 1.0,
                has_hi: 1.0,
                mu: 0.50,
                log_sigma: -2.3,
                alpha: 15.0,
                hurdle_logit: 0.0,
                has_anchor: 1.0,
                at_anchor: 1.0,
            },
        ];

        for c in cases {
            let cell = CellTensors {
                lo: t_scalar(c.lo, &d),
                hi: t_scalar(c.hi, &d),
                has_lo: t_scalar(c.has_lo, &d),
                has_hi: t_scalar(c.has_hi, &d),
            };
            let mu_t = t_scalar(c.mu, &d).require_grad();
            let ls_t = t_scalar(c.log_sigma, &d).require_grad();
            let al_t = t_scalar(c.alpha, &d).require_grad();
            let hl_t = t_scalar(c.hurdle_logit, &d).require_grad();
            let hurdle = HurdleTensors {
                logit: hl_t.clone(),
                has_anchor: t_scalar(c.has_anchor, &d),
                at_anchor: t_scalar(c.at_anchor, &d),
            };
            let loss = cell_nll(
                &cell,
                mu_t.clone(),
                ls_t.clone(),
                al_t.clone(),
                Some(&hurdle),
            );
            let loss_val = floats(loss.clone()).expect("loss")[0];
            assert!(
                loss_val >= 0.0 && loss_val.is_finite(),
                "{}: invalid loss {loss_val}",
                c.name
            );
            let grads = loss.backward();
            let g_mu = floats(mu_t.grad(&grads).expect("mu grad")).expect("v")[0];
            let g_ls = floats(ls_t.grad(&grads).expect("ls grad")).expect("v")[0];
            let g_al = floats(al_t.grad(&grads).expect("al grad")).expect("v")[0];
            let g_hl = match hl_t.grad(&grads) {
                Some(g) => floats(g).expect("v")[0],
                None => 0.0,
            };

            if c.has_anchor < 0.5 {
                assert_eq!(
                    g_hl, 0.0,
                    "{}: unanchored read leaked gradient {g_hl} into hurdle_logit",
                    c.name
                );
            }

            // Central finite differences computed in f64 for clean ground-truth derivatives.
            let eval_f64 = |mu: f64, ls: f64, al: f64, hl: f64| -> f64 {
                let cell64 = Cell {
                    lo: (c.has_lo >= 0.5).then_some(f64::from(c.lo)),
                    hi: (c.has_hi >= 0.5).then_some(f64::from(c.hi)),
                };
                let h64 = (c.has_anchor >= 0.5).then_some(Hurdle {
                    logit: hl,
                    at_anchor: c.at_anchor >= 0.5,
                });
                cell_nll_f64(cell64, mu, ls, al, h64).expect("f64 eval")
            };
            let eps = 1e-6f64;
            let (mu64, ls64, al64, hl64) = (
                f64::from(c.mu),
                f64::from(c.log_sigma),
                f64::from(c.alpha),
                f64::from(c.hurdle_logit),
            );
            let fd_mu = (eval_f64(mu64 + eps, ls64, al64, hl64)
                - eval_f64(mu64 - eps, ls64, al64, hl64))
                / (2.0 * eps);
            let fd_ls = (eval_f64(mu64, ls64 + eps, al64, hl64)
                - eval_f64(mu64, ls64 - eps, al64, hl64))
                / (2.0 * eps);
            let fd_al = (eval_f64(mu64, ls64, al64 + eps, hl64)
                - eval_f64(mu64, ls64, al64 - eps, hl64))
                / (2.0 * eps);
            let fd_hl = (eval_f64(mu64, ls64, al64, hl64 + eps)
                - eval_f64(mu64, ls64, al64, hl64 - eps))
                / (2.0 * eps);

            for (label, got, exp) in [
                ("mu", f64::from(g_mu), fd_mu),
                ("log_sigma", f64::from(g_ls), fd_ls),
                ("alpha", f64::from(g_al), fd_al),
                ("hurdle_logit", f64::from(g_hl), fd_hl),
            ] {
                let tol = 1e-3 * exp.abs().max(1.0);
                assert!(
                    (got - exp).abs() < tol,
                    "{} ({label}): autodiff={got}, fd={exp}, diff={}",
                    c.name,
                    (got - exp).abs()
                );
            }
        }
    }

    /// Extreme tails at `+/-1e3 sigma` (and `+/-1e5 sigma`) plus scales down to `sigma = 1e-30`
    /// must produce finite non-negative NLL and finite gradients with zero NaN/Inf. On a quiet
    /// tick containing `mu`, shrinking `sigma -> 1e-30` drives loss -> `0` and gradients -> `0`
    /// (completely eliminating the continuous density `1/sigma` explosion).
    #[test]
    fn extreme_tails_and_tiny_sigma_stay_finite_and_bounded() {
        let d = Device::flex().autodiff();
        let sigma_tiny = 1e-30f64;
        let log_sigma_tiny = sigma_tiny.ln(); // -69.07755...
        let log_sigma_tiny_f32 = -69.07755f32;

        // 1. Quiet tick containing mu as sigma -> 1e-30: NLL -> 0, gradients -> 0.
        let cell_quiet = CellTensors {
            lo: t_scalar(0.495, &d),
            hi: t_scalar(0.505, &d),
            has_lo: t_scalar(1.0, &d),
            has_hi: t_scalar(1.0, &d),
        };
        let mu_q = t_scalar(0.50, &d).require_grad();
        let ls_q = t_scalar(log_sigma_tiny_f32, &d).require_grad();
        let al_q = t_scalar(1.5, &d).require_grad();
        let loss_q = cell_nll(&cell_quiet, mu_q.clone(), ls_q.clone(), al_q.clone(), None);
        let nll_q = floats(loss_q.clone()).expect("quiet nll")[0];
        assert!(
            (0.0..1e-6).contains(&nll_q),
            "quiet tick at sigma=1e-30 should have NLL ~ 0, got {nll_q}"
        );
        let grads_q = loss_q.backward();
        for (name, g) in [
            ("mu", floats(mu_q.grad(&grads_q).expect("g")).expect("v")[0]),
            (
                "log_sigma",
                floats(ls_q.grad(&grads_q).expect("g")).expect("v")[0],
            ),
            (
                "alpha",
                floats(al_q.grad(&grads_q).expect("g")).expect("v")[0],
            ),
        ] {
            assert!(
                g.is_finite() && g.abs() < 1e-6,
                "quiet tick at sigma=1e-30 should have ~0 grad for {name}, got {g}"
            );
        }

        // 2. Far tails at +/-1e3 sigma, +/-1e5 sigma, and tiny sigma = 1e-30 on a real tick cell.
        let rows: &[(f32, f32, f32, f32, f32, f32, f32)] = &[
            // (lo, hi, has_lo, has_hi, mu, log_sigma, alpha)
            (999.95, 1000.05, 1.0, 1.0, 0.0, 0.0, 1.5),       // +1e3 sigma, tick 0.1 sigma
            (-1000.05, -999.95, 1.0, 1.0, 0.0, 0.0, 1.5),     // -1e3 sigma, tick 0.1 sigma
            (999.999, 1000.001, 1.0, 1.0, 0.0, 0.0, 0.8),     // +1e3 sigma, narrow tick (small-d!)
            (100_000.0, 100_000.5, 1.0, 1.0, 0.0, 0.0, 2.0),  // +1e5 sigma
            (-100_000.5, -100_000.0, 1.0, 1.0, 0.0, 0.0, 2.0),// -1e5 sigma
            (0.995, 1.005, 1.0, 1.0, 0.50, log_sigma_tiny_f32, 1.5), // +5e29 sigma at sigma=1e-30!
            (-0.005, 0.005, 1.0, 1.0, 0.50, log_sigma_tiny_f32, 1.5),// -5e29 sigma at sigma=1e-30!
            (0.0, 0.005, 0.0, 1.0, 0.50, log_sigma_tiny_f32, 2.0),   // open-left tail at sigma=1e-30
            (0.995, 0.0, 1.0, 0.0, 0.50, log_sigma_tiny_f32, 2.0),   // open-right tail at sigma=1e-30
        ];
        let lo: Vec<f32> = rows.iter().map(|r| r.0).collect();
        let hi: Vec<f32> = rows.iter().map(|r| r.1).collect();
        let has_lo: Vec<f32> = rows.iter().map(|r| r.2).collect();
        let has_hi: Vec<f32> = rows.iter().map(|r| r.3).collect();
        let mu_v: Vec<f32> = rows.iter().map(|r| r.4).collect();
        let ls_v: Vec<f32> = rows.iter().map(|r| r.5).collect();
        let al_v: Vec<f32> = rows.iter().map(|r| r.6).collect();

        let cell = CellTensors {
            lo: col(&lo, &d),
            hi: col(&hi, &d),
            has_lo: col(&has_lo, &d),
            has_hi: col(&has_hi, &d),
        };
        let mu_t = col(&mu_v, &d).require_grad();
        let ls_t = col(&ls_v, &d).require_grad();
        let al_t = col(&al_v, &d).require_grad();
        let nll = cell_nll(&cell, mu_t.clone(), ls_t.clone(), al_t.clone(), None);
        let nll_vec = floats(nll.clone()).expect("tail nlls");
        let grads = nll.sum().backward();
        let g_mu = floats(mu_t.grad(&grads).expect("g_mu")).expect("v");
        let g_ls = floats(ls_t.grad(&grads).expect("g_ls")).expect("v");
        let g_al = floats(al_t.grad(&grads).expect("g_al")).expect("v");

        for (i, r) in rows.iter().enumerate() {
            assert!(
                nll_vec[i].is_finite() && nll_vec[i] >= 0.0,
                "row {i}: nonfinite/negative nll {}",
                nll_vec[i]
            );
            assert!(
                g_mu[i].is_finite() && g_ls[i].is_finite() && g_al[i].is_finite(),
                "row {i}: nonfinite grad ({}, {}, {})",
                g_mu[i],
                g_ls[i],
                g_al[i]
            );
            // Cross-check every extreme row against the f64 twin!
            let cell64 = Cell {
                lo: (r.2 >= 0.5).then_some(f64::from(r.0)),
                hi: (r.3 >= 0.5).then_some(f64::from(r.1)),
            };
            let ls64 = if (r.5 - log_sigma_tiny_f32).abs() < 1e-4 {
                log_sigma_tiny
            } else {
                f64::from(r.5)
            };
            let nll64 = cell_nll_f64(cell64, f64::from(r.4), ls64, f64::from(r.6), None)
                .expect("f64 extreme");
            assert!(nll64.is_finite() && nll64 >= 0.0);
            let rel = (f64::from(nll_vec[i]) - nll64).abs() / nll64.abs().max(1.0);
            assert!(
                rel < 1e-4,
                "row {i}: f32={} vs f64={} (rel={rel})",
                nll_vec[i],
                nll64
            );
        }
    }

    /// Every cell of a bounded 101-tick venue grid (`0.00, 0.01, ..., 1.00`, floor taking left
    /// tail, cap taking right tail) must sum to `1.0` both in `f32` Tensor and `f64`, with and
    /// without a hurdle atom at any anchor cell (floor, interior, or cap), and its PIT intervals
    /// must form an exact zero-gap partition of `[0, 1]`.
    #[test]
    fn bounded_grid_cells_sum_to_one_and_pit_intervals_partition_unit_interval() {
        let d = Device::flex();
        let n_ticks = 101usize;
        let step = 0.01f64;

        let grid_cell = |k: usize| -> Cell {
            let lo = if k == 0 {
                None
            } else {
                Some((f64::from(u32::try_from(k).expect("k")) - 0.5) * step)
            };
            let hi = if k + 1 == n_ticks {
                None
            } else {
                Some((f64::from(u32::try_from(k).expect("k")) + 0.5) * step)
            };
            Cell { lo, hi }
        };

        for &(mu, log_sigma, alpha, anchor_opt) in &[
            (0.42f64, -2.5f64, 1.3f64, None),
            (0.42, -2.5, 1.3, Some((42usize, 1.2f64))),
            (0.01, -4.0, 0.7, Some((0usize, -0.5f64))),
            (0.99, -3.5, 3.0, Some((100usize, 2.0f64))),
            (-0.30, -1.0, 2.0, Some((15usize, 0.3f64))),
            (0.50, -69.07755, 1.5, Some((50usize, 0.7f64))),
        ] {
            let mut sum_f64 = 0.0f64;
            let mut prev_hi = 0.0f64;

            let mut lo_v = Vec::with_capacity(n_ticks);
            let mut hi_v = Vec::with_capacity(n_ticks);
            let mut has_lo_v = Vec::with_capacity(n_ticks);
            let mut has_hi_v = Vec::with_capacity(n_ticks);
            let mut at_anchor_v = Vec::with_capacity(n_ticks);
            let mut has_anchor_v = Vec::with_capacity(n_ticks);
            let mut logit_v = Vec::with_capacity(n_ticks);

            for k in 0..n_ticks {
                let c = grid_cell(k);
                let (h64, pit_anchor) = match anchor_opt {
                    Some((ak, logit)) => {
                        let rel = if ak < k {
                            AnchorCell::Below
                        } else if ak == k {
                            AnchorCell::Same
                        } else {
                            AnchorCell::Above
                        };
                        (
                            Some(Hurdle {
                                logit,
                                at_anchor: ak == k,
                            }),
                            Some((logit, rel)),
                        )
                    }
                    None => (None, None),
                };
                let nll = cell_nll_f64(c, mu, log_sigma, alpha, h64).expect("nll");
                let mass = (-nll).exp();
                sum_f64 += mass;

                let (p_lo, p_hi) = pit_interval_f64(c, mu, log_sigma, alpha, pit_anchor).expect("pit");
                assert!(
                    (p_lo - prev_hi).abs() < 1e-12,
                    "PIT gap/overlap at tick {k}: prev_hi={prev_hi}, p_lo={p_lo}"
                );
                assert!(p_lo <= p_hi && p_hi <= 1.0);
                assert!(
                    ((p_hi - p_lo) - mass).abs() < 1e-12,
                    "PIT width mismatch at tick {k}: width={}, mass={mass}",
                    p_hi - p_lo
                );
                let mid_pit = randomized_pit_f64(p_lo, p_hi, 0.5).expect("rand pit");
                assert!(mid_pit >= p_lo && mid_pit <= p_hi);
                prev_hi = p_hi;

                lo_v.push(match c.lo {
                    Some(v) => v.to_string().parse::<f32>().expect("f32"),
                    None => 0.0,
                });
                hi_v.push(match c.hi {
                    Some(v) => v.to_string().parse::<f32>().expect("f32"),
                    None => 0.0,
                });
                has_lo_v.push(if c.lo.is_some() { 1.0 } else { 0.0 });
                has_hi_v.push(if c.hi.is_some() { 1.0 } else { 0.0 });
                match anchor_opt {
                    Some((ak, logit)) => {
                        has_anchor_v.push(1.0);
                        at_anchor_v.push(if ak == k { 1.0 } else { 0.0 });
                        logit_v.push(logit.to_string().parse::<f32>().expect("f32"));
                    }
                    None => {
                        has_anchor_v.push(0.0);
                        at_anchor_v.push(0.0);
                        logit_v.push(0.0);
                    }
                }
            }
            assert!(
                (sum_f64 - 1.0).abs() < 1e-12,
                "f64 grid sum != 1: {sum_f64} for mu={mu}, ls={log_sigma}, alpha={alpha}"
            );
            assert!(
                (prev_hi - 1.0).abs() < 1e-12,
                "PIT partition did not end at 1.0: {prev_hi}"
            );

            let mu_f32 = mu.to_string().parse::<f32>().expect("f32");
            let ls_f32 = log_sigma.to_string().parse::<f32>().expect("f32");
            let al_f32 = alpha.to_string().parse::<f32>().expect("f32");
            let cells_t = CellTensors {
                lo: col(&lo_v, &d),
                hi: col(&hi_v, &d),
                has_lo: col(&has_lo_v, &d),
                has_hi: col(&has_hi_v, &d),
            };
            let hurdle_t = HurdleTensors {
                logit: col(&logit_v, &d),
                has_anchor: col(&has_anchor_v, &d),
                at_anchor: col(&at_anchor_v, &d),
            };
            let nll_t = cell_nll(
                &cells_t,
                col(&vec![mu_f32; n_ticks], &d),
                col(&vec![ls_f32; n_ticks], &d),
                col(&vec![al_f32; n_ticks], &d),
                Some(&hurdle_t),
            );
            let sum_f32: f64 = floats(nll_t)
                .expect("nll_t")
                .into_iter()
                .map(|v| (-f64::from(v)).exp())
                .sum();
            assert!(
                (sum_f32 - 1.0).abs() < 1e-5,
                "f32 tensor grid sum != 1: {sum_f32} for mu={mu}, ls={log_sigma}, alpha={alpha}"
            );
        }
    }

    /// Independent high-precision Gauss-Legendre integration of the exact analytical PDF must
    /// match both `cell_log_mass_f64` and Burn `cell_log_mass`, and `inv_cdf` must invert `cdf`
    /// identically (including the mixture jump of height `p_0` at the anchor).
    #[test]
    fn agrees_with_high_precision_quadrature_and_inverse_cdf_inverts_cdf() {
        let d = Device::flex();
        for &(mu, log_sigma, alpha, lo, hi) in &[
            (0.25f64, -1.0f64, 0.5f64, -0.5f64, 0.7f64),
            (0.25, -1.0, 1.0, 0.40, 0.55),
            (0.25, -1.5, 2.0, -2.5, -2.4),
            (0.25, -2.0, 5.0, 1.0, 1.02),
            (0.0, 0.0, 1.5, 50.0, 50.5),
            (0.0, 0.0, 20.0, -3.0, -2.5),
        ] {
            let quad = gauss_legendre_integrate(|x| pdf_f64(x, mu, log_sigma, alpha), lo, hi, 32);
            let ref_log = quad.ln();
            let got_f64 =
                cell_log_mass_f64(Cell { lo: Some(lo), hi: Some(hi) }, mu, log_sigma, alpha)
                    .expect("f64");
            assert!(
                (got_f64 - ref_log).abs() < 1e-11,
                "f64 vs quadrature mismatch: got={got_f64}, ref={ref_log}"
            );

            let cell_t = CellTensors {
                lo: t_scalar(lo.to_string().parse::<f32>().expect("f32"), &d),
                hi: t_scalar(hi.to_string().parse::<f32>().expect("f32"), &d),
                has_lo: t_scalar(1.0, &d),
                has_hi: t_scalar(1.0, &d),
            };
            let got_f32 = floats(cell_log_mass(
                &cell_t,
                t_scalar(mu.to_string().parse::<f32>().expect("f32"), &d),
                t_scalar(log_sigma.to_string().parse::<f32>().expect("f32"), &d),
                t_scalar(alpha.to_string().parse::<f32>().expect("f32"), &d),
            ))
            .expect("f32")[0];
            let tol = 2e-5 * ref_log.abs().max(1.0);
            assert!(
                (f64::from(got_f32) - ref_log).abs() < tol,
                "f32 vs quadrature mismatch: got={got_f32}, ref={ref_log}"
            );
        }

        // Inverse CDF round-trip (f64 + Burn Tensor) across tail indices.
        let probs = [1e-4f64, 0.01, 0.1, 0.5, 0.9, 0.99, 1.0 - 1e-4];
        for &(mu, log_sigma, alpha) in &[
            (0.4f64, -2.0f64, 0.7f64),
            (-1.2, 0.5, 1.5),
            (10.0, -3.0, 12.0),
        ] {
            for &p in &probs {
                let x = inv_cdf_f64(p, mu, log_sigma, alpha).expect("inv");
                let p_back = cdf_f64(x, mu, log_sigma, alpha).expect("cdf");
                assert!(
                    (p_back - p).abs() < 1e-12,
                    "f64 inv_cdf roundtrip failed: p={p}, back={p_back}"
                );
            }
            let p_f32: Vec<f32> = probs
                .iter()
                .map(|p| p.to_string().parse::<f32>().expect("f32"))
                .collect();
            let mu_f32 = mu.to_string().parse::<f32>().expect("f32");
            let ls_f32 = log_sigma.to_string().parse::<f32>().expect("f32");
            let al_f32 = alpha.to_string().parse::<f32>().expect("f32");
            let n = p_f32.len();
            let x_t = inv_cdf(
                col(&p_f32, &d),
                col(&vec![mu_f32; n], &d),
                col(&vec![ls_f32; n], &d),
                col(&vec![al_f32; n], &d),
            );
            let p_t = cdf(
                x_t,
                col(&vec![mu_f32; n], &d),
                col(&vec![ls_f32; n], &d),
                col(&vec![al_f32; n], &d),
            );
            for (&p_in, p_out) in p_f32.iter().zip(floats(p_t).expect("p_t")) {
                assert!(
                    (p_out - p_in).abs() < 1e-5,
                    "Tensor inv_cdf roundtrip failed: in={p_in}, out={p_out}"
                );
            }
        }

        // Mixture inverse CDF has an exact plateau of height p_0 = sigmoid(logit) at the anchor.
        let anchor_val = 0.50f64;
        let hurdle_logit = 0.8f64;
        let p0 = (-softplus_f64(-hurdle_logit)).exp();
        let f_a = cdf_f64(anchor_val, 0.45, -2.0, 1.5).expect("f_a");
        let lo_jump = (1.0 - p0) * f_a;
        let hi_jump = lo_jump + p0;
        assert_eq!(
            inv_cdf_mixture_f64(
                0.5 * (lo_jump + hi_jump),
                0.45,
                -2.0,
                1.5,
                Some((anchor_val, hurdle_logit))
            )
            .expect("mid jump"),
            anchor_val
        );
        assert!(
            inv_cdf_mixture_f64(lo_jump - 1e-4, 0.45, -2.0, 1.5, Some((anchor_val, hurdle_logit)))
                .expect("below jump")
                < anchor_val
        );
        assert!(
            inv_cdf_mixture_f64(hi_jump + 1e-4, 0.45, -2.0, 1.5, Some((anchor_val, hurdle_logit)))
                .expect("above jump")
                > anchor_val
        );
    }

    /// Branch crossovers (`log1mexp` at `d = 0.25`, `scaled_asinh_diff` at `a = 1` and
    /// `d_b = 2 * d_a`), both-open cells, and adversarial invalid-input refusals must all hold.
    #[test]
    fn crossovers_both_open_and_adversarial_refusals() {
        let d = Device::flex().autodiff();

        // 1. Both-open cell gives exact 0 loss and exact 0 gradients.
        let both_open = CellTensors {
            lo: t_scalar(0.0, &d),
            hi: t_scalar(0.0, &d),
            has_lo: t_scalar(0.0, &d),
            has_hi: t_scalar(0.0, &d),
        };
        let mu_t = t_scalar(0.3, &d).require_grad();
        let ls_t = t_scalar(-1.0, &d).require_grad();
        let al_t = t_scalar(1.5, &d).require_grad();
        let loss = cell_nll(&both_open, mu_t.clone(), ls_t.clone(), al_t.clone(), None);
        assert_eq!(floats(loss.clone()).expect("open loss")[0], 0.0);
        let grads = loss.backward();
        for g in [mu_t.grad(&grads), ls_t.grad(&grads), al_t.grad(&grads)] {
            let v = match g {
                Some(t) => floats(t).expect("g")[0],
                None => 0.0,
            };
            assert_eq!(v, 0.0);
        }

        // 2. Smoothness & exact f64 agreement across every internal branch boundary:
        //    - log1mexp at d ~ 0.25 (narrow vs wider tick)
        //    - scaled_asinh_diff at a ~ 1.0 (d_a = alpha * sigma) and d_b ~ 2 * d_a
        for &(lo, hi, mu, ls, al) in &[
            (0.99f32, 1.01f32, 0.0f32, 0.0f32, 1.0f32), // a = 0.99 < 1, small-d
            (1.01, 1.03, 0.0, 0.0, 1.0),                // a = 1.01 > 1, small-d
            (1.00, 1.999, 0.0, 0.0, 1.0),               // d_b just below 2 * d_a
            (1.00, 2.001, 0.0, 0.0, 1.0),               // d_b just above 2 * d_a
            (0.0, 0.24, 0.0, 0.0, 1.0),                 // delta_s just below 0.25
            (0.0, 0.27, 0.0, 0.0, 1.0),                 // delta_s just above 0.25
        ] {
            let c = CellTensors {
                lo: t_scalar(lo, &d),
                hi: t_scalar(hi, &d),
                has_lo: t_scalar(1.0, &d),
                has_hi: t_scalar(1.0, &d),
            };
            let mt = t_scalar(mu, &d).require_grad();
            let lt = t_scalar(ls, &d).require_grad();
            let at = t_scalar(al, &d).require_grad();
            let l = cell_nll(&c, mt.clone(), lt.clone(), at.clone(), None);
            let lv = floats(l.clone()).expect("lv")[0];
            let gs = l.backward();
            let gm = floats(mt.grad(&gs).expect("gm")).expect("v")[0];
            let gl = floats(lt.grad(&gs).expect("gl")).expect("v")[0];
            let ga = floats(at.grad(&gs).expect("ga")).expect("v")[0];

            let c64 = Cell {
                lo: Some(f64::from(lo)),
                hi: Some(f64::from(hi)),
            };
            let ref_v = cell_nll_f64(c64, f64::from(mu), f64::from(ls), f64::from(al), None)
                .expect("ref");
            assert!((f64::from(lv) - ref_v).abs() < 1e-5, "lv={lv}, ref={ref_v}");

            let eps = 1e-6f64;
            let fd_m = (cell_nll_f64(c64, f64::from(mu) + eps, f64::from(ls), f64::from(al), None)
                .expect("p")
                - cell_nll_f64(c64, f64::from(mu) - eps, f64::from(ls), f64::from(al), None)
                    .expect("m"))
                / (2.0 * eps);
            let fd_l = (cell_nll_f64(c64, f64::from(mu), f64::from(ls) + eps, f64::from(al), None)
                .expect("p")
                - cell_nll_f64(c64, f64::from(mu), f64::from(ls) - eps, f64::from(al), None)
                    .expect("m"))
                / (2.0 * eps);
            let fd_a = (cell_nll_f64(c64, f64::from(mu), f64::from(ls), f64::from(al) + eps, None)
                .expect("p")
                - cell_nll_f64(c64, f64::from(mu), f64::from(ls), f64::from(al) - eps, None)
                    .expect("m"))
                / (2.0 * eps);
            for (got, exp) in [
                (f64::from(gm), fd_m),
                (f64::from(gl), fd_l),
                (f64::from(ga), fd_a),
            ] {
                assert!(
                    (got - exp).abs() < 1e-3 * exp.abs().max(1.0),
                    "crossover ({lo}..{hi}): got={got}, fd={exp}"
                );
            }
        }

        // 3. Adversarial invalid inputs must be refused cleanly.
        assert!(cell_log_mass_f64(Cell { lo: Some(0.5), hi: Some(0.5) }, 0.5, 0.0, 1.0).is_err());
        assert!(cell_log_mass_f64(Cell { lo: Some(0.6), hi: Some(0.5) }, 0.5, 0.0, 1.0).is_err());
        assert!(cell_log_mass_f64(Cell { lo: Some(0.4), hi: Some(0.6) }, 0.5, 0.0, 0.0).is_err());
        assert!(cell_log_mass_f64(Cell { lo: Some(0.4), hi: Some(0.6) }, 0.5, 0.0, -1.0).is_err());
        assert!(cell_log_mass_f64(Cell { lo: Some(0.4), hi: Some(0.6) }, f64::NAN, 0.0, 1.0).is_err());
        assert!(hurdle_log_mass_f64(0.1, None).is_err());
        assert!(hurdle_log_mass_f64(-0.5, Some(Hurdle { logit: f64::INFINITY, at_anchor: true })).is_err());
        assert!(inv_cdf_f64(0.0, 0.0, 0.0, 1.0).is_err());
        assert!(inv_cdf_f64(1.0, 0.0, 0.0, 1.0).is_err());
        assert!(randomized_pit_f64(0.6, 0.4, 0.5).is_err());
        assert!(randomized_pit_f64(0.2, 0.4, 1.1).is_err());
    }
}
