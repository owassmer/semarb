//! Pillar 4: Continuous-time competing-risks monotone survival law for order execution and exact
//! right-/interval-censoring likelihoods (`CONSTITUTION.md` §5.2–5.3).
//!
//! For any order `(z, a)` and horizon `t >= 0` (in seconds):
//!
//! - Instantaneous arrival atom `pi_0_any = sigmoid(a0_anchor + delta_a0) * (1 - post_only)` and
//!   arrival whole-given-any probability `q0_whole = sigmoid(a0w_anchor + delta_a0w)`.
//! - Cure / never-fill probability `pi_inf = sigmoid(c_inf)` and partial-cure `r_inf = sigmoid(r_c)`.
//! - Six log-spaced positive hazard mixtures anchored to physical queue-depletion rate
//!   `lambda_phys = flow_rate / (1 + queue_ahead)`:
//!   - `S_any(t) = (1 - pi_0_any) * (pi_inf + (1 - pi_inf) * sum_m alpha_m * exp(-lambda_m * t))`
//!   - `R_part(t) = (1 - q0_whole) * (r_inf + (1 - r_inf) * sum_m beta_m * exp(-gamma_m * t))`
//!
//! Resulting 3-class probabilities at any horizon `t >= 0`:
//! - `p_empty(t) = S_any(t)` (strictly non-increasing in `t`)
//! - `p_whole(t) = (1 - S_any(t)) * (1 - R_part(t))` (strictly non-decreasing in `t`)
//! - `p_partial(t) = (1 - S_any(t)) * R_part(t)`
//! - `p_empty(t) + p_partial(t) + p_whole(t) == 1` identically, and `S_whole(t) >= S_any(t)`.

use burn::prelude::*;
use burn::tensor::{
    activation::{sigmoid, softmax},
    TensorData,
};

// classified(measured_machine): 6 log-spaced hazard mixture components matching Z*'s 6 timescales
pub(super) const SURVIVAL_COMPONENTS: usize = 6;

// [0] delta_a0, [1] delta_a0w, [2] c_inf, [3] r_inf,
// [4..10] alpha logits (6), [10..16] delta_log_lambda (6),
// [16..22] beta logits (6), [22..28] delta_log_gamma (6),
// [28] partial_mean logit -> 29 total.
// classified(measured_machine): total raw output width of the 6-component competing-risks survival head
pub(super) const SURVIVAL_RAW: usize = 29;

// classified(measured_machine): 6 log-spaced base hazard rates (s^-1) spanning 0.1 s to 3600 s
const BASE_LOG_RATES: [f32; SURVIVAL_COMPONENTS] = [
    std::f32::consts::LN_10, 0.0, -std::f32::consts::LN_10, -4.094_344_6, -6.396_929_7, -8.188_689,
];

// classified(measured_machine): positive floor on physical hazard baseline (1e-6 s^-1)
const MIN_PHYS_RATE: f32 = 1e-6;

// classified(measured_machine): clamp on log-hazard exponent to prevent exp overflow/underflow in f32
const LOG_RATE_CLAMP: f32 = 20.0;

// classified(measured_machine): numerical epsilon preventing log(0) in survival likelihoods
const PROB_EPS: f32 = 1e-7;

// classified(measured_machine): prior arrival logit slope scaling physical executable_ratio in [0, 1]
const ARRIVAL_ANCHOR_SCALE: f32 = 6.0;

// classified(measured_machine): prior arrival logit center at executable_ratio = 0.5
const ARRIVAL_ANCHOR_SHIFT: f32 = 3.0;

// classified(measured_machine): resting non-crossing baseline arrival logit (near 0 instantaneous fill)
const RESTING_ARRIVAL_LOGIT: f32 = -6.0;

// classified(wire_fact): nanoseconds per second
const NS_TO_S: f64 = 1e-9;

/// Physical anchors extracted from an `Intervention`'s `OrderContext` for zero-shot survival init.
#[derive(Clone, Copy, Debug)]
pub(super) struct SurvivalAnchor {
    /// Prior logit for instantaneous arrival `pi_0_any` (before `post_only` mask).
    pub a0_prior: f32,
    /// Prior logit for instantaneous whole-given-any `q0_whole`.
    pub a0w_prior: f32,
    /// `1.0` if `post_only` (zero instantaneous arrival atom), else `0.0`.
    pub post_only: f32,
    /// `log(max(flow_rate / (1 + queue_ahead), MIN_PHYS_RATE))`.
    pub log_phys_rate: f32,
}

impl SurvivalAnchor {
    pub(super) fn from_intervention(
        immediate: bool,
        post_only: bool,
        executable_ratio: f32,
        queue_ahead_qty_raw: f32,
        recent_flow_rate: f32,
    ) -> Self {
        let ratio = executable_ratio.clamp(0.0, 1.0);
        let a0_prior = if post_only {
            RESTING_ARRIVAL_LOGIT
        } else if immediate || ratio > 0.0 {
            ARRIVAL_ANCHOR_SCALE * ratio - ARRIVAL_ANCHOR_SHIFT
        } else {
            RESTING_ARRIVAL_LOGIT
        };
        let a0w_prior = if ratio >= 1.0 - PROB_EPS {
            ARRIVAL_ANCHOR_SHIFT
        } else if ratio > 0.0 {
            ARRIVAL_ANCHOR_SCALE * ratio - ARRIVAL_ANCHOR_SHIFT
        } else {
            0.0
        };
        let phys_rate = (recent_flow_rate.max(0.0) / (1.0 + queue_ahead_qty_raw.max(0.0)))
            .max(MIN_PHYS_RATE);
        Self {
            a0_prior,
            a0w_prior,
            post_only: f32::from(post_only),
            log_phys_rate: phys_rate.ln(),
        }
    }
}

/// Differentiable survival outputs evaluated at horizon `t_s` (`[n, 1]`).
pub(super) struct SurvivalEval {
    /// `p_empty(t) = S_any(t)` in `(0, 1)`.
    pub p_empty: Tensor<2>,
    /// `p_partial(t) = (1 - S_any(t)) * R_part(t)` in `(0, 1)`.
    pub p_partial: Tensor<2>,
    /// `p_whole(t) = (1 - S_any(t)) * (1 - R_part(t))` in `(0, 1)`.
    pub p_whole: Tensor<2>,
    /// Learned conditional partial-fill mean fraction in `(0, 1)`.
    pub partial_mean: Tensor<2>,
}

/// Evaluate the monotone survival law at elapsed times `t_s` (`[n, 1]`, in seconds).
pub(super) fn evaluate(
    raw: &Tensor<2>,
    anchors: &[SurvivalAnchor],
    t_s: Tensor<2>,
) -> SurvivalEval {
    let d = raw.device();
    let n = anchors.len();
    let col = |vals: Vec<f32>| Tensor::<2>::from_data(TensorData::new(vals, [n, 1]), &d);

    let a0_prior = col(anchors.iter().map(|a| a.a0_prior).collect());
    let a0w_prior = col(anchors.iter().map(|a| a.a0w_prior).collect());
    let not_post = col(anchors.iter().map(|a| 1.0 - a.post_only).collect());
    let log_phys = col(anchors.iter().map(|a| a.log_phys_rate).collect());

    let pi0_any = sigmoid(a0_prior + raw.clone().narrow(1, 0, 1)) * not_post;
    let q0_whole = sigmoid(a0w_prior + raw.clone().narrow(1, 1, 1));
    let pi_inf = sigmoid(raw.clone().narrow(1, 2, 1));
    let r_inf = sigmoid(raw.clone().narrow(1, 3, 1));

    let base_rates = Tensor::<2>::from_data(
        TensorData::new(BASE_LOG_RATES.to_vec(), [1, SURVIVAL_COMPONENTS]),
        &d,
    );
    let alpha = softmax(raw.clone().narrow(1, 4, SURVIVAL_COMPONENTS), 1);
    let log_lam = (base_rates.clone()
        + log_phys.clone()
        + raw.clone().narrow(1, 10, SURVIVAL_COMPONENTS))
    .clamp(-LOG_RATE_CLAMP, LOG_RATE_CLAMP);
    let lam = log_lam.exp();

    let beta = softmax(raw.clone().narrow(1, 16, SURVIVAL_COMPONENTS), 1);
    let log_gam = (base_rates + log_phys + raw.clone().narrow(1, 22, SURVIVAL_COMPONENTS))
        .clamp(-LOG_RATE_CLAMP, LOG_RATE_CLAMP);
    let gam = log_gam.exp();

    let t_pos = t_s.clamp_min(0.0);
    let decay_any = (alpha * (lam * t_pos.clone()).neg().exp()).sum_dim(1);
    let decay_part = (beta * (gam * t_pos).neg().exp()).sum_dim(1);

    // S_any(t) = (1 - pi0_any) * (pi_inf + (1 - pi_inf) * sum_m alpha_m * exp(-lam_m * t))
    let one_minus_pi0 = pi0_any.neg().add_scalar(1.0);
    let one_minus_inf = pi_inf.clone().neg().add_scalar(1.0);
    let s_any = (one_minus_pi0 * (pi_inf + one_minus_inf * decay_any)).clamp(PROB_EPS, 1.0 - PROB_EPS);

    // R_part(t) = (1 - q0_whole) * (r_inf + (1 - r_inf) * sum_m beta_m * exp(-gam_m * t))
    let one_minus_q0 = q0_whole.neg().add_scalar(1.0);
    let one_minus_rinf = r_inf.clone().neg().add_scalar(1.0);
    let r_part = (one_minus_q0 * (r_inf + one_minus_rinf * decay_part)).clamp(PROB_EPS, 1.0 - PROB_EPS);

    let fill_any = s_any.clone().neg().add_scalar(1.0);
    let p_partial = (fill_any.clone() * r_part.clone()).clamp(PROB_EPS, 1.0 - PROB_EPS);
    let p_whole = (fill_any * r_part.clone().neg().add_scalar(1.0)).clamp(PROB_EPS, 1.0 - PROB_EPS);
    let partial_mean = sigmoid(raw.clone().narrow(1, 28, 1));

    SurvivalEval {
        p_empty: s_any,
        p_partial,
        p_whole,
        partial_mean,
    }
}

/// Convert nanoseconds to seconds as `f32` without `as` casts.
pub(super) fn ns_to_s_f32(ns: u64) -> f32 {
    // classified(wire_fact): 2^32 radix for exact u64 -> f64 conversion
    const RADIX32: f64 = 4_294_967_296.0;
    let hi = u32::try_from(ns >> 32).expect("high 32 bits fit in u32");
    let lo = u32::try_from(ns & 0xFFFF_FFFF).expect("low 32 bits fit in u32");
    let sec = (f64::from(hi) * RADIX32 + f64::from(lo)) * NS_TO_S;
    burn::tensor::ElementConversion::elem::<f32>(sec)
}

/// Compute exact negative log-likelihood for an interval-censored fill time `T in [lo_ns, hi_ns]`.
/// When `whole` is true, scores `P(T_whole in (lo, hi]) = p_whole(hi) - p_whole(lo)`;
/// otherwise scores `P(T_any in (lo, hi]) = S_any(lo) - S_any(hi)`.
pub(super) fn interval_nll(
    raw: &Tensor<2>,
    anchors: &[SurvivalAnchor],
    lo_s: Tensor<2>,
    hi_s: Tensor<2>,
    whole_mask: Tensor<2>,
) -> Tensor<2> {
    let at_lo = evaluate(raw, anchors, lo_s);
    let at_hi = evaluate(raw, anchors, hi_s);
    let any_mass = (at_lo.p_empty - at_hi.p_empty).clamp_min(PROB_EPS);
    let whole_mass = (at_hi.p_whole - at_lo.p_whole).clamp_min(PROB_EPS);
    let mass = whole_mass * whole_mask.clone() + any_mass * whole_mask.neg().add_scalar(1.0);
    mass.log().neg()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn survival_law_is_strictly_monotone_and_sums_to_one_across_all_horizons() {
        let d = Device::flex();
        let raw = Tensor::<2>::zeros([1, SURVIVAL_RAW], &d);
        let anchor = SurvivalAnchor::from_intervention(false, true, 0.0, 10.0, 2.5);
        let horizons = [0.0f32, 0.01, 0.1, 1.0, 10.0, 60.0, 600.0, 3600.0, 86400.0];
        let mut prev_empty = 1.0f32;
        let mut prev_whole = 0.0f32;
        for h in horizons {
            let t = Tensor::<2>::from_data(TensorData::new(vec![h], [1, 1]), &d);
            let ev = evaluate(&raw, &[anchor], t);
            let pe = ev.p_empty.into_data().try_to_vec::<f32>().expect("f32")[0];
            let pp = ev.p_partial.into_data().try_to_vec::<f32>().expect("f32")[0];
            let pw = ev.p_whole.into_data().try_to_vec::<f32>().expect("f32")[0];
            assert!((pe + pp + pw - 1.0).abs() < 1e-5, "sum != 1 at h={h}");
            assert!(pe <= prev_empty + 1e-6, "p_empty rose at h={h}: {pe} > {prev_empty}");
            assert!(pw >= prev_whole - 1e-6, "p_whole fell at h={h}: {pw} < {prev_whole}");
            assert!(1.0 - pw >= pe - 1e-6, "S_whole < S_any at h={h}");
            prev_empty = pe;
            prev_whole = pw;
        }
    }

    #[test]
    fn post_only_has_zero_instantaneous_arrival_while_crossing_ioc_anchors_high() {
        let d = Device::flex();
        let raw = Tensor::<2>::zeros([2, SURVIVAL_RAW], &d);
        let post = SurvivalAnchor::from_intervention(false, true, 1.0, 0.0, 1.0);
        let ioc = SurvivalAnchor::from_intervention(true, false, 1.0, 0.0, 1.0);
        let t0 = Tensor::<2>::zeros([2, 1], &d);
        let ev = evaluate(&raw, &[post, ioc], t0);
        let pe = ev.p_empty.into_data().try_to_vec::<f32>().expect("f32");
        let pw = ev.p_whole.into_data().try_to_vec::<f32>().expect("f32");
        assert!(pe[0] > 0.999, "post_only must not fill at t=0: {}", pe[0]);
        assert!(pw[1] > 0.9, "fully-covered crossing IOC should anchor >0.9 at t=0: {}", pw[1]);
    }
}
