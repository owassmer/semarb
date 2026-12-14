//! The denominator belongs to a question at its actual evidence cut. Score
//! only reads made before the observation; give paired errors on identical
//! populations, rather than comparing a selective baseline to the full model.
use latent::world::{Estimate, Measure, Query};
use serde::Serialize;
use std::collections::BTreeMap;
#[derive(Default, Serialize)]
pub struct Pair {
    n: u64,
    model_sse: f64,
    reference_sse: f64,
}
impl Pair {
    fn add(&mut self, y: f64, p: f64, r: Option<f32>) {
        if let Some(b) = r {
            self.n += 1;
            self.model_sse += (y - p).powi(2);
            self.reference_sse += (y - f64::from(b)).powi(2);
        }
    }
}
#[derive(Default, Serialize)]
pub struct Score {
    observed: u64,
    sum_squared_error: f64,
    sum_absolute_error: f64,
    sum_negative_log_density: f64,
    within_one_sigma: u64,
    df_count: u64,
    df_sum: f64,
    df_min: Option<f64>,
    df_max: Option<f64>,
    heavy_tail_count: u64,
    /// The model beside each side of the quote the read is anchored on, on identical
    /// populations: the read's own side first, and a settlement's ask second.
    market: [Pair; 2],
    bounded_mean: [Pair; 2],
    bounded_n: u64,
    bounded_sum_squared_error: f64,
    bounded_log_score: f64,
    table: Pair,
    fill_log_loss: f64,
    fill_brier: f64,
}
#[derive(Default, Serialize)]
pub struct Report {
    pub inspect_only: bool,
    /// `examples`: the sealed segments and the rows of the set this run has written.
    pub rows: Option<(u64, u64)>,
    /// What sampling drew, where observations are drawn (`super::sample::Census`).
    pub sample: serde_json::Value,
    /// Lessons System One's fold taught, by task: queued for training, or scored prospectively.
    pub lessons: BTreeMap<String, u64>,
    /// Each task's prospective lesson score: lessons scored and their summed negative log mass
    /// on the readings each settlement found compatible.
    pub lesson_nll: BTreeMap<String, (u64, f64)>,
    /// Lessons settled inside the evidence the checkpoint was trained on, so not prospective.
    pub lessons_in_training_evidence: u64,
    /// System One's census at the end of the run.
    pub system_one: BTreeMap<String, u64>,
    pub backward_passes: u64,
    pub differentiated: u64,
    pub peak_active: usize,
    pub unpriced: BTreeMap<String, u64>,
    pub distinct_observations_per_batch: u64,
    pub source_uses: u64,
    pub source_encodings: u64,
    pub tokens: u64,
    pub wall_ns: u128,
    pub evidence_ns: u64,
    pub fold_ns: u128,
    pub history_ns: u128,
    /// Time folding System One, its readings and its lessons.
    pub system_one_ns: u128,
    pub panel_ns: u128,
    /// Time building observations: the history's read of the state at the cut, coding the
    /// subjects it first meets included, and compiling the listing's settlement.
    pub observation_ns: u128,
    /// `examples`: time writing rows and sealing segments.
    pub rows_ns: u128,
    pub backward_and_forward_ns: u128,
    pub gpu_wait_ns: u128,
    pub first_seq: Option<u64>,
    pub timing: serde_json::Value,
    /// What recall cost and how near the exhaustive ranking it came (`latent::world::RecallCensus`).
    pub recall: serde_json::Value,
    pub changes: u64,
    pub last_seq: Option<u64>,
    pub training_examples: u64,
    pub reader_gradient_batches: u64,
    pub economic_decisions: u64,
    pub steps: u64,
    pub parameters: usize,
    pub training_loss_last: Option<f32>,
    pub grad_norm_last: Option<f32>,
    pub grad_norm_max: f32,
    pub learned_timescales_s: Vec<f32>,
    pub learned_tail_df: Vec<f32>,
    pub trained_through: Option<u64>,
    pub checkpoint_sha256: Option<[u8; 32]>,
    pub prefix_sha256: Option<[u8; 32]>,
    pub prior_sha256: Option<[u8; 32]>,
    pub issued_to_file: u64,
    pub predictions: u64,
    pub censored: u64,
    pub gaps: u64,
    pub decode_errors: u64,
    pub errors_by_channel: BTreeMap<String, u64>,
    pub incomplete_sources: u64,
    pub stale_book_updates: u64,
    pub overlap_with_training: u64,
    pub observations: u64,
    pub targets: BTreeMap<String, u64>,
    pub support_errors: BTreeMap<String, u64>,
    pub action_refusals: BTreeMap<String, u64>,
    pub actions: u64,
    pub public_grade_labels: u64,
    pub retracted: u64,
    pub censored_paths: u64,
    pub conditional_partial: u64,
    pub horizons: Vec<u64>,
    pub test: BTreeMap<String, Score>,
}
pub fn label(q: &Query) -> String {
    let kind = match q.measure {
        Measure::Bid => "bid",
        Measure::Ask => "ask",
        Measure::Print => "print",
        Measure::Settlement if q.observation.book_seq.is_none() => "listing_fix",
        Measure::Settlement => "fix",
        Measure::Fill => "fill",
        Measure::Entry => "entry",
        Measure::Exit => "exit",
        Measure::BidGiven { .. } => "conditional_bid",
        Measure::AskGiven { .. } => "conditional_ask",
    };
    let mut name = format!("{}:{kind}:{}", q.observation.origin, q.horizon_ns);
    if let Some(a) = &q.action {
        name.push_str(&format!(":{:?}", a.basis));
    }
    name
}
impl Report {
    pub fn score(
        &mut self,
        q: &Query,
        p: Estimate,
        y: f32,
        table: Option<f32>,
    ) -> Result<(), String> {
        let s = self.test.entry(label(q)).or_default();
        let target = f64::from(y);
        let mean = f64::from(p.mean);
        let err = target - mean;
        if !target.is_finite() || !mean.is_finite() {
            return Err("nonfinite score".into());
        }
        s.observed += 1;
        s.sum_absolute_error += err.abs();
        s.sum_squared_error += err * err;
        let anchors = q.anchors();
        for (pair, anchor) in s.market.iter_mut().zip(anchors) {
            pair.add(target, mean, anchor);
        }
        if let Some(full) = q.bounded() {
            let p = (mean / f64::from(full)).clamp(f64::EPSILON, 1. - f64::EPSILON);
            let normalized = target / f64::from(full);
            if !(0.0..=1.0).contains(&normalized) {
                return Err("observed fix outside declared support".into());
            }
            s.bounded_n += 1;
            s.bounded_sum_squared_error += (normalized - p).powi(2);
            s.bounded_log_score -= normalized * p.ln() + (1. - normalized) * (1. - p).ln();
            for (pair, anchor) in s.bounded_mean.iter_mut().zip(anchors) {
                pair.add(normalized, p, anchor.map(|c| c / full));
            }
        }
        s.table.add(target, mean, table);
        if let Some(probs) = p.fill {
            let class = if y == 0. {
                0
            } else if y == 1. {
                2
            } else {
                1
            };
            s.fill_log_loss -= f64::from(probs[class]).ln();
            for (i, mass) in probs.iter().enumerate() {
                s.fill_brier += (f64::from(*mass) - f64::from(i == class)).powi(2);
            }
        } else if q.bounded().is_none() {
            // Exact proper Student-t(nu) negative log-density over all nu > 0 using the
            // model's own predicted degrees of freedom and scale parameter sigma.
            let nu = f64::from(p.df.ok_or("continuous estimate missing degrees of freedom")?);
            let sigma = f64::from(p.deviation);
            if !nu.is_finite() || nu <= 0.0 || !sigma.is_finite() || sigma <= 0.0 {
                return Err("invalid Student-t parameters".into());
            }
            let z = err / sigma;
            let norm_const = ln_gamma_f64(0.5 * nu) - ln_gamma_f64(0.5 * (nu + 1.0))
                + 0.5 * (std::f64::consts::PI * nu).ln();
            s.sum_negative_log_density +=
                norm_const + sigma.ln() + 0.5 * (nu + 1.0) * (z * z / nu).ln_1p();
            s.within_one_sigma += u64::from(err.abs() <= sigma);
            s.df_count += 1;
            s.df_sum += nu;
            s.df_min = Some(match s.df_min {
                Some(v) => v.min(nu),
                None => nu,
            });
            s.df_max = Some(match s.df_max {
                Some(v) => v.max(nu),
                None => nu,
            });
            // classified(objective_output): Student-t(nu) variance diverges iff nu <= 2
            s.heavy_tail_count += u64::from(nu <= 2.0);
        }
        Ok(())
    }
}

fn ln_gamma_f64(x: f64) -> f64 {
    let z = x + 3.0;
    let inv = 1.0 / z;
    let inv2 = inv * inv;
    let inv3 = inv2 * inv;
    let inv5 = inv3 * inv2;
    let stirling = (z - 0.5) * z.ln() - z + 0.5 * std::f64::consts::TAU.ln() + inv / 12.0
        - inv3 / 360.0
        + inv5 / 1260.0;
    stirling - x.ln() - (x + 1.0).ln() - (x + 2.0).ln()
}
