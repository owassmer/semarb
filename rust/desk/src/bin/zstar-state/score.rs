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
    market: Pair,
    bounded_mean: Pair,
    bounded_n: u64,
    bounded_sum_squared_error: f64,
    bounded_log_score: f64,
    table: Pair,
    fill_log_loss: f64,
    fill_brier: f64,
}
#[derive(Default, Serialize)]
pub struct Report {
    pub first_seq: Option<u64>,
    pub timing: serde_json::Value,
    pub changes: u64,
    pub last_seq: Option<u64>,
    pub training_examples: u64,
    pub reader_steps: u64,
    pub steps: u64,
    pub parameters: usize,
    pub training_loss_last: Option<f32>,
    pub trained_through: Option<u64>,
    pub checkpoint_sha256: Option<[u8; 32]>,
    pub prefix_sha256: Option<[u8; 32]>,
    pub issued_to_file: u64,
    pub predictions: u64,
    pub censored: u64,
    pub gaps: u64,
    pub decode_errors: u64,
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
        Measure::ConditionalMid { .. } => "conditional_mid",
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
        s.market.add(target, mean, q.center());
        if let Some(full) = q.bounded() {
            let p = (mean / f64::from(full)).clamp(f64::EPSILON, 1. - f64::EPSILON);
            let normalized = target / f64::from(full);
            if !(0.0..=1.0).contains(&normalized) {
                return Err("observed fix outside declared support".into());
            }
            s.bounded_n += 1;
            s.bounded_sum_squared_error += (normalized - p).powi(2);
            s.bounded_log_score -= normalized * p.ln() + (1. - normalized) * (1. - p).ln();
            s.bounded_mean
                .add(normalized, p, q.center().map(|c| c / full));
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
        } else {
            let sigma = f64::from(p.deviation);
            s.sum_negative_log_density +=
                sigma.ln() + 0.5 * ((err / sigma).powi(2) + std::f64::consts::TAU.ln());
            s.within_one_sigma += u64::from(err.abs() <= sigma);
        }
        Ok(())
    }
}
