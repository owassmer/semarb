//! The denominator belongs to a question at its actual evidence cut. Score
//! only reads made before the observation; give paired errors on identical
//! populations, rather than comparing a selective baseline to the full model.
use latent::world::{tick, Cell, Estimate, LessonScore, Measure, Query};
use sha2::{Digest, Sha256};
use serde::Serialize;
use std::collections::BTreeMap;

/// The energy spreads of one task's scored lessons: each lesson's largest alternative energy less
/// its smallest, so how far apart the reader holds its alternatives at all. A spread of s lets the
/// reader weigh no alternative more than e^s times another, so lessons whose spread is near zero
/// are read near uniformly whatever the training made of their compatible alternatives.
#[derive(Default, Serialize)]
pub struct Spread {
    /// Lessons by the decade their spread falls in, in nats: below 1e-4, then [1e-4, 1e-3),
    /// [1e-3, 1e-2), [1e-2, 0.1), [0.1, 1), [1, 10), and 10 or more.
    // classified(objective_output): one count per decade of the spread, seven decades in all
    pub decades: [u64; 7],
    /// The spread at the 0th, 10th, 50th, 90th and 100th percentile of the lessons.
    // classified(objective_output): five percentiles
    pub percentiles: [f32; 5],
    #[serde(skip)]
    spreads: Vec<f32>,
}
impl Spread {
    fn add(&mut self, spreads: &[f32]) -> Result<(), String> {
        // classified(objective_output): the decade edges of a spread, in nats
        const EDGES: [f32; 6] = [1e-4, 1e-3, 1e-2, 1e-1, 1., 10.];
        // classified(objective_output): the reported percentiles, in tenths of the lessons
        const TENTHS: [usize; 5] = [0, 1, 5, 9, 10];
        for s in spreads {
            if !s.is_finite() || *s < 0. {
                return Err("a lesson's spread is not finite and non-negative".into());
            }
            let decade = EDGES.iter().take_while(|edge| *s >= **edge).count();
            *self.decades.get_mut(decade).ok_or("a spread past the last decade")? += 1;
            self.spreads.push(*s);
        }
        self.spreads.sort_by(f32::total_cmp);
        let Some(last) = self.spreads.len().checked_sub(1) else {
            return Ok(());
        };
        for (slot, tenths) in self.percentiles.iter_mut().zip(TENTHS) {
            // classified(objective_output): a percentile's place, in tenths of the lessons
            let at = last.checked_mul(tenths).ok_or("a percentile index past usize")? / 10;
            *slot = *self.spreads.get(at).ok_or("a percentile past the last lesson")?;
        }
        Ok(())
    }
}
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
    /// Reads of a price: how many, the summed negative log mass of the cell of the venue's grid
    /// each came to (`latent::world::tick`, at least zero), a randomized probability integral
    /// transform's histogram in tenths (flat where the law is calibrated), the model's squared
    /// error in steps of the grid beside the quote's own (zero steps from itself), and the tail
    /// index's range.
    cells: u64,
    cell_nll: f64,
    pit: [u64; 10],
    in_steps: Pair,
    alpha_min: Option<f64>,
    alpha_max: Option<f64>,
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
    /// Each task's uniform reference over the same lessons: their count and summed ln(n/k), what
    /// a reader weighing each lesson's n alternatives alike puts on its k compatible ones. A
    /// lesson score below it is what the weights know beyond chance.
    pub lesson_uniform: BTreeMap<String, (u64, f64)>,
    /// Each task's lesson energy spreads over the same lessons ([`Spread`]).
    pub lesson_spread: BTreeMap<String, Spread>,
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
    /// `--budget`: time drawing at the sample's ticks, each standing book's admission included.
    pub sample_ns: u128,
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
    /// `fit`: the segments trained on and, where the held-out window chose them, the tape it left
    /// after their cut; whether the reader was fixed or taught, and a fixed reader's readings read
    /// and found.
    pub fit: serde_json::Value,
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
    /// The digest of the coder whose readings this run kept and found (`--readings`).
    pub readings: Option<[u8; 32]>,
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
    /// Add a batch's lesson figures ([`latent::world::Trainer::lesson_scores`]) to the task's
    /// score, uniform reference and spreads.
    pub fn add_lessons(&mut self, scores: BTreeMap<String, LessonScore>) -> Result<(), String> {
        for (task, score) in scores {
            let lessons = u64::try_from(score.lessons).map_err(|_| "lesson count")?;
            let nll = self.lesson_nll.entry(task.clone()).or_insert((0, 0.));
            nll.0 += lessons;
            nll.1 += score.nll;
            let uniform = self.lesson_uniform.entry(task.clone()).or_insert((0, 0.));
            uniform.0 += lessons;
            uniform.1 += score.uniform;
            self.lesson_spread.entry(task).or_default().add(&score.spreads)?;
        }
        Ok(())
    }
    pub fn score(
        &mut self,
        q: &Query,
        p: Estimate,
        y: f32,
        table: Option<f32>,
        cell: Option<Cell>,
    ) -> Result<(), String> {
        let s = self.test.entry(label(q)).or_default();
        let target = f64::from(y);
        if !target.is_finite() || !p.mean.is_finite() {
            return Err("nonfinite score".into());
        }
        s.observed += 1;
        if let Some(full) = q.bounded() {
            let anchors = q.anchors();
            let p = (p.mean / f64::from(full)).clamp(f64::EPSILON, 1. - f64::EPSILON);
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
            return Ok(());
        }
        if let Some(probs) = p.fill {
            s.table.add(target, p.mean, table);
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
            return Ok(());
        }
        // A read of a price, in its frame: steps of the grid from its quote.
        let law = p.law.ok_or("a read of a price with no law")?;
        let cell = cell.ok_or("a read of a price with no cell of its grid")?;
        let (location, log_scale, alpha) = (
            f64::from(law.location),
            f64::from(law.log_scale),
            f64::from(law.alpha),
        );
        let grid = tick::Cell {
            lo: cell.lo.map(f64::from),
            hi: cell.hi.map(f64::from),
        };
        let stayed = cell.value == 0.;
        let hurdle = law.stays.map(|logit| tick::Hurdle {
            logit: f64::from(logit),
            at_anchor: stayed,
        });
        s.cells += 1;
        s.cell_nll += tick::cell_nll_f64(grid, location, log_scale, alpha, hurdle)?;
        let relation = if stayed {
            tick::AnchorCell::Same
        } else if cell.value > 0. {
            tick::AnchorCell::Below
        } else {
            tick::AnchorCell::Above
        };
        let (p_lo, p_hi) = tick::pit_interval_f64(
            grid,
            location,
            log_scale,
            alpha,
            law.stays.map(|logit| (f64::from(logit), relation)),
        )?;
        // The randomizing draw: a digest of the read, so a rerun scores alike.
        let mut h = Sha256::new();
        h.update(q.observation.cut.to_le_bytes());
        h.update(label(q).as_bytes());
        h.update(y.to_bits().to_le_bytes());
        let d: [u8; 32] = h.finalize().into();
        let pit = tick::randomized_pit_f64(p_lo, p_hi, draw(&d))?;
        let bins = u32::try_from(s.pit.len()).map_err(|_| "a histogram's width")?;
        let bin = (1..bins)
            .filter(|k| pit >= f64::from(*k) / f64::from(bins))
            .count();
        if let Some(slot) = s.pit.get_mut(bin) {
            *slot += 1;
        }
        let value = f64::from(cell.value);
        if law.stays.is_some() {
            s.in_steps.n += 1;
            s.in_steps.model_sse += (value - location).powi(2);
            s.in_steps.reference_sse += value.powi(2);
        }
        s.alpha_min = Some(match s.alpha_min {
            Some(a) => a.min(alpha),
            None => alpha,
        });
        s.alpha_max = Some(match s.alpha_max {
            Some(a) => a.max(alpha),
            None => alpha,
        });
        Ok(())
    }
}

/// A draw in [0, 1) from a digest's first 53 bits, exactly representable, so a rerun draws alike.
fn draw(d: &[u8; 32]) -> f64 {
    // classified(wire_fact): two bytes and the low 5 bits of a third: the 21 bits above the low word
    let high = u32::from_le_bytes([d[0], d[1], d[2] & 0x1f, 0]);
    let low = u32::from_le_bytes([d[4], d[5], d[6], d[7]]);
    // The fraction (high · 2^32 + low) / 2^53, each power the range of the word it places.
    let word = f64::from(u32::MAX) + 1.;
    let top = f64::from(u32::from_le_bytes([0xff, 0xff, 0x1f, 0])) + 1.;
    (f64::from(high) * word + f64::from(low)) / (top * word)
}
