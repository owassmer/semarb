//! The denominator belongs to a question at its actual evidence cut. Score
//! only reads made before the observation; give paired errors on identical
//! populations, rather than comparing a selective baseline to the full model.
#[path = "grades.rs"]
pub(super) mod grades;
use super::benchmark::count;
use exact::num::{Cmp, Q};
use latent::world::{dataset::Reference, tick, Cell, Estimate, LessonScore, Measure, Query};
use serde::Serialize;
use sha2::{Digest, Sha256};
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
            *self
                .decades
                .get_mut(decade)
                .ok_or("a spread past the last decade")? += 1;
            self.spreads.push(*s);
        }
        self.spreads.sort_by(f32::total_cmp);
        let Some(last) = self.spreads.len().checked_sub(1) else {
            return Ok(());
        };
        for (slot, tenths) in self.percentiles.iter_mut().zip(TENTHS) {
            // classified(objective_output): a percentile's place, in tenths of the lessons
            let at = last
                .checked_mul(tenths)
                .ok_or("a percentile index past usize")?
                / 10;
            *slot = *self
                .spreads
                .get(at)
                .ok_or("a percentile past the last lesson")?;
        }
        Ok(())
    }
}
/// Classify from the venue quantities, before any conversion to model coordinates.
#[derive(Clone, Copy)]
pub(super) enum Filled {
    Nothing,
    Part { fraction: f64, coordinate: f32 },
    Whole,
}
impl Filled {
    pub(super) fn of(filled: &Q, quantity: &Q) -> Result<Self, String> {
        if !quantity.is_positive() || (!filled.is_zero() && !filled.is_positive()) {
            return Err("invalid order or fill quantity".into());
        }
        if filled.is_zero() {
            return Ok(Self::Nothing);
        }
        match filled.compare(quantity) {
            Cmp::Greater => Err("fill exceeds order quantity".into()),
            Cmp::Equal => Ok(Self::Whole),
            Cmp::Less => {
                let ratio = proposer::qmath::q_div(filled, quantity).map_err(|e| e.to_string())?;
                let x = desk::outcome::observation::q_f64(&ratio);
                if !x.is_finite() || x <= 0. || x > 1. {
                    return Err("partial fraction outside numerical range".into());
                }
                let coordinate = latent::world::value(&ratio)?.min(1_f32.next_down());
                Ok(Self::Part {
                    fraction: x,
                    coordinate,
                })
            }
        }
    }
    /// The conditional query stores a float. Its endpoints identify two issued
    /// forecasts, so an interior training target must stay interior on disk.
    pub(super) fn fraction(self) -> f32 {
        match self {
            Self::Nothing => 0.,
            Self::Whole => 1.,
            Self::Part { coordinate, .. } => coordinate,
        }
    }
}

#[derive(Clone, Copy)]
pub(super) enum Outcome {
    Fill(Filled),
    Scalar { value: f32, cell: Option<Cell> },
}

/// Raw paired sums answer the sample question. The inverse inclusion weights
/// answer the corresponding question over the sampled order grid. Both sides
/// always have exactly the same denominator.
#[derive(Default, Serialize)]
struct Pair {
    n: u64,
    model_sse: f64,
    reference_sse: f64,
    weight: u128,
    weighted_model_sse: f64,
    weighted_reference_sse: f64,
}
impl Pair {
    fn add(&mut self, y: f64, model: f64, reference: f64, one_in: u64) {
        let ours = (y - model).powi(2);
        let theirs = (y - reference).powi(2);
        self.n += 1;
        self.model_sse += ours;
        self.reference_sse += theirs;
        self.weight += u128::from(one_in);
        self.weighted_model_sse += count(one_in) * ours;
        self.weighted_reference_sse += count(one_in) * theirs;
    }
}
#[derive(Default, Serialize)]
struct EstimateScore {
    model_sse: f64,
    weighted_model_sse: f64,
    paired: Pair,
}
impl EstimateScore {
    fn add(&mut self, y: f64, model: f64, reference: Option<f64>, one_in: u64) {
        self.model_sse += (y - model).powi(2);
        self.weighted_model_sse += count(one_in) * (y - model).powi(2);
        if let Some(r) = reference {
            self.paired.add(y, model, r, one_in);
        }
    }
}

#[derive(Default, Serialize)]
struct FillScores {
    /// Empty, partial and full in the same order as Estimate::fill.
    classes: [u64; 3],
    any: EstimateScore,
    whole: EstimateScore,
    fraction: EstimateScore,
    class_brier: f64,
    /// A single zero likelihood makes the total log loss infinite.
    finite_log_loss: f64,
    zero_likelihood: u64,
}
impl FillScores {
    fn add(
        &mut self,
        outcome: Filled,
        p: Estimate,
        reference: Option<Reference>,
        one_in: u64,
    ) -> Result<(), String> {
        let masses = p
            .fill
            .ok_or("fill forecast without class probabilities")?
            .map(f64::from);
        let [empty, partial, whole] = masses;
        // Three probabilities are normalized in binary32. Allow one unit
        // of rounding error per entry at the scale of their sum.
        let rounding = f64::from(f32::EPSILON) * 3.;
        if !p.mean.is_finite()
            || p.mean < whole - rounding
            || p.mean > partial + whole + rounding
            || masses.iter().any(|v| !(0.0..=1.0).contains(v))
            || (empty + partial + whole - 1.).abs() > rounding
        {
            return Err("invalid fill probability vector".into());
        }
        let (class, fraction) = match outcome {
            Filled::Nothing => (0, 0.),
            Filled::Part { fraction, .. } => (1, fraction),
            Filled::Whole => (2, 1.),
        };
        let (amount, any, full) = match reference {
            None => (None, None, None),
            Some(Reference::Fraction(x)) => (Some(f64::from(x)), None, None),
            Some(Reference::Fill {
                fraction,
                labels,
                filled,
                whole,
            }) => {
                if labels == 0 || whole > filled || filled > labels {
                    return Err("invalid table counts".into());
                }
                (
                    Some(f64::from(fraction)),
                    Some(count(filled) / count(labels)),
                    Some(count(whole) / count(labels)),
                )
            }
            Some(Reference::Price { .. } | Reference::Joint { .. }) => {
                return Err("non-fill benchmark for a fill".into())
            }
        };
        self.classes[class] += 1;
        self.any
            .add(f64::from(class != 0), partial + whole, any, one_in);
        self.whole.add(f64::from(class == 2), whole, full, one_in);
        self.fraction.add(fraction, p.mean, amount, one_in);
        if masses[class] == 0. {
            self.zero_likelihood += 1;
        } else {
            self.finite_log_loss -= masses[class].ln();
        }
        for (i, mass) in masses.into_iter().enumerate() {
            self.class_brier += (mass - f64::from(i == class)).powi(2);
        }
        Ok(())
    }
}

/// Point comparisons in initial ticks use the quoted law's location. Its
/// hurdle and tails enter the distributional score below.
#[derive(Default, Serialize)]
struct PriceScores {
    unchanged: Pair,
    table: Pair,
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
    weight: u128,
    #[serde(skip_serializing_if = "Option::is_none")]
    price: Option<PriceScores>,
    /// Unbounded price reads whose learned tail index `alpha <= 1.0` yields an infinite first
    /// moment (excluded from MSE point scoring per `CONSTITUTION.md` §5.2).
    #[serde(skip_serializing_if = "is_zero_u64")]
    infinite_mean_count: u64,
    alpha_min: Option<f64>,
    alpha_max: Option<f64>,
    bounded_mean: [Pair; 2],
    bounded_n: u64,
    bounded_sum_squared_error: f64,
    bounded_log_score: f64,
    #[serde(skip_serializing_if = "Option::is_none")]
    fill: Option<FillScores>,
}
#[derive(Default, Serialize)]
pub struct Report {
    pub inspect_only: bool,
    /// Grades removed on a correction, counted once even for multi-claim rows.
    pub withdrawn_targets: u64,
    pub withdrawn_rows: u64,
    pub withdrawn_claims: u64,
    pub refit_after_withdrawal: bool,
    /// The receipt requiring examples to be coded again from the clean origin.
    pub recoded_after_withdrawal_at: Option<u64>,
    /// Held-out questions that opened after a training label was withdrawn.
    pub withheld_after_withdrawal: u64,
    pub model_invalidated_at: Option<u64>,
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
    pub joint_orders: super::joint::Scores,
    pub native: NativeScore,
    pub retracted: u64,
    pub censored_paths: u64,
    /// Observed bid and ask labels at a partial fill, used for training only.
    pub conditional_partial: u64,
    pub horizons: Vec<u64>,
    pub test: BTreeMap<String, Score>,
}
pub(super) fn partial(measure: Measure) -> bool {
    matches!(measure, Measure::BidGiven { fraction } | Measure::AskGiven { fraction }
        if fraction > 0. && fraction < 1.)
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
        Measure::BidGiven { fraction: 0. } => "bid_given_empty",
        Measure::BidGiven { fraction: 1. } => "bid_given_full",
        Measure::BidGiven { .. } => "bid_given_partial",
        Measure::AskGiven { fraction: 0. } => "ask_given_empty",
        Measure::AskGiven { fraction: 1. } => "ask_given_full",
        Measure::AskGiven { .. } => "ask_given_partial",
    };
    let mut name = format!("{}:{kind}:{}", q.observation.origin, q.horizon_ns);
    if let Some(a) = &q.action {
        let side = match a.side {
            exact::schema::Side::Buy => "Buy",
            exact::schema::Side::Sell => "Sell",
        };
        name.push_str(&format!(":{:?}:{side}", a.basis));
        if a.immediate && a.basis == latent::world::Basis::Venue {
            name.push_str(":immediate");
        }
        if a.post_only {
            name.push_str(":post_only");
        }
    }
    name
}
impl Report {
    /// Add a batch's lesson figures ([`latent::world::Trainer::lesson_scores`]) to the task's
    /// score, uniform reference and spreads.
    pub fn add_lessons(&mut self, scores: BTreeMap<String, LessonScore>) -> Result<(), String> {
        for (task, score) in scores {
            self.add_lesson(&task, &score)?;
        }
        Ok(())
    }
    fn add_lesson(&mut self, task: &str, score: &LessonScore) -> Result<(), String> {
        let lessons = u64::try_from(score.lessons).map_err(|_| "lesson count")?;
        let nll = self.lesson_nll.entry(task.to_owned()).or_insert((0, 0.));
        nll.0 += lessons;
        nll.1 += score.nll;
        let uniform = self
            .lesson_uniform
            .entry(task.to_owned())
            .or_insert((0, 0.));
        uniform.0 += lessons;
        uniform.1 += score.uniform;
        self.lesson_spread
            .entry(task.to_owned())
            .or_default()
            .add(&score.spreads)?;
        Ok(())
    }
    pub fn score(
        &mut self,
        q: &Query,
        p: Estimate,
        outcome: Outcome,
        table: Option<Reference>,
    ) -> Result<(), String> {
        let s = self.test.entry(label(q)).or_default();
        if q.bounded().is_some() {
            let Outcome::Scalar { value, .. } = outcome else {
                return Err("fill for a bounded settlement".into());
            };
            grades::Fix::new(q, p, value)?.add(s);
            return Ok(());
        }
        let one_in = match &q.action {
            Some(a) => a.one_in,
            None => q.observation.one_in,
        };
        if one_in == 0 || !p.mean.is_finite() {
            return Err("invalid inclusion probability or forecast".into());
        }
        s.observed += 1;
        s.weight += u128::from(one_in);
        let (y, cell) = match outcome {
            Outcome::Fill(filled) => {
                return s.fill.get_or_insert_default().add(filled, p, table, one_in);
            }
            Outcome::Scalar { value, cell } => (value, cell),
        };
        let target = f64::from(y);
        if !target.is_finite() || p.fill.is_some() {
            return Err("invalid scalar score".into());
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
            // Pillar 5 fix: score the TRUE hurdle-mixture expectation
            // E[Delta_k] = (1 - p_stay) * E_cont[Delta_k] rather than raw continuous `location`.
            let expected = tick::mixture_mean_f64(
                location,
                log_scale,
                alpha,
                law.stays.map(f64::from),
                q.price_grid_bounds()?,
            )?;
            match expected {
                Some(pred_shift) => {
                    let price = s.price.get_or_insert_default();
                    price.unchanged.add(value, pred_shift, 0., one_in);
                    match table {
                        Some(Reference::Price { steps, .. }) => {
                            price.table.add(value, pred_shift, steps, one_in);
                        }
                        Some(Reference::Fraction(_) | Reference::Fill { .. } | Reference::Joint { .. }) => {
                            return Err("non-price benchmark for a price".into());
                        }
                        None => {}
                    }
                }
                None => {
                    s.infinite_mean_count += 1;
                }
            }
        } else if table.is_some() {
            return Err("price benchmark without its own initial quote".into());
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

fn is_zero_u64(v: &u64) -> bool {
    *v == 0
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

/// A compatible set is one masked observation. Its log score uses the
/// probability of the entire set. Only a singleton identifies a discrete
/// outcome and therefore a multiclass Brier score.
#[derive(Default, Serialize)]
pub struct NativeScore {
    pub observations: u64,
    pub weight: u128,
    pub finite_nll: f64,
    pub zero_mass: u64,
    pub uniform_nll: f64,
    pub identified_weight: u128,
    pub brier_sum: f64,
    pub uniform_brier_sum: f64,
}

impl NativeScore {
    pub fn observe(&mut self, probabilities: &[f32], compatible: &[bool], one_in: u64) -> Result<(), String> {
        use desk::outcome::{forecast::normalized, observation::q_f64};
        if one_in == 0 || probabilities.len() != compatible.len() || !compatible.contains(&true) {
            return Err("invalid joint scoring observation".into());
        }
        let cells = normalized(probabilities)?;
        let mut mass = Q::zero();
        let mut hits = 0;
        for (p, &included) in cells.iter().zip(compatible) {
            if included {
                mass = mass.add(p);
                hits += 1;
            }
        }
        let total = count(u64::try_from(cells.len()).map_err(|_| "joint support size")?);
        let weight = count(one_in);
        self.observations += 1;
        self.weight += u128::from(one_in);
        if mass == Q::zero() {
            self.zero_mass += 1;
        } else {
            self.finite_nll -= weight * q_f64(&mass).ln();
        }
        self.uniform_nll += weight * (total / count(hits)).ln();
        if hits == 1 {
            self.identified_weight += u128::from(one_in);
            let brier = cells.iter().zip(compatible)
                .map(|(p, &yes)| (q_f64(p) - f64::from(yes)).powi(2))
                .sum::<f64>();
            self.brier_sum += weight * brier;
            self.uniform_brier_sum += weight * (1.0 - 1.0 / total);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn half() -> Estimate {
        // Half the order with certainty. This has the same mean fraction as
        // equal chances of trading zero or the whole order.
        Estimate {
            mean: 0.5,
            mean_is_finite: true,
            deviation: 0.,
            df: None,
            fill: Some([0., 1., 0.]),
            law: None,
            epistemic: latent::world::Epistemic::default(),
        }
    }

    #[test]
    fn equal_fraction_can_have_opposite_execution_risk() -> Result<(), String> {
        let mut s = FillScores::default();
        let half_fill = Filled::of(&Q::one(), &Q::from_u64(2))?;
        let table = Reference::Fill {
            fraction: 0.5,
            labels: 2,
            filled: 1,
            whole: 1,
        };
        s.add(half_fill, half(), Some(table), 7)?;
        assert_eq!(s.classes, [0, 1, 0]);
        assert_eq!(s.class_brier, 0.);
        assert_eq!(s.fraction.paired.model_sse, 0.);
        assert_eq!(s.fraction.paired.reference_sse, 0.);
        assert_eq!(s.any.paired.model_sse, 0.);
        assert_eq!(s.whole.paired.model_sse, 0.);
        assert_eq!(s.any.paired.reference_sse, 0.25);
        assert_eq!(s.whole.paired.reference_sse, 0.25);
        assert_eq!(s.any.paired.weighted_reference_sse, 1.75);
        // No class frequencies can be inferred from a stored fraction alone.
        s.add(Filled::Whole, half(), Some(Reference::Fraction(0.5)), 3)?;
        s.add(Filled::Nothing, half(), None, 5)?;
        assert_eq!(s.classes, [1, 1, 1]);
        assert_eq!(s.any.paired.n, 1);
        assert_eq!(s.whole.paired.n, 1);
        assert_eq!(s.fraction.paired.n, 2);
        assert_eq!(s.fraction.paired.weight, 10);
        assert_eq!(s.fraction.paired.weighted_model_sse, 0.75);
        assert_eq!(s.fraction.weighted_model_sse, 2.);
        assert_eq!(s.zero_likelihood, 2);
        assert_eq!(s.class_brier, 4.);
        Ok(())
    }

    #[test]
    fn a_partial_fill_cannot_round_into_a_full_fill() -> Result<(), String> {
        let qty = Q::from_u64(100_000_000);
        let observed = Filled::of(&qty.sub(&Q::one()), &qty)?;
        assert!(matches!(observed, Filled::Part { .. }));
        assert!(observed.fraction() > 0. && observed.fraction() < 1.);
        let mut s = FillScores::default();
        s.add(observed, half(), None, 1)?;
        assert_eq!(s.classes, [0, 1, 0]);
        assert_eq!(s.whole.model_sse, 0.);
        assert!(s.fraction.model_sse < 0.25);
        assert!(Filled::of(&qty.add(&Q::one()), &qty).is_err());
        assert!(Filled::of(&Q::zero(), &Q::zero()).is_err());
        assert!(Filled::of(&Q::one().neg(), &qty).is_err());
        let mut broken = half();
        broken.fill = Some([0., 1., 1.]);
        assert!(s.add(observed, broken, None, 1).is_err());
        broken.fill = Some([0., 0., 1.]);
        assert!(s.add(observed, broken, None, 1).is_err());
        Ok(())
    }
}
