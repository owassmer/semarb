//! Format-6 cross-tape and prospective graduation evaluation (`zstar-state evaluate`).
//!
//! Scores a saved Format-6 checkpoint on any Format-6 example set, emitting every graduation
//! gate metric in one exact JSON report:
//! 1. Strict causality enforcement (`--diagnostic false`: same tape => `obs.cut > through`;
//!    different tape => `obs.at.wall_ns > max_maturity_wall_ns`) + zero-likelihood/PIT hygiene.
//! 2. Censored & exact-interval survival NLL (`right_censored_empty`, `right_censored_partial`,
//!    `interval`) plus multi-horizon survival monotonicity audit.
//! 3. Per-`(origin, basis, buy, immediate, post_only, horizon)` 4-cell `(whole, paid)` joint
//!    breakdown comparing model vs. uniform vs. `psi_theta = 0` independent-marginal ablation vs.
//!    paired empirical joint count table (`Reference::Joint`), plus empirical per-stratum TV
//!    residual (direct honest drift input for Stage #3 `Design`).
//! 4. Epistemic calibration telemetry (`mahalanobis_z`, `head_tv_spread`, `recall_max_sim`
//!    quantiles, `missing_sources_rows`, and error-vs-spread stratification).

use super::{
    benchmark::count,
    score::{label, Filled, Outcome, Report},
};
use exact::schema::Side;
use latent::world::{
    dataset::{Reader, Reference},
    device, parse_reader_dtype, Epistemic, Example, FillObservation, FloatDType, Lesson,
    MarginalAnchor, Native, Query, Target, Trainer,
};
use serde::Serialize;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf, sync::Arc, time::Instant};

pub(super) struct EvaluateOptions {
    pub checkpoint: PathBuf,
    pub rows: PathBuf,
    pub reader: PathBuf,
    pub report: PathBuf,
    pub device: String,
    pub reader_dtype: FloatDType,
    pub batch: usize,
    pub readings: Option<PathBuf>,
    pub diagnostic: bool,
}

impl EvaluateOptions {
    pub(super) fn parse(mut args: impl Iterator<Item = String>) -> Result<Self, String> {
        let mut fields = BTreeMap::new();
        while let Some(flag) = args.next() {
            let value = args
                .next()
                .ok_or_else(|| format!("missing {flag} value"))?;
            if fields.insert(flag, value).is_some() {
                return Err("duplicate argument".into());
            }
        }
        let mut path = |name: &str| {
            fields
                .remove(name)
                .map(PathBuf::from)
                .ok_or_else(|| format!("missing {name}"))
        };
        let checkpoint = path("--checkpoint")?;
        let rows = path("--rows")?;
        let reader = path("--reader")?;
        let report = path("--report")?;
        let device = match fields.remove("--device") {
            Some(d) => d,
            None => "flex".into(),
        };
        let reader_dtype = match fields.remove("--reader-dtype") {
            Some(s) => parse_reader_dtype(&s)?,
            None => FloatDType::F32,
        };
        let batch: usize = match fields.remove("--batch") {
            Some(b) => b.parse().map_err(|_| "invalid --batch")?,
            None => 256,
        };
        if batch == 0 {
            return Err("invalid --batch".into());
        }
        let readings = fields.remove("--readings").map(PathBuf::from);
        let diagnostic = match fields.remove("--diagnostic").as_deref() {
            None | Some("false") => false,
            Some("true") => true,
            Some(other) => return Err(format!("--diagnostic takes true or false, not {other}")),
        };
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(Self {
            checkpoint,
            rows,
            reader,
            report,
            device,
            reader_dtype,
            batch,
            readings,
            diagnostic,
        })
    }
}

struct PendingEval {
    query: Query,
    outcome: Outcome,
    table: Option<Reference>,
}

#[derive(Default, Serialize)]
struct SurvivalEvalReport {
    right_censored_empty_n: u64,
    right_censored_empty_nll: f64,
    right_censored_partial_n: u64,
    right_censored_partial_nll: f64,
    interval_n: u64,
    interval_nll: f64,
    monotonicity_checked: u64,
    monotonicity_violations: u64,
}

#[derive(Default, Serialize)]
struct JointStratumScore {
    observations: u64,
    cells: [u64; 4],
    weighted_trials: f64,
    model_nll: f64,
    model_brier: f64,
    uniform_nll: f64,
    uniform_brier: f64,
    marginal_ablation_nll: f64,
    marginal_ablation_brier: f64,
    zero_mass: u64,
    paired_table_trials: f64,
    paired_model_brier: f64,
    paired_table_brier: f64,
    paired_model_nll: f64,
    paired_table_nll: f64,
    predicted_sum: [f64; 4],
    empirical_sum: [f64; 4],
    empirical_tv_residual: f64,
}

// classified(measured_machine): positive floor preventing log(0) in paired table NLL diagnostics
const EVAL_PROB_FLOOR: f64 = 1e-12;
// classified(measured_machine): binary32 rounding tolerance for survival horizon monotonicity check
const MONO_TOL: f64 = 1e-5;

impl JointStratumScore {
    fn observe(
        &mut self,
        model_p: &[f32],
        marginal_p: &[f32],
        compatible: &[bool],
        table_probs: Option<[f32; 4]>,
        one_in: u64,
    ) -> Result<Option<f64>, String> {
        // classified(wire_fact): 4-cell (whole, paid) order-payoff joint outcome cardinality
        const FOUR: usize = 4;
        if model_p.len() != FOUR || marginal_p.len() != FOUR || compatible.len() != FOUR {
            return Err("non-4-cell joint observation in stratum scorer".into());
        }
        let w = count(one_in);
        let hit_count = compatible.iter().filter(|&&b| b).count();
        if hit_count == 0 {
            return Err("joint observation with empty compatible set".into());
        }
        self.observations += 1;
        self.weighted_trials += w;
        let model_mass: f64 = model_p
            .iter()
            .zip(compatible)
            .filter_map(|(&p, &ok)| ok.then_some(f64::from(p)))
            .sum();
        let marg_mass: f64 = marginal_p
            .iter()
            .zip(compatible)
            .filter_map(|(&p, &ok)| ok.then_some(f64::from(p)))
            .sum();
        if model_mass <= 0.0 {
            self.zero_mass += 1;
        } else {
            self.model_nll -= w * model_mass.ln();
        }
        self.marginal_ablation_nll -= w * marg_mass.max(EVAL_PROB_FLOOR).ln();
        let hit_f = f64::from(u32::try_from(hit_count).map_err(|_| "hit count")?);
        self.uniform_nll += w * (4.0 / hit_f).ln();

        let mut single_brier = None;
        if hit_count == 1 {
            if let Some(hit) = compatible.iter().position(|&b| b) {
                self.cells[hit] += 1;
                let brier = |probs: &[f32]| -> f64 {
                    probs
                        .iter()
                        .enumerate()
                        .map(|(i, &p)| (f64::from(p) - f64::from(i == hit)).powi(2))
                        .sum()
                };
                let mb = brier(model_p);
                let ab = brier(marginal_p);
                self.model_brier += w * mb;
                self.marginal_ablation_brier += w * ab;
                self.uniform_brier += w * 0.75;
                single_brier = Some(mb);
                for (i, &p) in model_p.iter().enumerate() {
                    self.predicted_sum[i] += w * f64::from(p);
                }
                self.empirical_sum[hit] += w;
                if let Some(tp) = table_probs {
                    let tb = brier(&tp);
                    self.paired_table_trials += w;
                    self.paired_model_brier += w * mb;
                    self.paired_table_brier += w * tb;
                    self.paired_model_nll -= w * f64::from(model_p[hit]).max(EVAL_PROB_FLOOR).ln();
                    self.paired_table_nll -= w * f64::from(tp[hit]).max(EVAL_PROB_FLOOR).ln();
                }
            }
        }
        Ok(single_brier)
    }

    fn finalize(&mut self) {
        let total: f64 = self.empirical_sum.iter().sum();
        if total > 0.0 {
            let mut tv = 0.0f64;
            for i in 0..4 {
                let emp = self.empirical_sum[i] / total;
                let pred = self.predicted_sum[i] / total;
                tv += (emp - pred).abs();
            }
            self.empirical_tv_residual = 0.5 * tv;
        }
    }
}

fn stratum_of_4cell(domain: &Native) -> Option<String> {
    if domain.scope.len() != 1 || domain.outcomes.len() != 4 {
        return None;
    }
    let obs = &domain.scope[0];
    let first_award = domain.outcomes.first()?.first()?;
    let Some(MarginalAnchor::OrderPayoff {
        intervention,
        horizon_ns,
        ..
    }) = &first_award.marginal
    else {
        return None;
    };
    let buy = intervention.side == Side::Buy;
    Some(format!(
        "{} {:?} buy={} immediate={} post_only={} horizon_ns={}",
        obs.origin,
        intervention.basis,
        buy,
        intervention.immediate,
        intervention.post_only,
        horizon_ns
    ))
}

#[derive(Default)]
struct EpistemicCollector {
    maha: Vec<f32>,
    spread: Vec<f32>,
    recall: Vec<f32>,
    missing_sources_rows: u64,
    spread_error_pairs: Vec<(f32, f64)>,
}

impl EpistemicCollector {
    fn record(&mut self, ep: Epistemic, brier_error: Option<f64>) {
        if ep.mahalanobis_z.is_finite() {
            self.maha.push(ep.mahalanobis_z);
        }
        if ep.head_tv_spread.is_finite() {
            self.spread.push(ep.head_tv_spread);
            if let Some(err) = brier_error.filter(|e| e.is_finite()) {
                self.spread_error_pairs.push((ep.head_tv_spread, err));
            }
        }
        if ep.recall_max_sim.is_finite() {
            self.recall.push(ep.recall_max_sim);
        }
        if ep.missing_sources > 0 {
            self.missing_sources_rows += 1;
        }
    }

    fn summarize(&mut self) -> serde_json::Value {
        let quantiles = |vals: &mut Vec<f32>| -> serde_json::Value {
            if vals.is_empty() {
                return json!(null);
            }
            vals.sort_by(f32::total_cmp);
            let at = |num: usize, den: usize| -> f32 {
                let last = vals.len() - 1;
                let idx = (last * num) / den;
                vals[idx]
            };
            json!({
                "n": vals.len(),
                "p10": at(1, 10),
                "p50": at(5, 10),
                "p90": at(9, 10),
                "p99": at(99, 100),
                "max": vals[vals.len() - 1],
            })
        };
        // classified(wire_fact): median split requires at least 2 observations
        let error_vs_spread = if self.spread_error_pairs.len() >= 2 {
            self.spread_error_pairs
                .sort_by(|a, b| a.0.total_cmp(&b.0));
            let mid = self.spread_error_pairs.len() / 2;
            let (low, high) = self.spread_error_pairs.split_at(mid);
            let mean = |slice: &[(f32, f64)]| -> f64 {
                if let Ok(len) = u32::try_from(slice.len()) {
                    if len > 0 {
                        return slice.iter().map(|(_, e)| *e).sum::<f64>() / f64::from(len);
                    }
                }
                0.0
            };
            json!({
                "median_spread_split": self.spread_error_pairs[mid].0,
                "low_spread_n": low.len(),
                "low_spread_mean_brier": mean(low),
                "high_spread_n": high.len(),
                "high_spread_mean_brier": mean(high),
            })
        } else {
            json!(null)
        };
        json!({
            "count": self.maha.len(),
            "missing_sources_rows": self.missing_sources_rows,
            "mahalanobis_z": quantiles(&mut self.maha),
            "head_tv_spread": quantiles(&mut self.spread),
            "recall_max_sim": quantiles(&mut self.recall),
            "error_vs_spread": error_vs_spread,
        })
    }
}

pub(super) fn run(options: EvaluateOptions) -> Result<(), String> {
    let started = Instant::now();
    let set = Reader::open(&options.rows)?;
    let dev = device(&options.device)?;
    let (mut trainer, checkpoint_sha256) =
        Trainer::resume(&options.reader, dev, &options.checkpoint)?;
    if options.reader_dtype != FloatDType::F32 {
        trainer.set_reader_dtype(options.reader_dtype)?;
    }
    if let Some(root) = &options.readings {
        trainer.keep_readings(root);
    }
    trainer.fix_reader()?;

    let enforce_causal = !options.diagnostic;
    let mut report = Report {
        rows: Some((set.extent().segments, set.extent().rows)),
        withdrawn_rows: set.withdrawals()?,
        checkpoint_sha256: Some(checkpoint_sha256),
        trained_through: trainer.lineage().through,
        ..Report::default()
    };
    let mut survival = SurvivalEvalReport::default();
    let mut joint_by_stratum: BTreeMap<String, JointStratumScore> = BTreeMap::new();
    let mut epistemic = EpistemicCollector::default();
    let mut refused_causal_rows: u64 = 0;

    // Key for verifying survival horizon monotonicity across multi-horizon fill queries on the
    // same `(cut, listing, side, price_str, qty_str, immediate, post_only)`.
    type MonoKey = (u64, Vec<u8>, Vec<u8>, bool, bool, bool, String, String);

    for segment in 0..set.extent().segments {
        let mut pending: Vec<PendingEval> = Vec::new();
        let mut survival_batch: Vec<(Query, FillObservation)> = Vec::new();
        let mut lessons: Vec<Arc<Lesson>> = Vec::new();
        let mut mono_obs: BTreeMap<MonoKey, Vec<(u64, f64, f64)>> = BTreeMap::new();

        for row in set.segment(segment)? {
            let Example { target, .. } = row.example;
            match target {
                Target::Scalar { query, value, cell } => {
                    if enforce_causal && trainer.validate_observation(&query.observation).is_err() {
                        refused_causal_rows += 1;
                        continue;
                    }
                    if super::score::partial(query.measure) {
                        report.conditional_partial += 1;
                    } else {
                        pending.push(PendingEval {
                            query,
                            outcome: Outcome::Scalar { value, cell },
                            table: row.table,
                        });
                    }
                }
                Target::Fill { query, outcome } => {
                    if enforce_causal && trainer.validate_observation(&query.observation).is_err() {
                        refused_causal_rows += 1;
                        continue;
                    }
                    match outcome {
                        FillObservation::Observed { filled } => {
                            let order =
                                query.action.as_ref().ok_or("a fill without its order")?;
                            let f = Filled::of(&filled, &order.quantity)?;
                            pending.push(PendingEval {
                                query,
                                outcome: Outcome::Fill(f),
                                table: row.table,
                            });
                        }
                        other @ (FillObservation::RightCensoredEmpty { .. }
                        | FillObservation::RightCensoredPartial { .. }
                        | FillObservation::Interval { .. }) => {
                            survival_batch.push((query, other));
                        }
                    }
                }
                Target::Native { domain, compatible } => {
                    if enforce_causal
                        && domain
                            .scope
                            .iter()
                            .any(|o| trainer.validate_observation(o).is_err())
                    {
                        refused_causal_rows += 1;
                        continue;
                    }
                    let first = domain.scope.first().ok_or("empty scope")?;
                    let (forecast, ep) = if options.diagnostic {
                        trainer.distribution_diagnostic(&domain)?
                    } else {
                        trainer.distribution_with_epistemic(&domain)?
                    };
                    report.native.observe(&forecast, &compatible, first.one_in)?;
                    let mut single_brier = None;
                    if let Some(stratum_key) = stratum_of_4cell(&domain) {
                        let marginal_p =
                            trainer.distribution_marginal_ablation(&domain, enforce_causal)?;
                        let table_probs = match row.table {
                            Some(Reference::Joint { probs, .. }) => Some(probs),
                            Some(
                                Reference::Fraction(_)
                                | Reference::Fill { .. }
                                | Reference::Price { .. },
                            )
                            | None => None,
                        };
                        single_brier = joint_by_stratum
                            .entry(stratum_key)
                            .or_default()
                            .observe(&forecast, &marginal_p, &compatible, table_probs, first.one_in)?;
                    }
                    epistemic.record(ep, single_brier);
                    report.predictions += 1;
                    *report.targets.entry("native".to_owned()).or_default() += 1;
                }
                Target::Reading(lesson) => {
                    if enforce_causal {
                        lessons.push(lesson);
                    }
                }
                Target::Decision(_) => {}
            }
        }
        for batch in pending.chunks(options.batch) {
            let queries: Vec<Query> = batch.iter().map(|h| h.query.clone()).collect();
            let estimates = if options.diagnostic {
                trainer.predict_diagnostic(&queries)?
            } else {
                trainer.predict(&queries)?
            };
            for (item, est) in batch.iter().zip(estimates) {
                let mut err = None;
                match (item.outcome, est.fill) {
                    (Outcome::Fill(filled), Some(probs)) => {
                        let y_any = f64::from(!matches!(filled, Filled::Nothing));
                        let p_any = f64::from(probs[1] + probs[2]);
                        err = Some((y_any - p_any).powi(2));
                        if let Some(act) = &item.query.action {
                            let mk: MonoKey = (
                                item.query.observation.cut,
                                item.query.observation.listing.0.clone(),
                                item.query.observation.listing.1.clone(),
                                act.side == Side::Buy,
                                act.immediate,
                                act.post_only,
                                intake::order_wire::format_ratio(&act.price),
                                intake::order_wire::format_ratio(&act.quantity),
                            );
                            mono_obs.entry(mk).or_default().push((
                                item.query.horizon_ns,
                                p_any,
                                f64::from(probs[2]),
                            ));
                        }
                    }
                    (Outcome::Scalar { value, .. }, None) => {
                        if let Some(full) = item.query.bounded() {
                            if full > 0.0 {
                                let y = f64::from(value / full);
                                let p = est.mean / f64::from(full);
                                err = Some((y - p).powi(2));
                            }
                        }
                    }
                    (Outcome::Fill(_), None) | (Outcome::Scalar { .. }, Some(_)) => {}
                }
                epistemic.record(est.epistemic, err);
                report.predictions += 1;
                *report.targets.entry(label(&item.query)).or_default() += 1;
                report.score(&item.query, est, item.outcome, item.table)?;
            }
        }
        for batch in survival_batch.chunks(options.batch) {
            let nlls = trainer.evaluate_survival_nll(batch, enforce_causal)?;
            for ((_, outcome), nll) in batch.iter().zip(nlls) {
                match outcome {
                    FillObservation::RightCensoredEmpty { .. } => {
                        survival.right_censored_empty_n += 1;
                        survival.right_censored_empty_nll += f64::from(nll);
                    }
                    FillObservation::RightCensoredPartial { .. } => {
                        survival.right_censored_partial_n += 1;
                        survival.right_censored_partial_nll += f64::from(nll);
                    }
                    FillObservation::Interval { .. } => {
                        survival.interval_n += 1;
                        survival.interval_nll += f64::from(nll);
                    }
                    FillObservation::Observed { .. } => {}
                }
            }
        }
        for mut points in mono_obs.into_values() {
            // classified(wire_fact): horizon pair comparison requires at least 2 horizons
            if points.len() < 2 {
                continue;
            }
            points.sort_unstable_by_key(|(h, _, _)| *h);
            for pair in points.windows(2) {
                let (h1, any1, whole1) = pair[0];
                let (h2, any2, whole2) = pair[1];
                if h1 < h2 {
                    survival.monotonicity_checked += 1;
                    if any2 + MONO_TOL < any1 || whole2 + MONO_TOL < whole1 {
                        survival.monotonicity_violations += 1;
                    }
                }
            }
        }
        for batch in lessons.chunks(options.batch) {
            if let Ok(scores) = trainer.lesson_scores(batch) {
                report.add_lessons(scores)?;
            }
        }
    }

    for stratum in joint_by_stratum.values_mut() {
        stratum.finalize();
    }

    report.wall_ns = started.elapsed().as_nanos();
    let payload = json!({
        "diagnostic": options.diagnostic,
        "reader_dtype": format!("{:?}", options.reader_dtype),
        "checkpoint_sha256": checkpoint_sha256,
        "trained_tape": trainer.lineage().trained_tape,
        "trained_through": trainer.lineage().through,
        "max_maturity_wall_ns": trainer.lineage().max_maturity_wall_ns,
        "refused_causal_rows": refused_causal_rows,
        "censored_survival_rows": survival.right_censored_empty_n + survival.right_censored_partial_n,
        "interval_fill_rows": survival.interval_n,
        "survival": survival,
        "joint_by_stratum": joint_by_stratum,
        "epistemic": epistemic.summarize(),
        "report": report,
    });
    let file = File::options()
        .write(true)
        .create_new(true)
        .open(&options.report)
        .map_err(|e| format!("{}: {e}", options.report.display()))?;
    serde_json::to_writer_pretty(file, &payload).map_err(|e| e.to_string())?;
    println!("{payload}");
    Ok(())
}
