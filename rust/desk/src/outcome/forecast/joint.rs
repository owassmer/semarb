//! One question at issue, two later witnesses. An execution notice never
//! supplies a payment label, and an absent award never supplies a loss.
use crate::markout::{self as observed, Action, Baseline, Label, Table};
use crate::outcome::{
    forecast::{self, Basis, Digest, Issue, Model, Publication, Subject, CELLS},
    observation::q_f64,
};
use exact::num::{Cmp, Q};
use latent::world::{dataset::Reference, Example, Observation, OrderContext, Target, Trainer};
use serde::Serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};
use view::Key;

/// The nearest binary64 value of a count, retaining all its bits until the final addition.
pub fn count_f64(n: u64) -> f64 {
    let hi = u32::try_from(n >> u32::BITS).expect("upper half of a u64");
    let lo = u32::try_from(n & u64::from(u32::MAX)).expect("lower half of a u64");
    f64::from(hi) * (f64::from(u32::MAX) + 1.) + f64::from(lo)
}

#[derive(Default, Clone, Serialize)]
pub struct Scores {
    pub issued: u64,
    pub censored: u64,
    pub unresolved_awards: u64,
    pub determinations: u64,
    pub corrected: u64,
    pub by_question: BTreeMap<String, Score>,
}

#[derive(Default, Clone, Serialize)]
pub struct Score {
    pub cells: [u64; 4],
    pub weighted_trials: f64,
    pub brier_sum: f64,
    pub finite_log_loss: f64,
    pub zero_likelihood: u64,
    pub paired_trials: f64,
    pub paired_model_brier: f64,
    pub paired_table_brier: f64,
}

struct Point {
    p: [f64; 4],
    baseline: Option<[f64; 4]>,
}

fn group(subject: &Subject) -> String {
    format!(
        "{} {:?} buy={} immediate={} post_only={} horizon_ns={}",
        subject.origin,
        subject.basis,
        subject.buy,
        subject.immediate,
        subject.post_only,
        subject.horizon_ns
    )
}

impl Point {
    fn score(&self, subject: &Subject, outcome: usize, row: &mut Score) {
        row.cells[outcome] += 1;
        let weight = count_f64(subject.one_in);
        let brier = |p: &[f64; 4]| {
            p.iter()
                .enumerate()
                .map(|(i, x)| (x - f64::from(i == outcome)).powi(2))
                .sum::<f64>()
        };
        row.weighted_trials += weight;
        row.brier_sum += weight * brier(&self.p);
        if self.p[outcome] == 0.0 {
            row.zero_likelihood += 1;
        } else {
            row.finite_log_loss -= weight * self.p[outcome].ln();
        }
        if let Some(p) = &self.baseline {
            row.paired_trials += weight;
            row.paired_table_brier += weight * brier(p);
            row.paired_model_brier += weight * brier(&self.p);
        }
    }
}

struct Pending {
    subject: Subject,
    // Only training needs the historical state. Evaluation can retain
    // the issued probabilities with no tensors or reconstructed quotes.
    training: Option<Arc<Observation>>,
    point: Option<Point>,
    /// Whether resolving, censoring, or retracting this leg emits a `Publication` row for
    /// `Ledger` / `Calibration` (true for both single-leg `register` with model AND multi-leg
    /// `enroll_joint_leg` legs).
    emit_publications: bool,
    /// Empirical 4-cell `(whole, paid)` count-table reference snapshotted at issue for paired
    /// graduation evaluation inside Format-6 example sets.
    table_ref: Option<Reference>,
}

struct Filled {
    question: Pending,
    fill: Digest,
    whole: bool,
    usable: u64,
}

struct Applied {
    key: Key,
    rows: Vec<Filled>,
    paid: [Option<bool>; 2],
}

#[derive(Default)]
pub struct Panel {
    open: BTreeMap<(Digest, u64), Pending>,
    held: BTreeMap<Key, Vec<Filled>>,
    applied: BTreeMap<Digest, Applied>,
    // Each score reads its surviving notices in receipt order. A notice
    // may pay several orders. The immutable forecasts live in applied.
    scored: BTreeMap<String, Vec<(Digest, usize, usize)>>,
    pub scores: Scores,
}

pub struct AtIssue<'a> {
    pub action: &'a Action,
    pub observation: &'a Arc<Observation>,
    pub baseline: &'a Baseline,
    pub table: &'a Table,
    pub model: Option<(&'a Trainer, Model)>,
    pub chain: Digest,
    pub training: bool,
    pub context: Option<OrderContext>,
    pub ex_ante_tte_ns: Option<u64>,
}

impl Panel {
    /// Enroll a controlled test point directly without invoking a neural model.
    #[doc(hidden)]
    pub fn enroll_test_point(
        &mut self,
        subject: Subject,
        p: [f64; 4],
        baseline: Option<[f64; 4]>,
    ) -> Result<(), String> {
        let key = (subject.action_id, subject.horizon_ns);
        let q = Pending {
            subject,
            training: None,
            point: Some(Point { p, baseline }),
            emit_publications: true,
            table_ref: None,
        };
        if self.open.insert(key, q).is_some() {
            return Err("repeated test joint intervention".into());
        }
        Ok(())
    }

    /// Enroll one constituent leg of a live single- or multi-leg (`K >= 1`) `Publication::Issue`
    /// so its subsequent fill censoring (`Censored`), settlement (`Outcome`), and settlement
    /// correction (`Retract`) automatically emit matching `Publication` notices into `Ledger` and
    /// `Calibration`.
    pub fn enroll_joint_leg(&mut self, subject: Subject) -> Result<(), String> {
        let key = (subject.action_id, subject.horizon_ns);
        let q = Pending {
            subject,
            training: None,
            point: None,
            emit_publications: true,
            table_ref: None,
        };
        if self.open.insert(key, q).is_some() {
            return Err("repeated joint intervention".into());
        }
        Ok(())
    }

    fn withdraw_scores(&mut self, notice: &Digest, groups: BTreeSet<String>) -> Result<(), String> {
        for name in groups {
            let trials = self
                .scored
                .get_mut(&name)
                .ok_or("missing joint score history")?;
            let before = trials.len();
            trials.retain(|(id, _, _)| id != notice);
            if trials.len() == before {
                return Err("award missing from joint score history".into());
            }
            self.scores.by_question.remove(&name);
            if trials.is_empty() {
                self.scored.remove(&name);
                continue;
            }
            // Subtracting a floating point loss leaves a rounding residue.
            // Reapply only this series, without another model evaluation.
            let mut score = Score::default();
            for &(id, i, hit) in trials.iter() {
                let row = self
                    .applied
                    .get(&id)
                    .and_then(|grade| grade.rows.get(i))
                    .ok_or("scored order has no recorded determination")?;
                row.question
                    .point
                    .as_ref()
                    .ok_or("no issued joint prediction")?
                    .score(&row.question.subject, hit, &mut score);
            }
            self.scores.by_question.insert(name, score);
        }
        Ok(())
    }

    pub fn register(
        &mut self,
        at: AtIssue<'_>,
        publish: impl FnMut(&Publication) -> Result<(), String>,
    ) -> Result<(), String> {
        self.register_matching(at, |_| true, publish)
    }

    /// Register counterfactual or own action horizons, skipping `Issue::predict` on horizons
    /// rejected by `allow_subject` (used in live serving to avoid running Burn inference on
    /// horizons not covered by any authorized `Design`).
    pub fn register_matching(
        &mut self,
        at: AtIssue<'_>,
        mut allow_subject: impl FnMut(&Subject) -> bool,
        mut publish: impl FnMut(&Publication) -> Result<(), String>,
    ) -> Result<(), String> {
        let AtIssue {
            action,
            observation,
            baseline,
            table,
            model,
            chain,
            training,
            context,
            ex_ante_tte_ns,
        } = at;
        // An exchange of assets has no binary claim on an issuer.
        if (observation.payout_limit.is_none() && observation.settlement_scale.is_none())
            || (!training && model.is_none())
        {
            return Ok(());
        }
        if observation.cut != action.cut {
            return Err("order forecast differs from its evidence frontier".into());
        }
        let id = action.id();
        for &h in action.horizons.iter() {
            let subject = Subject::of_with_context(action, h, context)?
                .with_ex_ante_tte(ex_ante_tte_ns);
            if !training && !allow_subject(&subject) {
                continue;
            }
            let reference_probs = table
                .for_action(action, baseline, h)
                .filter(|cell| cell.determinations > 0)
                .map(|cell| {
                    let probs: [f64; 4] = std::array::from_fn(|i| {
                        q_f64(&cell.joint[i]) / count_f64(cell.determinations)
                    });
                    (probs, cell.determinations)
                });
            let table_ref = reference_probs.map(|(probs, determinations)| {
                let mut f32_probs = [0.0f32; 4];
                let mut sum = 0.0f32;
                for (dst, src) in f32_probs.iter_mut().zip(probs) {
                    let v = f64_to_f32_clamped(src);
                    *dst = v;
                    sum += v;
                }
                if sum > 0.0 && sum.is_finite() {
                    for v in &mut f32_probs {
                        *v /= sum;
                    }
                }
                Reference::Joint {
                    probs: f32_probs,
                    determinations,
                }
            });
            let point = if let Some((trainer, lineage)) = &model {
                let issue = Issue::predict(
                    trainer,
                    lineage,
                    chain,
                    std::slice::from_ref(observation),
                    vec![subject.clone()],
                )?;
                let read = issue.read(Q::one())?;
                let p = std::array::from_fn(|i| q_f64(&read.cells[i].1));
                let reference = reference_probs.map(|(probs, _)| probs);
                publish(&Publication::Issue(issue))?;
                self.scores.issued += 1;
                Some(Point {
                    p,
                    baseline: reference,
                })
            } else {
                None
            };
            let emit_publications = point.is_some();
            let question = Pending {
                subject,
                training: training.then(|| observation.clone()),
                point,
                emit_publications,
                table_ref,
            };
            if self.open.insert((id, h), question).is_some() {
                return Err("repeated joint intervention".into());
            }
        }
        Ok(())
    }

    pub fn observe(
        &mut self,
        label: &Label,
        mut publish: impl FnMut(&Publication) -> Result<(), String>,
    ) -> Result<Vec<(Example, Option<Reference>)>, String> {
        let mut examples = Vec::new();
        if label.observed_through > label.usable {
            return Err("future joint observation".into());
        }
        match &label.kind {
            observed::Kind::Fill { .. } if label.change => {}
            observed::Kind::Markout { .. } => {}
            observed::Kind::Fill { filled, basis, .. } => {
                let Some(question) = self.open.remove(&(label.action, label.horizon_ns)) else {
                    // Claims without a settlement coordinate have no payment question.
                    return Ok(examples);
                };
                let source = match basis {
                    observed::Basis::Displayed { .. } => Basis::Displayed,
                    observed::Basis::TradedThrough { .. } => Basis::TradedThrough,
                    observed::Basis::Venue { .. } => Basis::Venue,
                };
                if label.censored {
                    if question.emit_publications {
                        publish(&Publication::Censored {
                            evidence: label.usable,
                            action: label.action,
                            horizon_ns: label.horizon_ns,
                            label: label.id,
                        })?;
                    }
                    self.scores.censored += 1;
                    return Ok(examples);
                }
                let quantity = question.subject.order()?.quantity;
                if question.subject.basis != source
                    || filled.is_negative()
                    || filled.compare(&quantity) == Cmp::Greater
                {
                    return Err("joint fill violates the issued intervention".into());
                }
                self.held
                    .entry(question.subject.listing.clone())
                    .or_default()
                    .push(Filled {
                        question,
                        fill: label.id,
                        usable: label.usable,
                        whole: *filled == quantity,
                    });
            }
            observed::Kind::Settled {
                outcome,
                long,
                short,
                preliminary,
                ..
            } => {
                if *preliminary || label.censored {
                    return Ok(examples);
                }
                let Some(rows) = self.held.remove(outcome) else {
                    return Ok(examples);
                };
                let paid =
                    [long, short].map(|award| award.as_ref().map(|x| x.amount.is_positive()));
                for (place, row) in rows.iter().enumerate() {
                    if row.usable > label.usable {
                        return Err("settlement predates its execution witness".into());
                    }
                    let q = &row.question;
                    let subject = &q.subject;
                    let Some(pays) = paid[usize::from(!subject.buy)] else {
                        self.scores.unresolved_awards += 1;
                        continue;
                    };
                    let mask = CELLS.map(|(whole, paid)| whole == row.whole && paid == pays);
                    let index = mask
                        .iter()
                        .position(|&b| b)
                        .ok_or("joint outcome outside support")?;
                    if let Some(point) = &q.point {
                        let name = group(subject);
                        point.score(
                            subject,
                            index,
                            self.scores.by_question.entry(name.clone()).or_default(),
                        );
                        self.scored
                            .entry(name)
                            .or_default()
                            .push((label.id, place, index));
                    }
                    if q.emit_publications {
                        publish(&Publication::Outcome {
                            evidence: label.usable,
                            action: subject.action_id,
                            horizon_ns: subject.horizon_ns,
                            fill: row.fill,
                            settlement: label.id,
                            whole: row.whole,
                            paid: pays,
                        })?;
                    }
                    if let Some(obs) = &q.training {
                        if obs.cut >= label.usable {
                            return Err("settled order forecast lacks a prospective cut".into());
                        }
                        let mut state = obs.clone();
                        if state.one_in != subject.one_in {
                            Arc::make_mut(&mut state).one_in = subject.one_in;
                        }
                        let domain = forecast::domain(&[state], std::slice::from_ref(subject))?;
                        examples.push((
                            Example {
                                usable: label.usable,
                                target: Target::Native {
                                    domain,
                                    compatible: mask.into(),
                                },
                            },
                            q.table_ref,
                        ));
                    }
                }
                self.scores.determinations += 1;
                let applied = Applied {
                    key: outcome.clone(),
                    rows,
                    paid,
                };
                if self.applied.insert(label.id, applied).is_some() {
                    return Err("repeated settlement label".into());
                }
            }
            observed::Kind::Retracted { label: notice } => {
                let Some(applied) = self.applied.remove(notice) else {
                    return Ok(examples);
                };
                let mut groups = BTreeSet::new();
                let mut published_any = false;
                for row in &applied.rows {
                    let subject = &row.question.subject;
                    if applied.paid[usize::from(!subject.buy)].is_none() {
                        self.scores.unresolved_awards -= 1;
                    } else {
                        if row.question.point.is_some() {
                            groups.insert(group(subject));
                        }
                        if row.question.emit_publications {
                            published_any = true;
                        }
                    }
                }
                if !groups.is_empty() {
                    self.withdraw_scores(notice, groups)?;
                }
                if published_any {
                    publish(&Publication::Retract {
                        evidence: label.usable,
                        settlement: *notice,
                    })?;
                }
                self.scores.corrected += 1;
                self.scores.determinations -= 1;
                self.held
                    .entry(applied.key)
                    .or_default()
                    .extend(applied.rows);
            }
        }
        Ok(examples)
    }
}

/// Exact clamped conversion from `[0.0, 1.0]` `f64` probability to `f32` without `as` casts.
fn f64_to_f32_clamped(x: f64) -> f32 {
    let clamped = if x.is_finite() {
        x.clamp(0.0, 1.0)
    } else {
        0.0
    };
    // classified(wire_fact): 2^24 exact IEEE 754 binary32 significand quantization grid
    const GRID: u32 = 1 << 24;
    // classified(wire_fact): 12-bit split radix 2^12 = 4096 for exact u32 -> f32 conversion
    const HALF_RADIX: f32 = 4096.0;
    // classified(wire_fact): 2^24 as exact f32 denominator
    const GRID_F32: f32 = 16_777_216.0;
    let scaled = clamped * f64::from(GRID);
    let mut lo = 0u32;
    let mut hi = GRID;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if f64::from(mid) < scaled {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    let hi12 = u16::try_from(lo >> 12).expect("13 bits fit u16");
    let lo12 = u16::try_from(lo & 0xfff).expect("12 bits fit u16");
    (f32::from(hi12) * HALF_RADIX + f32::from(lo12)) / GRID_F32
}
