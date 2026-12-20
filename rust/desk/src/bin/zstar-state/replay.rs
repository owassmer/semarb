use super::observed::{latency::Routes, Action, ActionId, Emitted, Fold, Grid, Kind, Table};
use super::score::grades::{Credit, Fix, Grades, Series};
use super::{
    sample::{Draw, Sampler},
    score::{label, Filled, Outcome, Report},
    Options,
};
use super::stream::StepSource;
use intake::bus::Receipt;
use latent::world::{Basis, FloatDType, Intervention};
#[path = "actions.rs"]
mod actions;
#[path = "origin.rs"]
mod origin;
use exact::name::Agreement;
use exact::num::{Sign, Q};
use latent::world::dataset::{self, Reference};
use latent::world::{
    device, lesson_usable, record_seq, value, Award, Cell, Estimate, Example, History, Learned,
    Lesson, Measure, Native, Observation, Processor, Query, Target, Trainer,
};
use reading::semantic::egraph::{Allowed, NormativeOutcome};
use reading::semantic::live::SystemOne;
use reading::{
    archive::Prior,
    outcome::{Compiler, Law},
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{BufWriter, Write},
    sync::{
        mpsc::{self, Receiver, SyncSender},
        Arc,
    },
    thread::{self, JoinHandle},
};
use view::{scoped_key, Event, Key, Transition};

// Label arrival and read origin are distinct. The latter fixes all features,
// weights and baselines, even for a determination received days later.
struct Pending {
    query: Query,
    estimate: Option<Estimate>,
    table: Option<Reference>,
    /// The grid the read's listing is priced on, as of its issue: its label is a cell of it.
    grid: Option<Arc<Grid>>,
}
#[derive(Default)]
struct WorkerTotals {
    backward_passes: u64,
    differentiated: u64,
    distinct_observations_per_batch: u64,
    source_uses: u64,
    source_encodings: u64,
    tokens: u64,
    backward_and_forward_ns: u128,
    parameters: usize,
    steps: u64,
    reader_gradient_batches: u64,
    economic_decisions: u64,
    training_examples: u64,
    training_loss_last: Option<f32>,
    grad_norm_last: Option<f32>,
    grad_norm_max: f32,
}

type WorkerHandle = JoinHandle<Result<Box<Trainer>, String>>;

enum Engine {
    Direct(Box<Trainer>),
    Pipeline {
        tx: Option<SyncSender<(u64, Vec<Example>)>>,
        /// What each step learned and what it cost, as the worker finishes it: the report states
        /// a run's steps and loss while it runs, not only once its worker is joined.
        rx_learned: Receiver<(Learned, WorkerTotals)>,
        in_flight: usize,
        handle: Option<WorkerHandle>,
    },
}

fn run_batch(
    model: &mut Trainer,
    inspect: bool,
    rates: latent::world::Rates,
    through: u64,
    queue: &[Example],
    totals: &mut WorkerTotals,
) -> Result<(), String> {
    let started = std::time::Instant::now();
    let mut observations = BTreeSet::new();
    let mut sources = BTreeSet::new();
    for e in queue {
        let mut count_obs = |o: &Arc<Observation>| {
            observations.insert(Arc::as_ptr(o));
            for t in &o.sources {
                totals.source_uses += 1;
                if sources.insert(t.key) {
                    totals.tokens += u64::try_from(t.tokens.len()).expect("physical tokens");
                }
            }
        };
        match &e.target {
            Target::Scalar { query, .. } | Target::Fill { query, .. } => {
                count_obs(&query.observation)
            }
            Target::Native { domain, .. } => domain.scope.iter().for_each(count_obs),
            Target::Decision(case) => case.domain().scope.iter().for_each(count_obs),
            Target::Reading(lesson) => {
                for text in lesson.bodies.values() {
                    totals.source_uses += 1;
                    totals.tokens += u64::try_from(text.len()).map_err(|_| "text length")?;
                }
            }
        }
    }
    totals.distinct_observations_per_batch +=
        u64::try_from(observations.len()).map_err(|_| "batch size")?;
    totals.source_encodings += u64::try_from(sources.len()).map_err(|_| "source count")?;
    let stats = if inspect {
        let before = model.lineage().clone();
        let stats = model.inspect(through, queue)?;
        if &before != model.lineage() {
            return Err("preflight mutated lineage".into());
        }
        totals.differentiated += u64::try_from(stats.examples).map_err(|_| "batch count")?;
        totals.backward_passes += 1;
        stats
    } else {
        model.fit(through, queue, &rates)?
    };
    totals.backward_and_forward_ns += started.elapsed().as_nanos();
    totals.parameters = stats.parameters;
    totals.steps = stats.steps;
    totals.reader_gradient_batches += u64::from(stats.reader_updated);
    totals.economic_decisions +=
        u64::try_from(stats.decision_count).map_err(|_| "decision count")?;
    if !inspect {
        totals.training_examples += u64::try_from(stats.examples).map_err(|_| "batch count")?;
    }
    totals.training_loss_last = Some(stats.loss);
    totals.grad_norm_last = Some(stats.grad_norm);
    totals.grad_norm_max = totals.grad_norm_max.max(stats.grad_norm);
    Ok(())
}

/// A training pass whose labels were withdrawn before its requested cut
/// must replay the same prefix without those targets. It cannot take a
/// negative step to undo all later optimizer and recurrent state changes.
struct Refit {
    prefix: [u8; 32],
    removed: BTreeMap<Key, (u64, u64)>,
}

impl Refit {
    fn inherited(&self, cut: u64) -> bool {
        self.removed
            .values()
            .any(|&(first, at)| first <= cut && cut < at)
    }
}

impl Run {
    fn revise(&mut self, view: &view::View, t: &Transition) -> Result<(), String> {
        for (claim, first) in self.finals.advance(view, t) {
            self.report.withdrawn_claims += 1;
            if let Some(trained_through) = self.report.trained_through.filter(|&cut| {
                self.report.model_invalidated_at.is_none() && first <= cut && cut < t.cut
            }) {
                let model = desk::outcome::forecast::Model {
                    tape: self.tape,
                    trained_through,
                    weights_sha256: self
                        .report
                        .checkpoint_sha256
                        .ok_or("missing model digest")?,
                    prior_sha256: self.report.prior_sha256,
                    max_maturity_wall_ns: match self.trainer() {
                        Ok(tr) => tr.lineage().max_maturity_wall_ns,
                        Err(_) => None,
                    },
                };
                let invalidation = desk::outcome::forecast::Publication::Invalidate {
                    evidence: t.cut,
                    model,
                    claim: claim.clone(),
                    first,
                };
                actions::publish(&mut self.writer, &mut self.report, &invalidation)?;
                self.report.model_invalidated_at = Some(t.cut);
            }
            self.removed.insert(claim.clone(), (first, t.cut));
            self.grades.withdraw(&mut self.report, &claim)?;
            if let Some(rows) = &mut self.rows {
                self.report.withdrawn_rows += rows.withdraw(&claim, t.cut)?;
            }
            if let Some(factors) = self.native_of.get(&claim) {
                for keys in factors {
                    if let Some(joint) = self.natives.get_mut(keys) {
                        for (key, paid) in keys.iter().zip(&mut joint.paid) {
                            if key == &claim {
                                *paid = None;
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Preserve every observation. Only the dependent target is revisable.
    fn award(
        &mut self,
        claims: &[Key],
        series: Series,
        example: Example,
        table: Option<Reference>,
        estimate: Option<Estimate>,
    ) -> Result<(), String> {
        let usable = example.usable;
        if self.refit.as_ref().is_some_and(|refit| {
            claims.iter().any(|key| {
                refit
                    .removed
                    .get(key)
                    .is_some_and(|&(first, at)| first <= usable && usable < at)
            })
        }) {
            return Ok(());
        }
        let credit = if let Some(rows) = &mut self.rows {
            rows.write_scoped(&example, table, claims)?;
            Credit::Example
        } else if self.options.through.is_some_and(|cut| usable <= cut) {
            self.queue.push(example);
            Credit::Example
        } else {
            match (&example.target, estimate) {
                (Target::Scalar { query, value, .. }, Some(p)) => {
                    Credit::Prediction(Fix::new(query, p, *value)?)
                }
                (Target::Reading(lesson), None) => {
                    let observed = record_seq(&lesson.evidence)?;
                    if self.report.model_invalidated_at.is_none()
                        && self
                            .report
                            .trained_through
                            .is_some_and(|cut| observed > cut)
                    {
                        let mut scores = self
                            .trainer()?
                            .lesson_scores(std::slice::from_ref(lesson))?;
                        let score = scores.remove(&lesson.choice.task);
                        if !scores.is_empty() {
                            return Err("lesson scored on another task".into());
                        }
                        match score {
                            Some(score) => Credit::Reading(score),
                            None => Credit::Example,
                        }
                    } else {
                        Credit::Overlap
                    }
                }
                (Target::Native { .. } | Target::Scalar { .. }, None) => Credit::Overlap,
                (Target::Native { .. } | Target::Reading(_), Some(_))
                | (Target::Fill { .. } | Target::Decision(_), _) => {
                    return Err("non-settlement grade".into())
                }
            }
        };
        self.grades.record(&mut self.report, claims, series, credit)
    }
}

struct Run {
    options: Options,
    engine: Engine,
    processor: Processor,
    compiler: Compiler,
    exchanges: BTreeSet<Key>,
    history: History,
    report: Report,
    queue: Vec<Example>,
    writer: Option<BufWriter<File>>,
    /// The set of examples this run writes every matured label to, in place of training on it
    /// or scoring it (`examples`).
    rows: Option<dataset::Writer>,
    /// Where observations are drawn at each horizon's ticks rather than at every book change.
    sampler: Option<Sampler>,
    /// Next-print reads of drawn observations, by listing: any print of it reveals one.
    next_print_drawn: BTreeMap<(String, Key), Pending>,
    /// Each listing's grid and last print, which a read of a price is stated from.
    grids: super::frame::Grids,
    previous: Option<u64>,
    next_book: BTreeMap<(String, Key, u64), [Pending; 2]>,
    next_print: BTreeMap<(String, Key, u64), Pending>,
    snapshots: BTreeMap<(String, Key, Option<u64>), Arc<Observation>>,
    fixing: BTreeMap<Key, Pending>,
    listing_read: BTreeMap<Key, Pending>,
    finals: desk::outcome::forecast::Finals,
    removed: BTreeMap<Key, (u64, u64)>,
    grades: Grades,
    refit: Option<Refit>,
    tape: [u8; 32],
    chain: [u8; 32],
    joint_orders: super::joint::Panel,
    panel: Fold,
    table: Table,
    benchmarks: super::benchmark::Benchmarks,
    active: BTreeMap<ActionId, actions::Experiment>,
    /// System One, folded on every transition: what it reads of each listing, and the lessons
    /// each settlement teaches its reader.
    /// System One, where the run writes its labels: the joint label of each factor of rows it
    /// states, and the lessons its settlements teach. A run without it labels each claim alone.
    one: Option<SystemOne>,
    /// Lessons waiting for the cut they may train at.
    waiting: Vec<(u64, Key, Arc<Lesson>)>,
    /// The venue each listing was declared by.
    declared_by: BTreeMap<Key, String>,
    /// Factors of rows System One has lowered whose claims have not all settled, by their
    /// claims: every claim observed at the one cut the factor was stated at.
    natives: BTreeMap<Vec<Key>, Joint>,
    /// The factors each claim is in.
    native_of: BTreeMap<Key, BTreeSet<Vec<Key>>>,
}
/// A lowered factor awaiting its claims' settlements: each claim's observation at the cut the
/// factor was stated at, its rows as System One stated them, and what each claim has paid.
struct Joint {
    scope: Vec<Arc<Observation>>,
    rows: Vec<Vec<NormativeOutcome>>,
    paid: Vec<Option<exact::num::Q>>,
}
fn create(path: &std::path::Path) -> Result<File, String> {
    File::options()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))
}
impl Run {
    pub(super) fn trainer(&self) -> Result<&Trainer, String> {
        match &self.engine {
            Engine::Direct(model) => Ok(model),
            Engine::Pipeline { .. } => {
                Err("inference attempted while training worker is active".into())
            }
        }
    }
    fn merge_totals(&mut self, totals: WorkerTotals) {
        self.report.backward_passes += totals.backward_passes;
        self.report.differentiated += totals.differentiated;
        self.report.distinct_observations_per_batch += totals.distinct_observations_per_batch;
        self.report.source_uses += totals.source_uses;
        self.report.source_encodings += totals.source_encodings;
        self.report.tokens += totals.tokens;
        self.report.backward_and_forward_ns += totals.backward_and_forward_ns;
        if totals.parameters > 0 {
            self.report.parameters = totals.parameters;
        }
        if totals.steps > 0 {
            self.report.steps = totals.steps;
        }
        self.report.reader_gradient_batches += totals.reader_gradient_batches;
        self.report.economic_decisions += totals.economic_decisions;
        self.report.training_examples += totals.training_examples;
        if totals.training_loss_last.is_some() {
            self.report.training_loss_last = totals.training_loss_last;
        }
        if totals.grad_norm_last.is_some() {
            self.report.grad_norm_last = totals.grad_norm_last;
        }
        self.report.grad_norm_max = self.report.grad_norm_max.max(totals.grad_norm_max);
    }
    fn record_learned_parameters(&mut self) -> Result<(), String> {
        let (rates, dfs) = {
            let model = self.trainer()?;
            (model.decay_rates()?, model.tail_df_base()?)
        };
        self.report.learned_timescales_s = rates.iter().map(|r| 1.0 / *r).collect();
        self.report.learned_tail_df = dfs;
        Ok(())
    }
    fn trainer_mut(&mut self) -> Result<&mut Trainer, String> {
        match &mut self.engine {
            Engine::Direct(model) => Ok(model),
            Engine::Pipeline { .. } => {
                Err("mutable access attempted while training worker is active".into())
            }
        }
    }
    fn drain_pipeline(&mut self) -> Result<(), String> {
        let (_, rx_dummy) = mpsc::channel();
        let taken = std::mem::replace(
            &mut self.engine,
            Engine::Pipeline {
                tx: None,
                rx_learned: rx_dummy,
                in_flight: 0,
                handle: None,
            },
        );
        match taken {
            Engine::Direct(model) => {
                self.engine = Engine::Direct(model);
            }
            Engine::Pipeline {
                tx,
                rx_learned,
                handle,
                ..
            } => {
                drop(tx);
                let wait_start = std::time::Instant::now();
                let mut latest = None;
                for (learned, totals) in rx_learned {
                    self.merge_totals(totals);
                    latest = Some(learned);
                }
                let joined = handle
                    .ok_or("missing training worker handle")?
                    .join()
                    .map_err(|_| "training worker panicked".to_owned())?;
                self.report.gpu_wait_ns += wait_start.elapsed().as_nanos();
                let model = joined?;
                if let Some(learned) = latest {
                    self.history.set_learned(learned)?;
                }
                self.engine = Engine::Direct(model);
            }
        }
        Ok(())
    }
    /// Train on everything queued, a step per `--batch` examples: one transition can reveal far
    /// more than a batch (a settled-history page teaches a lesson per market).
    fn flush(&mut self, through: u64) -> Result<(), String> {
        while !self.queue.is_empty() {
            let n = self.options.batch.min(self.queue.len());
            let batch: Vec<Example> = self.queue.drain(..n).collect();
            self.flush_batch(through, batch)?;
        }
        Ok(())
    }
    fn flush_batch(&mut self, through: u64, batch: Vec<Example>) -> Result<(), String> {
        let mut updated = None;
        let mut finished = None;
        let mut failed_send = false;
        match &mut self.engine {
            Engine::Pipeline {
                tx,
                rx_learned,
                in_flight,
                ..
            } => {
                let wait_start = std::time::Instant::now();
                if *in_flight > 0 {
                    match rx_learned.recv() {
                        Ok((learned, totals)) => {
                            *in_flight -= 1;
                            updated = Some(learned);
                            finished = Some(totals);
                        }
                        Err(_) => {
                            failed_send = true;
                        }
                    }
                }
                if !failed_send {
                    let sender = tx.as_ref().ok_or("training pipeline closed")?;
                    if sender.send((through, batch)).is_ok() {
                        *in_flight += 1;
                    } else {
                        failed_send = true;
                    }
                }
                self.report.gpu_wait_ns += wait_start.elapsed().as_nanos();
            }
            Engine::Direct(model) => {
                let mut totals = WorkerTotals::default();
                run_batch(
                    model,
                    self.options.inspect,
                    self.options.rates,
                    through,
                    &batch,
                    &mut totals,
                )?;
                let learned = model.learned()?;
                self.merge_totals(totals);
                updated = Some(learned);
            }
        }
        if let Some(totals) = finished {
            self.merge_totals(totals);
        }
        if failed_send {
            self.drain_pipeline()?;
            return Err("training worker exited unexpectedly".into());
        }
        if let Some(learned) = updated {
            self.history.set_learned(learned)?;
        }
        Ok(())
    }
    fn freeze(&mut self, seq: u64, prefix: [u8; 32], wall_ns: u64) -> Result<(), String> {
        self.flush(seq)?;
        self.drain_pipeline()?;
        self.record_learned_parameters()?;
        if self.options.inspect {
            self.report.prefix_sha256 = Some(prefix);
            return Ok(());
        }
        if self.report.training_examples == 0 {
            return Err("no eligible observations by training cut".into());
        }
        let checkpoint_path = self.options.checkpoint.clone();
        let tape = self.tape;
        let trainer = self.trainer_mut()?;
        trainer.set_trained_tape(tape);
        trainer.advance_maturity_wall_ns(wall_ns);
        let digest = trainer.save(&checkpoint_path, seq, prefix)?;
        self.report.checkpoint_sha256 = Some(digest);
        self.report.trained_through = Some(seq);
        self.report.prefix_sha256 = Some(prefix);
        Ok(())
    }
    fn spool(
        &mut self,
        query: &Query,
        p: Estimate,
        table: Option<Reference>,
        id: Option<ActionId>,
    ) -> Result<(), String> {
        self.report.predictions += 1;
        if let Some(w) = &mut self.writer {
            let o = &query.observation;
            let lineage: Vec<_> = o
                .sources
                .iter()
                .map(|s| json!([scoped_key(s.version.source.id()), s.version.digest.bytes()]))
                .collect();
            let order=query.action.as_ref().map(|a|json!({"buy":a.side==exact::schema::Side::Buy,"limit":intake::order_wire::format_ratio(&a.price),"quantity":intake::order_wire::format_ratio(&a.quantity),"arrival_ns":a.arrival_ns,"immediate":a.immediate,"post_only":a.post_only,"basis":format!("{:?}",a.basis)}));
            let conditional = match query.measure {
                Measure::BidGiven { fraction } | Measure::AskGiven { fraction } => Some(fraction),
                Measure::Bid
                | Measure::Ask
                | Measure::Print
                | Measure::Settlement
                | Measure::Fill
                | Measure::Entry
                | Measure::Exit => None,
            };
            let table = table.map(|reference| match reference {
                Reference::Fraction(fraction) => json!({"fraction":fraction}),
                Reference::Fill { fraction, labels, filled, whole } => {
                    json!({"fraction":fraction,"labels":labels,"filled":filled,"whole":whole})
                }
                Reference::Price { steps, labels } => json!({"steps":steps,"labels":labels}),
                Reference::Joint { probs, determinations } => {
                    json!({"joint":probs,"determinations":determinations})
                }
            });
            let body = json!({"mean":p.mean,"deviation":p.deviation,"df":p.df,"fill":p.fill,"market":query.anchors(),"table":table,"horizon_ns":query.horizon_ns,"action":order,"action_id":id,"conditional_fraction":conditional});
            // This is a spool, never a receipt. Only a sequencer acknowledgment
            // can turn it into a prospective live read.
            let row = json!({"scope":[o.listing],"kind":label(query),"evidence":o.cut,"book":o.book_seq,"trained_through":self.report.trained_through,"weights_sha256":self.report.checkpoint_sha256,"lineage":lineage,"missing_sources":o.missing_sources,"body":body});
            let data = serde_json::to_vec(&row).map_err(|e| e.to_string())?;
            let len = u64::try_from(data.len()).map_err(|_| "oversized read")?;
            w.write_all(&len.to_le_bytes())
                .and_then(|_| w.write_all(&data))
                .map_err(|e| e.to_string())?;
            self.report.issued_to_file += 1;
        }
        Ok(())
    }
    fn issue(
        &mut self,
        query: Query,
        table: Option<Reference>,
        grid: Option<Arc<Grid>>,
    ) -> Result<Pending, String> {
        let test = self
            .report
            .trained_through
            .is_some_and(|c| query.observation.cut > c);
        let estimate = if test && self.report.model_invalidated_at.is_none() {
            let p = self.trainer()?.predict(std::slice::from_ref(&query))?[0];
            self.spool(&query, p, table, None)?;
            Some(p)
        } else {
            None
        };
        Ok(Pending {
            query,
            estimate,
            table,
            grid,
        })
    }
    /// The cell of its grid a read's value came to, in steps from the read's quote, exactly.
    fn cell_of(p: &Pending, y: &Q) -> Result<Cell, String> {
        let (quote, _) = p
            .query
            .frame()
            .ok_or("a read of a price with no quote to state it from")?;
        let grid = p.grid.as_ref().ok_or("a read of a price on no grid")?;
        let (lo, hi) = grid.cell(y)?;
        let steps = |at: &Q| value(&at.sub(&quote.price).over(Sign::Pos, &quote.tick));
        Ok(Cell {
            value: steps(y)?,
            lo: lo.as_ref().map(steps).transpose()?,
            hi: hi.as_ref().map(steps).transpose()?,
        })
    }
    fn reveal(&mut self, p: Pending, usable: u64, y: Option<&Q>) -> Result<(), String> {
        self.reveal_mark(p, usable, y, None)
    }
    fn reveal_mark(
        &mut self,
        p: Pending,
        usable: u64,
        y: Option<&Q>,
        history: Option<u64>,
    ) -> Result<(), String> {
        let Some(exact) = y else {
            self.report.censored += 1;
            return Ok(());
        };
        if p.query.observation.cut >= usable {
            return Err("label at or before evidence".into());
        }
        // An inherited prefix warms the same price table on resume.
        let previous = self.previous.is_some_and(|c| usable <= c);
        if previous && history.is_none() {
            return Ok(());
        }
        let cell = if p.query.bounded().is_some() {
            None
        } else {
            match Self::cell_of(&p, exact) {
                Ok(cell) => Some(cell),
                Err(why) => {
                    *self.report.support_errors.entry(why).or_default() += 1;
                    return Ok(());
                }
            }
        };
        if let (Some(first), Some(cell), Some((_, true))) = (history, cell, p.query.frame()) {
            self.benchmarks.observe(first, p.query.measure, cell.value)?;
        }
        if previous {
            return Ok(());
        }
        let y = value(exact)?;
        if p.query.measure == Measure::Settlement {
            let name = label(&p.query);
            let claim = p.query.observation.listing.clone();
            let example = Example {
                usable,
                target: Target::Scalar {
                    query: p.query,
                    value: y,
                    cell,
                },
            };
            return self.award(&[claim], Series::Target(name), example, p.table, p.estimate);
        }
        *self.report.targets.entry(label(&p.query)).or_default() += 1;
        if let Some(rows) = &mut self.rows {
            let example = Example {
                usable,
                target: Target::Scalar {
                    query: p.query,
                    value: y,
                    cell,
                },
            };
            rows.write(&example, p.table)?;
        } else if self.options.through.is_some_and(|c| usable <= c) {
            self.queue.push(Example {
                usable,
                target: Target::Scalar {
                    query: p.query,
                    value: y,
                    cell,
                },
            });
            // Finish the entire transition before closing a minibatch.
        } else if let Some(prediction) = p.estimate {
            self.report.score(&p.query, prediction, Outcome::Scalar { value: y, cell }, p.table)?;
        } else if super::score::partial(p.query.measure)
            && self.report.trained_through.is_some_and(|c| p.query.observation.cut > c)
        {
            self.report.conditional_partial += 1;
        } else {
            self.report.overlap_with_training += 1;
        }
        Ok(())
    }
    /// Fold the transition's events into System One, then every lesson it taught that may train
    /// by this cut: queued while it is inside the training prefix, scored prospectively by the
    /// trained reader after it.
    fn fold_system_one(&mut self, view: &view::View, t: &Transition, emit: bool) -> Result<(), String> {
        let Some(one) = &mut self.one else {
            return Ok(());
        };
        let started = std::time::Instant::now();
        one.apply_transition(view, t.events())?;
        for (claim, lesson) in one.take_scoped_lessons() {
            if emit {
                let usable = lesson_usable(&lesson)?;
                self.waiting.push((usable, claim, Arc::new(lesson)));
            }
        }
        self.report.system_one_ns += started.elapsed().as_nanos();
        if !emit {
            return Ok(());
        }
        let cut = t.cut;
        let mut ready = Vec::new();
        self.waiting.retain(|(usable, claim, lesson)| {
            if view.payout_fixes().get(claim).is_some_and(|fix| fix.disputed) {
                false
            } else if *usable <= cut {
                ready.push((*usable, claim.clone(), Arc::clone(lesson)));
                false
            } else {
                true
            }
        });
        for (usable, claim, lesson) in ready {
            if self.previous.is_none_or(|c| usable > c) {
                let task = lesson.choice.task.clone();
                let example = Example {
                    usable,
                    target: Target::Reading(lesson),
                };
                self.award(&[claim], Series::Lesson(task), example, None, None)?;
            }
        }
        Ok(())
    }
    /// Every factor of rows System One's lowering changed in this transition, taken as one joint
    /// label for its claims: each claim observed now, at one cut, before any of them settles.
    /// It replaces the settlement labels its claims carried alone. A factor one of whose claims
    /// has settled, or was declared by no venue this run saw, or that admits one row only, is
    /// counted and not taken.
    fn joint_rows(&mut self, folded: &view::Folded, t: &Transition) -> Result<(), String> {
        let view = &folded.view;
        let changed = match &mut self.one {
            Some(one) => one.take_changed_before_settlement()?,
            None => return Ok(()),
        };
        let key_of = |c: &reading::semantic::egraph::ClaimKey| -> Key {
            (c.registry.as_bytes().to_vec(), c.code.as_bytes().to_vec())
        };
        // A claim restated while none of a factor's claims has settled leaves that factor: what
        // stands for it now follows. A settlement restates its claim too, and a factor with a
        // settled claim stays as it was stated before the settlement, which is the label.
        let settled = |key: &Key| {
            view.payout_fix(&Agreement::of(exact::name::Scoped::of(&key.0, &key.1))).is_some()
        };
        for claim in &changed.claims {
            let key = key_of(&claim.claim);
            let factors: Vec<Vec<Key>> = self.native_of.get(&key).into_iter().flatten().cloned().collect();
            for factor in factors {
                if factor.iter().any(settled) {
                    continue;
                }
                self.natives.remove(&factor);
                for other in &factor {
                    if let Some(set) = self.native_of.get_mut(other) {
                        set.remove(&factor);
                        if set.is_empty() {
                            self.native_of.remove(other);
                        }
                    }
                }
            }
        }
        let skip = |report: &mut Report, why: &str| {
            *report.support_errors.entry(format!("joint rows: {why}")).or_default() += 1;
        };
        for factor in changed.factors.iter().chain(&changed.credal_factors) {
            let rows = match &factor.allowed {
                Allowed::Rows(rows) => rows,
                Allowed::Function { .. } => {
                    skip(&mut self.report, "a function of its legs, not rows");
                    continue;
                }
            };
            // classified(wire_fact): a choice is between two rows at least
            if rows.len() < 2 {
                skip(&mut self.report, "one row");
                continue;
            }
            let keys: Vec<Key> = factor.claims.iter().map(key_of).collect();
            let agreements: Vec<Agreement> = keys
                .iter()
                .map(|(registry, code)| Agreement::of(exact::name::Scoped::of(registry, code)))
                .collect();
            if agreements.iter().any(|a| view.payout_fix(a).is_some()) {
                skip(&mut self.report, "a claim settled before the factor was stated");
                continue;
            }
            let origins: Option<Vec<String>> =
                keys.iter().map(|k| self.declared_by.get(k).cloned()).collect();
            let Some(origins) = origins else {
                skip(&mut self.report, "a claim no venue declared in this run");
                continue;
            };
            let mut scope = Vec::with_capacity(keys.len());
            for (origin, agreement) in origins.iter().zip(&agreements) {
                scope.push(self.observation(folded, t, origin, agreement, None)?);
            }
            for key in &keys {
                // The claim's own settlement labels give way to the factor's.
                for replaced in [self.listing_read.remove(key), self.fixing.remove(key)]
                    .into_iter()
                    .flatten()
                {
                    drop(replaced);
                    skip(&mut self.report, "a claim's own settlement label replaced");
                }
                self.native_of.entry(key.clone()).or_default().insert(keys.clone());
            }
            self.natives.insert(
                keys.clone(),
                Joint {
                    scope,
                    rows: rows.clone(),
                    paid: vec![None; keys.len()],
                },
            );
        }
        Ok(())
    }
    /// A claim settled on `paid` a contract: every factor it is in learns it, and one whose
    /// claims have all settled is a label, its rows marked by whether they are what was paid.
    fn joint_settled(
        &mut self,
        key: &Key,
        paid: &exact::num::Q,
        usable: u64,
    ) -> Result<(), String> {
        let factors: Vec<Vec<Key>> = self.native_of.get(key).into_iter().flatten().cloned().collect();
        for keys in factors {
            let Some(joint) = self.natives.get_mut(&keys) else {
                continue;
            };
            for (place, claim) in keys.iter().enumerate() {
                if claim == key {
                    joint.paid[place] = Some(paid.clone());
                }
            }
            if joint.paid.iter().any(Option::is_none) {
                continue;
            }
            let Some(joint) = self.natives.remove(&keys) else {
                continue;
            };
            for claim in &keys {
                if let Some(set) = self.native_of.get_mut(claim) {
                    set.remove(&keys);
                    if set.is_empty() {
                        self.native_of.remove(claim);
                    }
                }
            }
            let compatible: Vec<bool> = joint
                .rows
                .iter()
                .map(|row| {
                    row.iter().zip(&joint.paid).all(|(outcome, paid)| match (outcome, paid) {
                        (NormativeOutcome::Cash(q), Some(paid)) => q == paid,
                        (NormativeOutcome::Cash(_), None)
                        | (
                            NormativeOutcome::Void | NormativeOutcome::Review | NormativeOutcome::Undefined,
                            Some(_) | None,
                        ) => false,
                    })
                })
                .collect();
            let why = if !compatible.iter().any(|c| *c) {
                Some("joint rows: no row is what its claims paid")
            } else if compatible.iter().all(|c| *c) {
                Some("joint rows: every row is what its claims paid")
            } else if joint.scope.iter().any(|o| o.cut >= usable) {
                Some("joint rows: settled at the cut it was stated at")
            } else if self.previous.is_some_and(|c| usable <= c) {
                Some("joint rows: before this run's start")
            } else {
                None
            };
            if let Some(why) = why {
                *self.report.support_errors.entry(why.to_owned()).or_default() += 1;
                continue;
            }
            let outcomes: Vec<Vec<Award>> = joint
                .rows
                .iter()
                .map(|row| {
                    row.iter()
                        .zip(&joint.scope)
                        .map(|(outcome, obs)| {
                            let (amount, marginal) = match outcome {
                                NormativeOutcome::Cash(q) => {
                                    let m = obs.payout_limit.map(|_| {
                                        latent::world::MarginalAnchor::Settlement {
                                            paid: q.is_positive(),
                                        }
                                    });
                                    (Some(q.clone()), m)
                                }
                                NormativeOutcome::Void
                                | NormativeOutcome::Review
                                | NormativeOutcome::Undefined => (None, None),
                            };
                            Award {
                                amount,
                                due_after_ns: None,
                                asset_matches_quote: true,
                                terms: Vec::new(),
                                marginal,
                            }
                        })
                        .collect()
                })
                .collect();
            let example = Example {
                usable,
                target: Target::Native {
                    domain: Native {
                        scope: joint.scope,
                        outcomes,
                    },
                    compatible,
                },
            };
            self.award(&keys, Series::Target("joint rows".to_owned()), example, None, None)?;
        }
        Ok(())
    }
    fn interrupt(&mut self, seq: u64) -> Result<(), String> {
        self.report.censored += u64::try_from(2 * self.next_book.len() + self.next_print.len())
            .map_err(|_| "pending count")?;
        self.next_book.clear();
        for item in self.panel.interrupt(seq) {
            self.table.observe(&item);
            self.apply_label(item)?;
        }
        if !self.active.is_empty() {
            return Err("unclosed action paths after gap".into());
        }
        self.next_print.clear();
        self.report.censored +=
            u64::try_from(self.next_print_drawn.len()).map_err(|_| "pending count")?;
        self.next_print_drawn.clear();
        if let Some(sampler) = &mut self.sampler {
            sampler.interrupt(seq);
        }
        self.snapshots.clear();
        self.history.reset(seq)?;
        // The official fixing can still be independently established by a later
        // authoritative publication. Never bridge a path-dependent price or fill.
        Ok(())
    }
    fn retire(&mut self, t: &Transition) -> Result<(), String> {
        use view::Op;
        for op in &t.ops {
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                let n = self.next_print.len();
                self.next_print
                    .retain(|(o, _, s), _| o != origin || s != stream_id);
                self.report.censored +=
                    u64::try_from(n - self.next_print.len()).map_err(|_| "print count")?;
                let before = self.next_book.len();
                self.next_book
                    .retain(|(o, _, s), _| o != origin || s != stream_id);
                self.report.censored += u64::try_from((before - self.next_book.len()) * 2)
                    .map_err(|_| "retirement count")?;
            }
            if let Op::RetireSubscription {
                origin,
                stream_id,
                listing,
                ..
            } = op
            {
                if self
                    .next_book
                    .remove(&(origin.clone(), scoped_key(listing.id()), *stream_id))
                    .is_some()
                {
                    self.report.censored += 2;
                }
            }
        }
        Ok(())
    }
    fn observation(
        &mut self,
        folded: &view::Folded,
        t: &Transition,
        origin: &str,
        a: &Agreement,
        seq: Option<u64>,
    ) -> Result<Arc<Observation>, String> {
        self.observation_with(folded, t, origin, a, seq, 1)
    }
    /// The observation of `a` at this cut, drawn with chance one in `one_in`.
    fn observation_with(
        &mut self,
        folded: &view::Folded,
        t: &Transition,
        origin: &str,
        a: &Agreement,
        seq: Option<u64>,
        one_in: u64,
    ) -> Result<Arc<Observation>, String> {
        let view = &folded.view;
        let key = (origin.to_owned(), scoped_key(a.id()), seq);
        if let Some(o) = self.snapshots.get(&key) {
            if o.cut != t.cut {
                return Err("snapshot crosses observation cut".into());
            }
            return Ok(o.clone());
        }
        let started = std::time::Instant::now();
        let mut o = self
            .history
            .observe(folded, &self.processor, t.stamp, origin, a, seq)?;
        o.one_in = one_in;
        o.quotes = self.grids.quotes(folded, origin, a, seq);
        if let Some(listing) = view.listing(a) {
            match self.compiler.compile(view, &listing) {
                Ok(settlement) => match settlement.law {
                    Law::Complement { full, .. } => {
                        o.payout_limit = Some(value(&full)?);
                    }
                    Law::Premium { multiplier, .. } => {
                        o.settlement_scale = Some(value(&multiplier)?);
                    }
                    Law::Exchange(_) => {
                        self.exchanges.insert(o.listing.clone());
                    }
                },
                Err(reason) => {
                    *self.report.support_errors.entry(reason).or_default() += 1;
                }
            }
        }
        self.report.observation_ns += started.elapsed().as_nanos();
        self.report.observations += 1;
        self.report.incomplete_sources += u64::from(o.missing_sources > 0);
        let o = Arc::new(o);
        self.snapshots.insert(key, o.clone());
        Ok(o)
    }
    /// Draw this transition's observations at each horizon's due tick: each drawn book's
    /// counterfactual orders, issued by the panel at the drawn horizon and chance, and Z*'s own reads
    /// of the drawn observation.
    fn sample(&mut self, folded: &view::Folded, t: &Transition, emit: bool) -> Result<(), String> {
        let started = std::time::Instant::now();
        let Some(sampler) = &mut self.sampler else {
            return Ok(());
        };
        if !emit {
            sampler.observe_books(t);
            self.report.sample_ns += started.elapsed().as_nanos();
            return Ok(());
        }
        let panel = &mut self.panel;
        let mut resolver = folded.view.listing_resolver();
        // A stratum holds the books a request labels, as the panel resolves them now.
        let draws = sampler.step(t, &mut |origin, listing| {
            panel.labelable_with(folded, &mut resolver, origin, listing)
        })?;
        self.report.sample_ns += started.elapsed().as_nanos();
        for draw in draws {
            let started = std::time::Instant::now();
            let issued = self.panel.request(
                folded,
                t,
                &draw.origin,
                &draw.listing,
                &[draw.horizon],
                draw.one_in,
            );
            self.report.panel_ns += started.elapsed().as_nanos();
            let rows = match issued {
                Ok(rows) => rows,
                Err(reason) => {
                    if let Some(sampler) = &mut self.sampler {
                        *sampler
                            .census
                            .refused
                            .entry(format!("{}: {reason}", draw.origin))
                            .or_default() += 1;
                    }
                    continue;
                }
            };
            // The drawn observation first, so the orders read the same one.
            self.read_at(folded, t, &draw)?;
            self.absorb(folded, t, rows)?;
        }
        Ok(())
    }
    /// Z*'s own reads of a drawn book: its next change, its next print, and, the first time a
    /// listing is drawn, its settlement.
    fn read_at(&mut self, folded: &view::Folded, t: &Transition, draw: &Draw) -> Result<(), String> {
        let view = &folded.view;
        let (seq, stream) = match folded.market.book(&draw.origin, &draw.listing) {
            Some(b) => (b.cut, b.stream_id),
            None => match folded.market.top(&draw.origin, &draw.listing) {
                Some(top) => (top.cut, top.stream_id),
                None => return Err("a drawn book that does not stand".into()),
            },
        };
        let o = self.observation_with(
            folded,
            t,
            &draw.origin,
            &draw.listing,
            Some(seq),
            draw.one_in,
        )?;
        let id = scoped_key(draw.listing.id());
        let q = |measure| Query {
            observation: o.clone(),
            measure,
            horizon_ns: 0,
            action: None,
        };
        if !self.fixing.contains_key(&id)
            && !self.native_of.contains_key(&id)
            && view.payout_fix(&draw.listing).is_none()
            && (o.payout_limit.is_some() || o.settlement_scale.is_some())
        {
            let p = self.issue(q(Measure::Settlement), None, None)?;
            self.fixing.insert(id.clone(), p);
        }
        if o.scale().is_none() {
            return Ok(());
        }
        let grid = self.grids.of(view, &draw.origin, &draw.listing);
        let book = (draw.origin.clone(), id.clone(), stream);
        if !self.next_book.contains_key(&book) {
            let pending = [
                self.issue(q(Measure::Bid), None, grid.clone())?,
                self.issue(q(Measure::Ask), None, grid.clone())?,
            ];
            self.next_book.insert(book, pending);
        }
        let listing = (draw.origin.clone(), id);
        if !self.next_print_drawn.contains_key(&listing) && o.last_print.is_some() {
            let p = self.issue(q(Measure::Print), None, grid.clone())?;
            self.next_print_drawn.insert(listing, p);
        }
        Ok(())
    }
    fn transition(
        &mut self,
        folded: &view::Folded,
        t: &Transition,
        origin: Option<&str>,
        stream: Option<u64>,
        emit: bool,
    ) -> Result<(), String> {
        let view = &folded.view;
        let started = std::time::Instant::now();
        self.snapshots.clear();
        self.grids.note(t);
        self.history.advance(folded, t)?;
        self.report.history_ns += started.elapsed().as_nanos();
        self.revise(view, t)?;
        if emit {
            self.actions(folded, t)?;
        }
        let mut books = BTreeMap::new();
        let mut fixes = BTreeMap::new();
        let mut prints = BTreeMap::new();
        self.retire(t)?;
        self.fold_system_one(view, t, emit)?;
        if let Some(origin) = origin {
            for e in t.events() {
                if let Event::ListingDeclared { listing, .. } = e {
                    self.declared_by.insert(scoped_key(listing.id()), origin.to_owned());
                }
            }
        }
        if !emit {
            // Warmup phase before `--from-cut` / `--start-wall-ns`: maintain `View`, `History`,
            // `SystemOne`, `grids`, and `declared_by` without emitting pre-window observations.
            for e in t.events() {
                if let Event::TradePrint { listing, price, .. } = e {
                    let observed = value(price)?;
                    self.history.record_print_scale(listing, observed);
                }
            }
            return Ok(());
        }
        self.joint_rows(folded, t)?;
        for e in t.events() {
            if let Event::ListingDeclared { listing, .. } = e {
                let key = scoped_key(listing.id());
                // A claim in a factor of rows is labelled by the factor's row, not alone.
                // Where observations are drawn, a declaration is read with the stated chance.
                let drawn = match &mut self.sampler {
                    Some(sampler) => sampler.declared(&key),
                    None => Some(1),
                };
                if let Some(one_in) = drawn.filter(|_| {
                    !self.listing_read.contains_key(&key)
                        && !self.native_of.contains_key(&key)
                        && view.payout_fix(listing).is_none()
                }) {
                    let origin = origin.ok_or("declaration without publisher")?;
                    let observation =
                        self.observation_with(folded, t, origin, listing, None, one_in)?;
                    if observation.payout_limit.is_some() || observation.settlement_scale.is_some()
                    {
                        let pending = self.issue(
                            Query {
                                observation,
                                measure: Measure::Settlement,
                                horizon_ns: 0,
                                action: None,
                            },
                            None,
                            None,
                        )?;
                        self.listing_read.insert(key, pending);
                    }
                }
            }
            if let Event::BookSnapshot {
                origin,
                listing,
                stream_id,
                ..
            }
            | Event::BookUpdates {
                origin,
                listing,
                stream_id,
                ..
            } = e
            {
                books.insert(
                    (origin.clone(), scoped_key(listing.id()), *stream_id),
                    listing,
                );
            }
            if let Event::TradePrint {
                origin,
                listing,
                price,
                ..
            } = e
            {
                let key = (
                    origin.clone(),
                    scoped_key(listing.id()),
                    stream.ok_or("missing trade stream")?,
                );
                if let Some(p) = self.next_print.remove(&key) {
                    self.reveal(p, t.cut, Some(price))?;
                }
                if let Some(p) = self
                    .next_print_drawn
                    .remove(&(origin.clone(), scoped_key(listing.id())))
                {
                    self.reveal(p, t.cut, Some(price))?;
                }
                // History and the panel have consumed every trade. Update
                // the reference on every positive print too, even when the
                // last print at this stamp is zero. There is one next-frame
                // question per stream and no time to act inside the stamp.
                let observed = value(price)?;
                self.history.record_print_scale(listing, observed);
                prints.insert(key, (listing, observed));
            }
            if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } = e
            {
                fixes.insert(scoped_key(listing.id()), listing);
            }
        }
        for (key, listing) in fixes {
            if let Some(f) = view.payout_fix(listing) {
                if f.preliminary || f.disputed {
                    continue;
                }
                let paid = f.unit.quantity(&f.value);
                for p in [self.listing_read.remove(&key), self.fixing.remove(&key)]
                    .into_iter()
                    .flatten()
                {
                    self.reveal(p, t.cut, Some(&paid))?;
                }
                self.joint_settled(&key, &paid, t.cut)?;
            }
        }
        for (key, listing) in books {
            let (origin, id, stream) = &key;
            if folded
                .market
                .book(origin, listing)
                .is_none_or(|b| b.cut != t.cut || b.stream_id != *stream)
                && folded
                    .market
                    .top(origin, listing)
                    .is_none_or(|b| b.cut != t.cut || b.stream_id != *stream)
            {
                self.report.stale_book_updates += 1;
                if self.next_book.remove(&key).is_some() {
                    self.report.censored += 2;
                }
                continue;
            }
            if self.sampler.is_some() {
                // Drawn observations' next-change reads take the quote this change left; no
                // observation is made at a change.
                if let Some([bid, ask]) = self.next_book.remove(&key) {
                    let (best_bid, best_ask) = match folded.market.book(origin, listing) {
                        Some(b) => (b.bids.first(), b.asks.first()),
                        None => match folded.market.top(origin, listing) {
                            Some(top) => (top.bids.first(), top.asks.first()),
                            None => (None, None),
                        },
                    };
                    self.reveal(bid, t.cut, best_bid.as_ref().map(|l| &l.price))?;
                    self.reveal(ask, t.cut, best_ask.as_ref().map(|l| &l.price))?;
                }
                continue;
            }
            let o = self.observation(folded, t, origin, listing, Some(t.cut))?;
            if let Some([bid, ask]) = self.next_book.remove(&key) {
                let (best_bid, best_ask) = match folded.market.book(origin, listing) {
                    Some(b) => (b.bids.first(), b.asks.first()),
                    None => match folded.market.top(origin, listing) {
                        Some(top) => (top.bids.first(), top.asks.first()),
                        None => (None, None),
                    },
                };
                self.reveal(bid, t.cut, best_bid.as_ref().map(|l| &l.price))?;
                self.reveal(ask, t.cut, best_ask.as_ref().map(|l| &l.price))?;
            }
            let q = |measure| Query {
                observation: o.clone(),
                measure,
                horizon_ns: 0,
                action: None,
            };
            // First touch, not the last pre-settlement touch chosen in hindsight.
            if !self.fixing.contains_key(id)
                && !self.native_of.contains_key(id)
                && view.payout_fix(listing).is_none()
                && (o.payout_limit.is_some() || o.settlement_scale.is_some())
            {
                let p = self.issue(q(Measure::Settlement), None, None)?;
                self.fixing.insert(id.clone(), p);
            }
            if o.scale().is_some() {
                let grid = self.grids.of(view, origin, listing);
                let pending = [
                    self.issue(q(Measure::Bid), None, grid.clone())?,
                    self.issue(q(Measure::Ask), None, grid.clone())?,
                ];
                self.next_book.insert(key, pending);
            } else if self.exchanges.contains(id) {
                *self
                    .report
                    .support_errors
                    .entry("exchange book empty before first observed quote".into())
                    .or_default() += 1;
            }
        }
        for (key, (listing, price)) in prints {
            if self.sampler.is_some() {
                continue;
            }
            let seq = folded.market.book(&key.0, listing).map(|b| b.cut);
            let mut observation = self.observation(folded, t, &key.0, listing, seq)?;
            // One stamp can carry several trades. Predict the next frame's
            // first from this frame's last, never from another market's quote.
            Arc::make_mut(&mut observation).last_print = Some(price);
            if observation.scale().is_some() {
                let grid = self.grids.of(view, &key.0, listing);
                let p = self.issue(
                    Query {
                        observation,
                        measure: Measure::Print,
                        horizon_ns: 0,
                        action: None,
                    },
                    None,
                    grid,
                )?;
                self.next_print.insert(key, p);
            } else {
                *self
                    .report
                    .support_errors
                    .entry("zero-priced print without compiled or observed scale".into())
                    .or_default() += 1;
            }
        }
        Ok(())
    }
}

pub(super) fn run(options: Options) -> Result<(), String> {
    if let Some((options, refit)) = pass(options, None)? {
        if pass(options, Some(refit))?.is_some() {
            return Err("the corrected prefix changed during training".into());
        }
    }
    Ok(())
}

fn pass(mut options: Options, refit: Option<Refit>) -> Result<Option<(Options, Refit)>, String> {
    let device = device(&options.device)?;
    let prior = match &options.prior {
        Some(cfg) => {
            let opened = Arc::new(Prior::open(&cfg.dir, cfg.before_ns)?);
            if opened.digest() != cfg.sha256 {
                return Err("prior archive digest does not match --prior-sha256".into());
            }
            Some(opened)
        }
        None => None,
    };
    let prior_digest = prior.as_ref().map(|p| p.digest());
    let mut report = Report {
        inspect_only: options.inspect,
        refit_after_withdrawal: refit.is_some(),
        prior_sha256: prior_digest,
        ..Report::default()
    };
    // Open the tape either from an existing compatible ops store (using `ops::resume_at` when
    // `--from-cut` matches a store checkpoint) OR directly via predecoded `TapeReader` streaming
    // (zero 500 GB duplicate ops copy on disk, bit-identical publisher chain).
    let mut opened = StepSource::open(
        &options.tape,
        options.blobs.as_deref(),
        options.source,
        options.from_cut,
    )?;
    eprintln!(
        "zstar-state: stream mode={} start_cut={}",
        opened.mode_label, opened.start_cut
    );
    let mut support = None;
    let resume = if options.through.is_some() || options.rows.is_some() {
        options.resume.as_ref()
    } else {
        Some(&options.checkpoint)
    };
    let mut resumed = None;
    let mut model = if let Some(checkpoint) = resume {
        let (trainer, digest) = Trainer::resume(&options.reader, device.clone(), checkpoint)?;
        if let Some(c) = trainer.lineage().through {
            if options.end.is_some_and(|end| c >= end)
                || options.through.is_some_and(|t| t <= c)
            {
                return Err("checkpoint is not before requested cut".into());
            }
            if trainer.lineage().prior != prior_digest {
                return Err("checkpoint prior archive differs from requested --prior".into());
            }
            resumed = Some(digest);
            if options.through.is_none() && options.rows.is_none() {
                report.checkpoint_sha256 = Some(digest);
                report.trained_through = Some(c);
                report.prefix_sha256 = Some(trainer.lineage().prefix);
                report.steps = trainer.lineage().steps;
            }
            if options.rows.is_some() {
                if let Some(ops_dir) = &opened.ops_dir {
                    let checked = origin::Support::read(ops_dir, trainer.lineage(), options.end)?;
                    options.end = Some(checked.through);
                    report.recoded_after_withdrawal_at = checked.revised_at;
                    support = Some(checked);
                }
            }
            if report.recoded_after_withdrawal_at.is_some()
                || refit.as_ref().is_some_and(|changes| changes.inherited(c))
            {
                resumed = None;
                let mut fresh =
                    Trainer::new(&options.reader, device, trainer.lineage().architecture)?;
                fresh.set_prior(prior_digest);
                fresh
            } else {
                trainer
            }
        } else {
            // Step-0 untrained whitened checkpoint (`steps == 0, through == None`): 100% causal
            // on every tape with zero prior label dependency.
            if trainer.lineage().prior != prior_digest {
                return Err("checkpoint prior archive differs from requested --prior".into());
            }
            resumed = Some(digest);
            trainer
        }
    } else {
        let mut trainer = Trainer::new(&options.reader, device, options.architecture)?;
        trainer.set_prior(prior_digest);
        trainer
    };
    if options.reader_dtype != FloatDType::F32 {
        model.set_reader_dtype(options.reader_dtype)?;
    }
    if let Some(root) = &options.readings {
        model.keep_readings(root);
    }
    let previous = model.lineage().through;
    let previous_prefix = model.lineage().prefix;
    let initial = model.learned()?;
    report.readings = initial.coder.kept_under();
    let rows = match &options.rows {
        Some((dir, per_segment)) => Some(dataset::Writer::create(
            dir,
            model.origin(resumed),
            *per_segment,
        )?),
        None => None,
    };
    report.learned_timescales_s = initial.rates.iter().map(|r| 1.0 / *r).collect();
    report.learned_tail_df = model.tail_df_base()?;
    let processor = Processor::load(&options.reader).map_err(|e| e.to_string())?;
    let engine = if options.through.is_some() {
        let inspect = options.inspect;
        let rates = options.rates;
        let (tx, rx) = mpsc::sync_channel::<(u64, Vec<Example>)>(1);
        let (tx_learned, rx_learned) = mpsc::channel::<(Learned, WorkerTotals)>();
        let mut worker_model = Box::new(model);
        let handle = thread::spawn(move || -> Result<Box<Trainer>, String> {
            for (through, batch) in rx {
                let mut totals = WorkerTotals::default();
                run_batch(
                    &mut worker_model,
                    inspect,
                    rates,
                    through,
                    &batch,
                    &mut totals,
                )?;
                let learned = worker_model.learned()?;
                if tx_learned.send((learned, totals)).is_err() {
                    break;
                }
            }
            Ok(worker_model)
        });
        Engine::Pipeline {
            tx: Some(tx),
            rx_learned,
            in_flight: 0,
            handle: Some(handle),
        }
    } else {
        Engine::Direct(Box::new(model))
    };
    let blobs = opened.blobs;
    // The governing bodies the view retains by digest are read from this tape's blob store.
    let bodies = desk::tape_bodies(blobs.clone());
    // Venue terms are themselves recorded publications. Never inject the
    // checkout's current source bundle into the past (it also advances cut 0).
    let writer = if options.through.is_some() {
        None
    } else {
        options
            .reads
            .as_deref()
            .map(create)
            .transpose()?
            .map(BufWriter::new)
    };
    let mut panel = if options.sample.is_some() {
        Fold::on_request(options.horizons.clone(), Routes::default())?
    } else {
        Fold::new(options.horizons.clone(), Routes::default())?
    }
    .with_bodies(Arc::clone(&bodies));
    // The tape's name seeds every draw, so a run draws again what it drew.
    let sampler = match options.sample {
        Some(sample) => {
            let name = options
                .tape
                .file_name()
                .ok_or("a tape path with no name")?
                .as_encoded_bytes();
            Some(Sampler::new(
                Sha256::digest(name).into(),
                &options.horizons,
                sample.budget,
                sample.windows,
                sample.declared_one_in,
            )?)
        }
        None => None,
    };
    if let Some(p) = &prior {
        panel.use_prior(Arc::clone(p));
    }
    report.horizons = options.horizons.clone();
    let compiler = match &prior {
        Some(p) => Compiler::historical(Arc::clone(p)),
        None => Compiler::default(),
    }
    .with_bodies(Some(Arc::clone(&bodies)));
    // System One compiles each listing's terms with the same pinned archive: a recording that
    // kept no copy of the documents they cite otherwise states no certified factor.
    let one_prior = prior.clone();
    let tape_digest = desk::source_epoch(&options.tape)?;
    let mut history = History::with_blobs(
        initial,
        move |digest| blobs.get_verified(digest).map_err(|e| e.to_string()),
        prior,
    )?;
    history.set_tape(tape_digest);
    history.register_series_descriptors(super::series_descriptors());
    if options.audit_recall {
        history.audit_recall();
    }
    let one = if options.system_one {
        // Its factors become joint labels as they change, and its lessons rows, from the first
        // transition on. Enable ended-contract eviction so 32-hour tapes stay O(|live|) in RAM.
        let mut one = SystemOne::new("system one fold")?.with_bodies(Arc::clone(&bodies));
        one.set_evict_ended(true)?;
        if let Some(p) = &one_prior {
            one = one.with_prior(Arc::clone(p));
        }
        one.track_changes();
        one.keep_lessons();
        Some(one)
    } else {
        None
    };
    let mut run = Run {
        tape: desk::source_epoch(&options.tape)?,
        chain: [0; 32],
        joint_orders: super::joint::Panel::default(),
        panel,
        table: Table::default(),
        benchmarks: super::benchmark::Benchmarks::default(),
        active: BTreeMap::new(),
        options,
        engine,
        processor,
        compiler,
        exchanges: BTreeSet::new(),
        history,
        report,
        queue: Vec::new(),
        writer,
        // A set holds every label of its recording, those its weights have trained on included.
        previous: if rows.is_some() { None } else { previous },
        rows,
        sampler,
        next_print_drawn: BTreeMap::new(),
        grids: super::frame::Grids::default(),
        next_book: BTreeMap::new(),
        next_print: BTreeMap::new(),
        snapshots: BTreeMap::new(),
        fixing: BTreeMap::new(),
        listing_read: BTreeMap::new(),
        finals: desk::outcome::forecast::Finals::default(),
        removed: BTreeMap::new(),
        grades: Grades::default(),
        refit,
        one,
        waiting: Vec::new(),
        declared_by: BTreeMap::new(),
        natives: BTreeMap::new(),
        native_of: BTreeMap::new(),
    };
    // The evidence a training prefix rests on, named by the publisher's chain through the last
    // step of it: the input every step stands for, as the one process that read it named it.
    let mut frozen_prefix: Option<[u8; 32]> = run
        .report
        .trained_through
        .is_some_and(|c| opened.start_cut > c)
        .then_some(opened.initial_chain);
    let mut next = opened.start_cut;
    if opened.start_cut > 0 {
        run.history.reset(opened.start_cut)?;
    }
    let start = std::time::Instant::now();
    let mut first = None;
    let mut prev_seq: Option<u64> = None;
    loop {
        let read = std::time::Instant::now();
        // Capture the chain through `prev_seq` before folding the next step if the open segment
        // will seal once a strictly later cut arrives.
        let pending_seal_prefix = if let (Some(rows), Some(_)) = (&run.rows, prev_seq) {
            if rows.will_seal() {
                Some(match frozen_prefix {
                    Some(p) => p,
                    None => opened.source.chain()?,
                })
            } else {
                None
            }
        } else {
            None
        };
        let Some(mut stepped) = opened.source.next_step()? else {
            if let Some(why) = opened.source.ended_reason() {
                return Err(format!("the tape's store stops before its end: {why}"));
            }
            match run.options.end {
                Some(_) => return Err("end of recording before requested cut".into()),
                None => break,
            }
        };
        let seq = stepped.outcome.transition.cut;
        run.report.first_seq.get_or_insert(seq);
        run.report.last_seq = Some(seq);
        let need_chain_now = previous == Some(seq)
            || run.report.trained_through == Some(seq)
            || (run.rows.is_none()
                && run.report.model_invalidated_at.is_none()
                && run.report.trained_through.is_some_and(|c| seq > c));
        if need_chain_now {
            let chain_now = opened.source.ensure_chain(&mut stepped)?;
            if run.report.trained_through == Some(seq) {
                frozen_prefix = Some(chain_now);
            }
            if previous == Some(seq) && chain_now != previous_prefix {
                return Err("checkpoint belongs to another evidence prefix".into());
            }
            run.chain = chain_now;
        }
        if seq < next {
            return Err("noncontiguous training prefix".into());
        }
        next = seq + 1;
        // Seal any ready segment from the previous cut only once a strictly later cut arrives,
        // so end-of-tape censoring at `end` lands inside the final segment sealed by `finish`.
        if let (Some(rows), Some(prev), Some(prev_prefix)) =
            (&mut run.rows, prev_seq, pending_seal_prefix)
        {
            rows.cut(prev, || prev_prefix)?;
        }
        run.report.fold_ns += read.elapsed().as_nanos();
        let out = &stepped.outcome;
        let begin = *first.get_or_insert(out.stamp.wall_ns);
        if out.stamp.wall_ns >= begin {
            run.report.evidence_ns = run.report.evidence_ns.max(out.stamp.wall_ns - begin);
        }
        if matches!(stepped.receipt, Receipt::Began { .. } | Receipt::Stopped { .. }) {
            if seq > 0 {
                run.report.gaps += 1;
            }
            run.interrupt(seq)?;
        }
        // The decoder retires the affected stream in the transition. Never
        // interrupt another origin's pending labels or clear public history
        // because e.g. a private response was malformed.
        if let Some(error) = &out.decode_error {
            run.report.decode_errors += 1;
            *run.report
                .errors_by_channel
                .entry(format!("{}:{}", error.origin, error.channel))
                .or_default() += 1;
            unreadable_declaration(seq, &error.channel, error)?;
        }
        let (origin, stream) = if let Receipt::Frame {
            origin, stream_id, ..
        } = &stepped.receipt
        {
            (Some(origin.as_str()), Some(*stream_id))
        } else {
            (None, None)
        };
        run.panel.routes_mut().observe(&stepped.receipt, out)?;
        let emit = run.options.from_cut.is_none_or(|from| seq >= from)
            && run
                .options
                .start_wall_ns
                .is_none_or(|start_ns| out.stamp.wall_ns >= start_ns);
        let folded = opened.source.folded();
        run.transition(folded, &out.transition, origin, stream, emit)?;
        run.sample(folded, &out.transition, emit)?;
        let step_wall_ns = out.transition.stamp.wall_ns;
        opened.source.commit(stepped)?;
        prev_seq = Some(seq);
        if run.queue.len() >= run.options.batch {
            run.flush(seq)?;
        }
        if run.options.through == Some(seq) {
            let prefix = match frozen_prefix {
                Some(p) => p,
                None => opened.source.chain()?,
            };
            if let Some(refit) = run.refit.take() {
                if refit.prefix != prefix || refit.removed != run.removed {
                    return Err("the corrected training prefix changed".into());
                }
            } else if run.report.withdrawn_targets > 0 || previous.is_some_and(|c| {
                run.removed.values().any(|&(first, at)| first <= c && c < at)
            }) {
                // Nothing has been issued or checkpointed. Drop this pass
                // and all its learned state before replaying the same prefix.
                run.drain_pipeline()?;
                return Ok(Some((run.options, Refit { prefix, removed: run.removed })));
            }
            run.writer = run.options.reads.as_deref().map(create).transpose()?.map(BufWriter::new);
            run.freeze(seq, prefix, step_wall_ns)?;
            frozen_prefix = Some(prefix);
        }
        run.report.wall_ns = start.elapsed().as_nanos();
        // Every run states its progress at each power-of-two cut: a long training run that dies
        // has said what it had learned and what it had cost up to then.
        if next.is_power_of_two() {
            if let Some(rows) = &run.rows {
                run.report.rows = Some((rows.segments()?, rows.rows()));
                run.report.rows_ns = rows.spent_ns();
            }
            if let Some(sampler) = &run.sampler {
                run.report.sample =
                    serde_json::to_value(&sampler.census).map_err(|e| e.to_string())?;
            }
            run.report.recall = recall_census(&run.history)?;
            eprintln!(
                "{}",
                serde_json::to_string(&run.report).map_err(|e| e.to_string())?
            );
        }
        if run.options.end == Some(seq) {
            break;
        }
    }
    let end = run.report.last_seq.ok_or("a recording of no records")?;
    let prefix = match frozen_prefix {
        Some(p) => p,
        None => opened.source.chain()?,
    };
    if previous.is_some_and(|trained| trained >= end) {
        return Err("checkpoint is not before the tape's end".into());
    }
    if let Some(support) = support {
        let revised_at = run
            .removed
            .values()
            .filter_map(|&(first, at)| (first <= support.trained && support.trained < at).then_some(at))
            .min();
        if (end, prefix, revised_at) != (support.through, support.prefix, support.revised_at) {
            return Err("checkpoint evidence changed while coding examples".into());
        }
    }
    run.interrupt(end)?;
    if let Some(sampler) = &run.sampler {
        run.report.sample = serde_json::to_value(&sampler.census).map_err(|e| e.to_string())?;
    }
    run.report.joint_orders = std::mem::take(&mut run.joint_orders.scores);
    run.report.timing = run.panel.routes_mut().report();
    run.report.recall = recall_census(&run.history)?;
    run.report.unpriced = run.panel.unpriced;
    run.report.action_refusals = run.panel.refusals;
    run.report.censored +=
        u64::try_from(run.fixing.len() + run.listing_read.len()).map_err(|_| "unresolved count")?;
    let count = |n: usize| u64::try_from(n).map_err(|_| "a census count");
    if let Some(census) = run.one.as_ref().map(SystemOne::census) {
        for (name, n) in [
            ("listings", census.listings),
            ("determinations", census.determinations),
            ("trials", census.trials),
            ("constructions", census.constructions),
            ("explained_constructions", census.explained_constructions),
            ("readings", census.readings),
            ("declared_readings", census.declared_readings),
            ("tick_zero_readings", census.tick_zero_readings),
            ("weighed_readings", census.weighed_readings),
            ("unweighed_readings", census.unweighed_readings),
            ("without_candidates", census.without_candidates),
            ("without_program", census.without_program),
            ("unexplained", census.unexplained),
            ("contradicted", census.contradicted),
            ("governing_pages", census.governing_pages),
            ("waiting_lessons", run.waiting.len()),
        ] {
            run.report.system_one.insert(name.into(), count(n)?);
        }
        for (task, n) in census.lessons {
            run.report.system_one.insert(format!("lessons {task}"), count(n)?);
        }
    }
    if let Some(mut writer) = run.writer {
        writer.flush().map_err(|e| e.to_string())?;
    }
    if let Some(rows) = run.rows {
        let started = std::time::Instant::now();
        let spent = rows.spent_ns();
        let extent = rows.finish(end, prefix)?;
        run.report.rows = Some((extent.segments, extent.rows));
        run.report.rows_ns = spent + started.elapsed().as_nanos();
    }
    let file = create(&run.options.report)?;
    serde_json::to_writer_pretty(file, &run.report).map_err(|e| e.to_string())?;
    println!(
        "{}",
        serde_json::to_string(&run.report).map_err(|e| e.to_string())?
    );
    Ok(None)
}

/// The history's recall census as the report states it (`latent/NEIGHBORHOOD.md`, "Recall at the
/// universe's scale").
fn recall_census(history: &History) -> Result<serde_json::Value, String> {
    let c = history.recall_census();
    let ns = |n: u128| u64::try_from(n).map_err(|_| "recall time past u64 nanoseconds".to_owned());
    Ok(json!({
        "placed_by_text": c.placed_by_text,
        "placed_by_state": c.placed_by_state,
        "text_lists": c.text_lists,
        "state_lists": c.state_lists,
        "builds": c.builds,
        "built": c.built,
        "build_ns": ns(c.build_ns)?,
        "slowest_build_ns": ns(c.slowest_build_ns)?,
        "largest_build": c.largest_build,
        "recalls": c.recalls,
        "scored": c.scored,
        "most_scored": c.most_scored,
        "recall_ns": ns(c.recall_ns)?,
        "audits": c.audits,
        "audited": c.audited,
        "found": c.found,
        "unlocated_citations": c.unlocated_citations,
        "unstated_legs": c.unstated_legs,
        "coded": c.coded,
        "coding_ns": ns(c.coding_ns)?,
        "readings_read": c.readings_read,
        "readings_found": c.readings_found,
    }))
}
/// A declaration this build cannot read stops the run, with its reason. Every label of its origin
/// is priced on the venue's terms the declaration states, so a run past it would write nothing
/// for that origin while appearing to run (`codec::superseded`: a recorded declaration reads
/// from the grammar it states, or is refused here, by name).
pub(super) fn unreadable_declaration(
    cut: u64,
    channel: &str,
    error: &dyn std::fmt::Display,
) -> Result<(), String> {
    if channel == intake::DECLARATIONS {
        return Err(format!("cut {cut}: a declaration this build cannot read: {error}"));
    }
    Ok(())
}
