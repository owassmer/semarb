//! Single-process in-memory Z* (`DirectZStar`) bound directly to ONE canonical [`view::Folded`].
//!
//! Replaces the retired `semarb-zstar-follow` daemon, duplicate `View`/`BusTracker`, SHM ring,
//! and length-framed spool polling thread (`reader::Live`). Advances `History`, `Grids`,
//! `markout::Fold`, `Sampler`, `joint::Panel`, `Finals`, and anytime-valid `Calibration` directly
//! in memory on ONE `Folded` at the exact same cut as `DirectSystemOne` and `desk::Engine`, with
//! periodic O(1) `History::evict_ended` bounding live RAM well under `< 100 MB`.

use std::{
    collections::{BTreeMap, BTreeSet},
    path::PathBuf,
    sync::Arc,
};

use exact::name::{Agreement, Scoped};
use intake::FoldOutcome;
use latent::world::{
    device, value, History, Observation, OrderBookSnapshot, OrderContext, Processor,
    SeriesDescriptor, Trainer,
};
use reading::{
    archive::Prior,
    outcome::{Compiler, Law},
};
use serde::Serialize;
use tape::{
    blob::BlobStore,
    record::{Envelope, Record},
};
use view::{scoped_key, Event, Folded, Key, Stamp, Transition};

use crate::markout::{self as observed, Emitted};
use crate::outcome::forecast::{
    calibration::Design,
    grids::Grids,
    joint,
    reader::{Bound, Citation, Ledger, Snapshot},
    sample::{SampleOptions, Sampler},
    Digest, Disputes, Finals, Model, Publication,
};

// classified(estimated_band): 1-second default short-horizon execution clock (ns)
const DEFAULT_HORIZON_1S_NS: u64 = 1_000_000_000;
// classified(estimated_band): 60-second default medium-horizon execution clock (ns)
const DEFAULT_HORIZON_60S_NS: u64 = 60_000_000_000;
// classified(estimated_band): 1-hour default long-horizon execution clock (ns)
const DEFAULT_HORIZON_1H_NS: u64 = 3_600_000_000_000;
// classified(measured_machine): default hourly stratified sampling budget per stratum/horizon
const DEFAULT_SAMPLE_BUDGET: u64 = 2_048;
// classified(measured_machine): default windows per horizon length for stratified clock spacing
const DEFAULT_SAMPLE_WINDOWS: u64 = 8;
// classified(measured_machine): default tick-zero declaration sampling inverse probability
const DEFAULT_DECLARED_ONE_IN: u64 = 64;
// classified(measured_machine): periodic eviction cadence in folded tape steps keeping Z* <100 MB RAM
const DEFAULT_EVICT_EVERY_STEPS: u64 = 4_096;
// classified(measured_machine): retained recent ended Agreement exemplars in recall memory
const DEFAULT_MAX_ENDED_EXEMPLARS: usize = 2_048;

/// Declarative `SeriesDescriptor` table populated directly from `intake::series_meanings()`
/// (`codec::message::SeriesMeaning`), keeping `rust/latent` strictly free of `codec`/`intake` edges.
pub fn series_descriptors() -> Vec<SeriesDescriptor> {
    intake::series_meanings()
        .iter()
        .map(|m| SeriesDescriptor {
            publisher: m.publisher.to_owned(),
            measure: m.measure.to_owned(),
            roles: m
                .role
                .iter()
                .map(|(k, v)| ((*k).to_owned(), (*v).to_owned()))
                .collect(),
            unit: format!("{:?}", m.unit),
            subject_registry: m.subject.map(str::to_owned),
        })
        .collect()
}

/// Configuration for [`DirectZStar::open`].
#[derive(Clone)]
pub struct DirectZStarConfig {
    /// Identity digest of the live or replayed recording tape (`source_epoch`).
    pub tape_id: Digest,
    /// Path to the local GLiNER2.5 FP32 reader checkpoint directory.
    pub reader_dir: PathBuf,
    /// Path to the graduated Format-6 Z* checkpoint (`semarb world 6`).
    pub checkpoint: PathBuf,
    /// Burn execution device (`"flex"` for `<100 ms` FP32 CPU DeBERTa).
    pub device: String,
    /// Optional persistent Format-2 text-reading cache directory.
    pub readings_dir: Option<PathBuf>,
    /// Optional historical archive `(dir, sha256, before_ns)` matching the checkpoint's prior.
    pub prior: Option<(PathBuf, Digest, u64)>,
    /// Execution horizons (ascending, nanoseconds) tracked by the counterfactual order panel.
    pub horizons_ns: Vec<u64>,
    /// Optional hourly stratified sampler throttling live counterfactual issuance.
    /// `None` issues counterfactuals on every book change (suitable for deterministic tests).
    pub sample: Option<SampleOptions>,
    /// Authorized multi-scope transport `Design`s (`[]` = shadow/uncalibrated scoring only).
    pub designs: Vec<Design>,
    /// Run `History::evict_ended` every `N` steps (`0` disables periodic eviction).
    pub evict_every_steps: u64,
    /// Maximum ended `Agreement` recall exemplars retained across evictions.
    pub max_ended_exemplars: usize,
    /// Deterministic seed for stratified sampling.
    pub sampler_seed: Digest,
}

impl DirectZStarConfig {
    /// Production defaults for live single-process ONE-`View` operation (`< 100 MB` RAM).
    pub fn default_live(tape_id: Digest, reader_dir: PathBuf, checkpoint: PathBuf) -> Self {
        Self {
            tape_id,
            reader_dir,
            checkpoint,
            device: "flex".into(),
            readings_dir: None,
            prior: None,
            horizons_ns: vec![
                DEFAULT_HORIZON_1S_NS,
                DEFAULT_HORIZON_60S_NS,
                DEFAULT_HORIZON_1H_NS,
            ],
            sample: Some(SampleOptions {
                budget: DEFAULT_SAMPLE_BUDGET,
                windows: DEFAULT_SAMPLE_WINDOWS,
                declared_one_in: DEFAULT_DECLARED_ONE_IN,
            }),
            designs: Vec::new(),
            evict_every_steps: DEFAULT_EVICT_EVERY_STEPS,
            max_ended_exemplars: DEFAULT_MAX_ENDED_EXEMPLARS,
            sampler_seed: tape_id,
        }
    }
}

/// Telemetry counters reported by [`DirectZStar`].
#[derive(Default, Clone, Serialize)]
pub struct DirectZStarReport {
    pub steps: u64,
    pub first_seq: Option<u64>,
    pub last_seq: Option<u64>,
    pub trained_through: u64,
    pub model_invalidated_at: Option<u64>,
    pub checkpoint_sha256: Digest,
    pub prior_sha256: Option<Digest>,
    pub observations: u64,
    pub incomplete_sources: u64,
    pub predictions: u64,
    pub publications: u64,
    pub evicted_tracks: u64,
    pub joint_orders: joint::Scores,
    pub horizons: Vec<u64>,
    pub support_errors: BTreeMap<String, u64>,
    pub learned_timescales_s: Vec<f32>,
    pub learned_tail_df: Vec<f32>,
}

fn record_prints(history: &mut History, transition: &Transition) -> Result<(), String> {
    for ev in transition.events() {
        if let Event::TradePrint { listing, price, .. } = ev {
            history.record_print_scale(listing, value(price)?);
        }
    }
    Ok(())
}

/// Single-process in-memory Z* engine bound directly to ONE canonical [`view::Folded`].
pub struct DirectZStar {
    tape_id: Digest,
    trainer: Trainer,
    model: Model,
    history: History,
    processor: Processor,
    compiler: Compiler,
    panel: observed::Fold,
    sampler: Option<Sampler>,
    table: observed::Table,
    joint: joint::Panel,
    grids: Grids,
    finals: Finals,
    ledger: Ledger,
    exchanges: BTreeSet<Key>,
    snapshots: BTreeMap<(String, Key, Option<u64>), Arc<Observation>>,
    evict_every_steps: u64,
    max_ended_exemplars: usize,
    report: DirectZStarReport,
}

impl DirectZStar {
    /// Load the graduated Format-6 checkpoint, reader, and authorized transport designs, ready
    /// to observe every record folded into ONE canonical [`view::Folded`].
    pub fn open(cfg: DirectZStarConfig, blobs: BlobStore) -> Result<Self, String> {
        let dev = device(&cfg.device)?;
        let prior = match &cfg.prior {
            Some((dir, sha256, before_ns)) => {
                let opened = Arc::new(Prior::open(dir, *before_ns)?);
                if opened.digest() != *sha256 {
                    return Err("prior archive digest does not match configured sha256".into());
                }
                Some(opened)
            }
            None => None,
        };
        let prior_digest = prior.as_ref().map(|p| p.digest());
        let (mut trainer, checkpoint_sha256) =
            Trainer::resume(&cfg.reader_dir, dev, &cfg.checkpoint)?;
        if let Some(dir) = &cfg.readings_dir {
            trainer.keep_readings(dir);
        }
        let trained_through = trainer
            .lineage()
            .through
            .ok_or("checkpoint without training cut")?;
        if trainer.lineage().prior != prior_digest {
            return Err("checkpoint prior archive differs from configured prior".into());
        }
        let learned = trainer.learned()?;
        let dfs = trainer.tail_df_base()?;
        let processor = Processor::load(&cfg.reader_dir).map_err(|e| e.to_string())?;

        let loader = blobs.clone();
        let mut history = History::with_blobs(
            learned.clone(),
            move |digest| loader.get_verified(digest).map_err(|e| e.to_string()),
            prior.clone(),
        )?;
        history.set_tape(cfg.tape_id);
        history.register_series_descriptors(series_descriptors());

        let bodies = crate::tape_bodies(blobs.clone());
        let mut panel = match cfg.sample {
            Some(_) => {
                observed::Fold::on_request(cfg.horizons_ns.clone(), observed::latency::Routes::default())?
            }
            None => observed::Fold::new(cfg.horizons_ns.clone(), observed::latency::Routes::default())?,
        }
        .fills_alone()
        .with_bodies(Arc::clone(&bodies));
        if let Some(prior) = &prior {
            panel.use_prior(Arc::clone(prior));
        }
        let sampler = match cfg.sample {
            Some(s) => Some(Sampler::new(
                cfg.sampler_seed,
                &cfg.horizons_ns,
                s.budget,
                s.windows,
                s.declared_one_in,
            )?),
            None => None,
        };
        let model = Model {
            tape: match trainer.lineage().trained_tape {
                Some(t) => t,
                None => cfg.tape_id,
            },
            trained_through,
            weights_sha256: checkpoint_sha256,
            prior_sha256: prior_digest,
            max_maturity_wall_ns: trainer.lineage().max_maturity_wall_ns,
        };
        let compiler = match &prior {
            Some(p) => Compiler::historical(Arc::clone(p)),
            None => Compiler::default(),
        }
        .with_bodies(Some(bodies));

        let mut ledger = Ledger::in_memory(cfg.tape_id, blobs.clone());
        if !cfg.designs.is_empty() {
            ledger.authorize_designs(&blobs, cfg.designs)?;
        }

        let report = DirectZStarReport {
            trained_through,
            checkpoint_sha256,
            prior_sha256: prior_digest,
            horizons: cfg.horizons_ns,
            learned_timescales_s: learned.rates.iter().map(|r| 1.0 / *r).collect(),
            learned_tail_df: dfs,
            ..DirectZStarReport::default()
        };

        Ok(Self {
            tape_id: cfg.tape_id,
            trainer,
            model,
            history,
            processor,
            compiler,
            panel,
            sampler,
            table: observed::Table::default(),
            joint: joint::Panel::default(),
            grids: Grids::default(),
            finals: Finals::default(),
            ledger,
            exchanges: BTreeSet::new(),
            snapshots: BTreeMap::new(),
            evict_every_steps: cfg.evict_every_steps,
            max_ended_exemplars: cfg.max_ended_exemplars,
            report,
        })
    }

    fn observe(
        &mut self,
        folded: &Folded,
        stamp: Stamp,
        origin: &str,
        listing: &Agreement,
        book_seq: Option<u64>,
    ) -> Result<Arc<Observation>, String> {
        let key = (origin.to_owned(), scoped_key(listing.id()), book_seq);
        if let Some(existing) = self.snapshots.get(&key) {
            return Ok(Arc::clone(existing));
        }
        let mut obs = self.history.observe(
            folded,
            &self.processor,
            stamp,
            origin,
            listing,
            book_seq,
        )?;
        obs.quotes = self.grids.quotes(folded, origin, listing, book_seq);
        let view = &folded.view;
        if let Some(resolved) = view.listing(listing) {
            match self.compiler.compile(view, &resolved) {
                Ok(settlement) => match settlement.law {
                    Law::Complement { full, .. } => {
                        obs.payout_limit = Some(value(&full)?);
                    }
                    Law::Premium { multiplier, .. } => {
                        obs.settlement_scale = Some(value(&multiplier)?);
                    }
                    Law::Exchange(_) => {
                        self.exchanges.insert(obs.listing.clone());
                    }
                },
                Err(reason) => {
                    *self.report.support_errors.entry(reason).or_default() += 1;
                }
            }
        }
        self.report.observations += 1;
        self.report.incomplete_sources += u64::from(obs.missing_sources > 0);
        let obs = Arc::new(obs);
        self.snapshots.insert(key, Arc::clone(&obs));
        Ok(obs)
    }

    fn absorb_items(
        &mut self,
        folded: &Folded,
        items: Vec<Emitted>,
        t: &Transition,
        chain: Digest,
        serving: bool,
        emitted: &mut Vec<Publication>,
    ) -> Result<(), String> {
        for item in items {
            self.table.observe(&item);
            match item {
                Emitted::Action(action, baseline) => {
                    if !serving || self.exchanges.contains(&action.listing) {
                        continue;
                    }
                    let listing = Agreement::of(Scoped::of(&action.listing.0, &action.listing.1));
                    if folded.view.payout_fix(&listing).is_some() {
                        continue;
                    }
                    let observation =
                        self.observe(folded, t.stamp, &action.origin, &listing, Some(action.book_seq))?;
                    if baseline.bid.as_ref().map(value).transpose()? != observation.bid
                        || baseline.ask.as_ref().map(value).transpose()? != observation.ask
                    {
                        return Err("action baseline changed".into());
                    }
                    let (bids, asks, is_full) = if let Some(b) = folded
                        .market
                        .book(&action.origin, &listing)
                        .filter(|b| b.cut == action.book_seq)
                    {
                        (Some(&b.bids), Some(&b.asks), true)
                    } else if let Some(top) = folded
                        .market
                        .top(&action.origin, &listing)
                        .filter(|top| top.cut == action.book_seq)
                    {
                        (Some(&top.bids), Some(&top.asks), false)
                    } else {
                        (None, None, false)
                    };
                    let order_ctx = OrderContext::from_book(
                        action.side,
                        &action.limit,
                        &action.quantity,
                        &OrderBookSnapshot {
                            bids,
                            asks,
                            is_full,
                            tick_step: self.history.tick_step_f64(&listing),
                            recent_flow_rate: self.history.recent_flow_rate(&listing),
                        },
                    );
                    let ex_ante_tte_ns = self.history.ex_ante_tte_ns(&listing, t.stamp.wall_ns);
                    let report = &mut self.report;
                    self.joint.register(
                        joint::AtIssue {
                            action: &action,
                            observation: &observation,
                            baseline: &baseline,
                            table: &self.table,
                            model: Some((&self.trainer, self.model.clone())),
                            chain,
                            training: false,
                            context: Some(order_ctx),
                            ex_ante_tte_ns,
                        },
                        |row| {
                            report.publications += 1;
                            report.predictions += u64::from(matches!(row, Publication::Issue(_)));
                            emitted.push(row.clone());
                            Ok(())
                        },
                    )?;
                }
                Emitted::Label(label) => {
                    if !label.change {
                        let report = &mut self.report;
                        let examples = self.joint.observe(&label, |row| {
                            report.publications += 1;
                            emitted.push(row.clone());
                            Ok(())
                        })?;
                        if !examples.is_empty() {
                            return Err("training label in a frozen live prediction".into());
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Advance Z* by one folded tape record already applied to ONE canonical [`view::Folded`].
    ///
    /// Returns every `Publication` (`Issue`, `Outcome`, `Censored`, `Retract`, `Invalidate`)
    /// emitted at this step and already absorbed into the in-memory `Calibration` ledger.
    pub fn observe_step(
        &mut self,
        env: &Envelope,
        folded: &Folded,
        step: &FoldOutcome,
        chain: Digest,
        serving: bool,
    ) -> Result<Vec<Publication>, String> {
        let t = &step.transition;
        let cut = t.cut;
        let mut emitted = Vec::new();

        self.report.steps += 1;
        self.report.first_seq.get_or_insert(cut);
        self.report.last_seq = Some(cut);

        if matches!(env.record, Record::Began { .. } | Record::Stopped { .. }) {
            self.history.reset(cut)?;
            let interrupted = self.panel.interrupt(cut);
            if !interrupted.is_empty() {
                self.absorb_items(folded, interrupted, t, chain, false, &mut emitted)?;
            }
            if let Some(sampler) = &mut self.sampler {
                sampler.interrupt(cut);
            }
        }

        self.history.advance(folded, t)?;
        record_prints(&mut self.history, t)?;
        self.grids.note(t);
        self.snapshots.clear();
        for ev in t.events() {
            if let Event::ListingDeclared { listing, .. }
            | Event::AgreementTerms {
                agreement: listing, ..
            } = ev
            {
                self.exchanges.remove(&scoped_key(listing.id()));
            }
        }

        let same_tape = self
            .trainer
            .lineage()
            .trained_tape
            .is_none_or(|trained| trained == self.tape_id);
        for (claim, first) in self.finals.advance(&folded.view, t) {
            if same_tape
                && self.report.model_invalidated_at.is_none()
                && first <= self.model.trained_through
                && self.model.trained_through < cut
            {
                let row = Publication::Invalidate {
                    evidence: cut,
                    model: self.model.clone(),
                    claim,
                    first,
                };
                self.report.publications += 1;
                self.report.model_invalidated_at = Some(cut);
                emitted.push(row);
            }
        }

        let prospective = if same_tape {
            cut > self.report.trained_through
        } else {
            self.model
                .max_maturity_wall_ns
                .is_some_and(|max_wall| t.stamp.wall_ns > max_wall)
        };
        let active_serving = serving && prospective && self.report.model_invalidated_at.is_none();

        self.panel.routes_mut().observe_record(&env.record, step)?;
        let stepped = self.panel.step(folded, t)?;
        self.absorb_items(folded, stepped, t, chain, active_serving, &mut emitted)?;

        if self.sampler.is_some() {
            if !active_serving {
                if let Some(sampler) = &mut self.sampler {
                    sampler.observe_books(t);
                }
            } else {
                let draws = {
                    let sampler = self.sampler.as_mut().ok_or("missing sampler")?;
                    let panel = &mut self.panel;
                    let mut resolver = folded.view.listing_resolver();
                    sampler.step(t, &mut |origin, listing| {
                        panel.labelable_with(folded, &mut resolver, origin, listing)
                    })?
                };
                for draw in draws {
                    let issued = self.panel.request(
                        folded,
                        t,
                        &draw.origin,
                        &draw.listing,
                        &[draw.horizon],
                        draw.one_in,
                    );
                    match issued {
                        Ok(rows) => {
                            self.absorb_items(folded, rows, t, chain, active_serving, &mut emitted)?
                        }
                        Err(reason) => {
                            *self
                                .report
                                .support_errors
                                .entry(format!("{}: {reason}", draw.origin))
                                .or_default() += 1;
                        }
                    }
                }
            }
        }

        if !emitted.is_empty() {
            self.ledger
                .apply_direct(folded.view.cut_u64(), emitted.clone())?;
        }

        if self.evict_every_steps > 0 && self.report.steps.is_multiple_of(self.evict_every_steps) {
            let evicted = self.history.evict_ended(self.max_ended_exemplars)?;
            self.report.evicted_tracks +=
                u64::try_from(evicted).map_err(|_| "evicted track count overflow")?;
        }

        self.report.joint_orders = self.joint.scores.clone();
        Ok(emitted)
    }

    /// Manually trigger ended-track eviction (`History::evict_ended`) to reclaim RAM immediately.
    pub fn evict_ended(&mut self) -> Result<usize, String> {
        let evicted = self.history.evict_ended(self.max_ended_exemplars)?;
        self.report.evicted_tracks +=
            u64::try_from(evicted).map_err(|_| "evicted track count overflow")?;
        Ok(evicted)
    }

    /// Active, calibrated, non-disputed, unfixed, book-cut-matched, time-valid `Z*` bounds
    /// ready to pass straight as `&[Arc<Bound>]` into [`crate::engine::Engine::prepare_cut`].
    pub fn active_bounds(&self, folded: &Folded, now_monotonic_ns: u64) -> Vec<Arc<Bound>> {
        self.ledger
            .active_bounds(folded, folded.view.cut_u64(), now_monotonic_ns, &self.finals.disputes)
    }

    /// Immutable snapshot of all calibrated bounds currently held by the in-memory ledger.
    pub fn snapshot(&self) -> Snapshot {
        self.ledger.snapshot()
    }

    /// Current authenticated history citation (`None` before first publication).
    pub fn citation(&self) -> Option<Citation> {
        self.ledger.citation()
    }

    /// Active settlement disputes tracked on this tape.
    pub fn disputes(&self) -> &Arc<Disputes> {
        &self.finals.disputes
    }

    /// Loaded model lineage metadata.
    pub fn model(&self) -> &Model {
        &self.model
    }

    /// Cumulative telemetry counters.
    pub fn report(&self) -> &DirectZStarReport {
        &self.report
    }

    /// Current `(active_tracks, allocated_track_slots)` in `History` for memory telemetry.
    pub fn history_tracks(&self) -> (usize, usize) {
        (self.history.active_tracks(), self.history.track_slots())
    }
}
