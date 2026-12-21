//! Single-process in-memory Z* (`DirectZStar` and non-blocking `AsyncDirectZStar`) bound directly
//! to ONE canonical [`view::Folded`].
//!
//! Replaces the retired `semarb-zstar-follow` daemon, duplicate `View`/`BusTracker`, SHM ring,
//! and length-framed spool polling thread (`reader::Live`).
//!
//! - [`AsyncDirectZStar`] splits fast state tracking on `"one-view"` (microseconds, zero DeBERTa,
//!   zero Burn forward, zero disk fsync) from a dedicated `"one-view-zstar"` background worker
//!   thread running FP32 `<100 ms` CPU DeBERTa coding, Burn `Issue::predict`, anytime-valid
//!   `Calibration` (`Ledger`), and crash-safe durable persistence (`zstar_publications.bin`),
//!   publishing immutable `Arc<Snapshot>`s back for nanosecond `active_bounds` filtering
//!   (`ACCEPTANCE.md` B3/E3).
//! - [`DirectZStar`] executes the exact same frontend + worker state machine synchronously for
//!   deterministic `semarb replay` and unit/integration controls (`ACCEPTANCE.md` Meta-Law #4).

use std::{
    collections::{BTreeMap, BTreeSet},
    fs::{File, OpenOptions},
    io::{BufReader, BufWriter, Read, Write},
    path::{Path, PathBuf},
    sync::{
        atomic::{AtomicBool, AtomicUsize, Ordering},
        mpsc, Arc, Mutex,
    },
    thread::{self, JoinHandle},
    time::Instant,
};

use exact::{
    name::{Agreement, Scoped},
    schema::Side,
};
use intake::FoldOutcome;
use latent::world::{
    device, value, Code, Coder, History, Observation, OrderBookSnapshot, OrderContext, Processor,
    SeriesDescriptor, Text, Trainer,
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

use crate::markout::{self as observed, Action, Baseline, Emitted, Label};
use crate::outcome::forecast::{
    self,
    calibration::Design,
    grids::Grids,
    joint,
    reader::{Bound, Citation, Ledger, Snapshot},
    sample::{SampleOptions, Sampler},
    Digest, Disputes, Finals, Issue, Model, Publication, Subject,
};

/// Default append-only durable Z* publication journal filename inside `<tape_dir>`.
pub const PUBLICATIONS_FILE: &str = "zstar_publications.bin";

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
// classified(measured_machine): maximum uncoded subjects extracted per background slice so each CPU DeBERTa turn stays <250 ms and never starves live Issue::predict
const MAX_UNCODED_PER_STEP: usize = 4;
// classified(measured_machine): maximum DeBERTa coding batch per worker slice so live Issue::predict stays responsive
const WORKER_CODING_BATCH: usize = 32;
// classified(measured_machine): maximum in-flight neural probe batches queued before shedding excess live probes (never dropping control events)
const MAX_INFLIGHT_PROBES: usize = 8;
// classified(measured_machine): single-leg probe shedding threshold reserving priority slots below MAX_INFLIGHT_PROBES for coupled multi-leg candidates
const MAX_INFLIGHT_SINGLE_PROBES: usize = 6;
// classified(measured_machine): maximum concurrent background DeBERTa coding slices so bulk genesis coding never piles up in the worker FIFO ahead of live Issue::predict
const MAX_INFLIGHT_CODING: usize = 1;
// classified(measured_machine): cap live-tick book requests per folded transition so snapshot bursts never flood a single step
const MAX_LIVE_BOOK_REQUESTS_PER_STEP: usize = 4;
// classified(measured_machine): cap on-demand coupled candidate requests per folded transition
const MAX_CANDIDATE_REQUESTS_PER_STEP: usize = 4;
// classified(measured_machine): minimum per-market live-book re-request interval (100 ms) bounding open short-horizon trials
const LIVE_BOOK_MIN_INTERVAL_NS: u64 = 100_000_000;
// classified(measured_machine): default unchanged-book candidate refresh interval (5 s) when no design max_age_ns is configured
const DEFAULT_CANDIDATE_REFRESH_NS: u64 = 5_000_000_000;
// classified(measured_machine): maximum distinct legs in a single 4^K joint candidate (4^4 = 256 cells)
const MAX_JOINT_CANDIDATE_LEGS: usize = 4;
// classified(wire_fact): 8-byte little-endian frame length prefix in zstar_publications.bin
const FRAME_HEADER_BYTES: usize = 8;

/// One constituent leg of a live executable [`JointCandidate`] requested for on-demand `Z*`
/// joint pricing.
#[derive(Clone, PartialEq, Eq)]
pub struct JointLegCandidate {
    pub origin: String,
    pub listing: Agreement,
    /// Explicit directional side (`Side::Buy` or `Side::Sell`) so multi-leg cross-venue pairs
    /// (e.g. `(Buy A, Sell B)` vs `(Sell A, Buy B)`) are always priced cleanly with zero bias.
    pub side: Side,
    /// Optional immediate (`IOC`) filter (`None` accepts any authorized mode).
    pub immediate: Option<bool>,
    /// Optional post-only filter (`None` accepts any authorized mode).
    pub post_only: Option<bool>,
}

/// One live executable single- or multi-leg (`K >= 1`) candidate requested for on-demand
/// `4^K`-cell joint `Z*` pricing (e.g., cross-venue `kalshi <-> polymarket-us` coupled factors
/// from `DirectSystemOne` or active funded menu legs from `desk::Engine`).
#[derive(Clone, PartialEq, Eq)]
pub struct JointCandidate {
    pub legs: Vec<JointLegCandidate>,
    /// Optional explicit execution horizon (ns). When `None`, uses each leg's authorized horizon
    /// (`route_rtt` for `Displayed` / shortest authorized fixed horizon for `TradedThrough`).
    pub horizon_ns: Option<u64>,
}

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

/// Configuration for [`DirectZStar::open`] and [`AsyncDirectZStar::spawn`].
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
    /// Optional durable append-only journal path (`<tape_dir>/zstar_publications.bin`) preserving
    /// anytime-valid `Calibration` state across restarts and exact live-vs-replay parity.
    pub journal_path: Option<PathBuf>,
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
            journal_path: None,
            evict_every_steps: DEFAULT_EVICT_EVERY_STEPS,
            max_ended_exemplars: DEFAULT_MAX_ENDED_EXEMPLARS,
            sampler_seed: tape_id,
        }
    }
}

/// Telemetry counters reported by [`DirectZStar`] and [`AsyncDirectZStar`].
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
    pub replayed_publications: u64,
    pub live_book_requests: u64,
    pub candidate_requests: u64,
    pub dropped_probes: u64,
    pub evicted_tracks: u64,
    pub joint_orders: joint::Scores,
    pub horizons: Vec<u64>,
    pub support_errors: BTreeMap<String, u64>,
    pub learned_timescales_s: Vec<f32>,
    pub learned_tail_df: Vec<f32>,
}

/// Read all complete length-framed `Publication` records from `path`, stopping cleanly before
/// any incomplete torn trailing frame left by an abrupt process crash. When `truncate_torn` is
/// true, truncates the file back to the last complete frame offset before returning.
pub(crate) fn read_publication_journal(
    path: &Path,
    truncate_torn: bool,
) -> Result<(Vec<Publication>, u64), String> {
    if !path.exists() {
        return Ok((Vec::new(), 0));
    }
    let file = File::open(path).map_err(|e| format!("open zstar journal {}: {e}", path.display()))?;
    let total_len = file
        .metadata()
        .map_err(|e| format!("stat zstar journal {}: {e}", path.display()))?
        .len();
    let mut reader = BufReader::new(file);
    let mut offset = 0u64;
    let mut rows = Vec::new();
    let mut header = [0u8; FRAME_HEADER_BYTES];
    let header_len = u64::try_from(FRAME_HEADER_BYTES).map_err(|_| "header size")?;
    while total_len - offset >= header_len {
        if reader.read_exact(&mut header).is_err() {
            break;
        }
        let body_len = u64::from_le_bytes(header);
        if body_len == 0 {
            break;
        }
        let Some(end) = offset
            .checked_add(header_len)
            .and_then(|v| v.checked_add(body_len))
        else {
            break;
        };
        if end > total_len {
            break;
        }
        let mut buf = Vec::new();
        if reader.by_ref().take(body_len).read_to_end(&mut buf).is_err()
            || u64::try_from(buf.len()) != Ok(body_len)
        {
            break;
        }
        let Ok(row) = serde_json::from_slice::<Publication>(&buf) else {
            break;
        };
        rows.push(row);
        offset = end;
    }
    drop(reader);
    if truncate_torn && offset < total_len {
        let f = OpenOptions::new()
            .write(true)
            .open(path)
            .map_err(|e| format!("open zstar journal for truncate {}: {e}", path.display()))?;
        f.set_len(offset)
            .map_err(|e| format!("truncate torn zstar journal {}: {e}", path.display()))?;
        f.sync_data()
            .map_err(|e| format!("sync truncated zstar journal {}: {e}", path.display()))?;
    }
    Ok((rows, offset))
}

struct JournalWriter {
    writer: BufWriter<File>,
}

impl JournalWriter {
    fn open_append(path: &Path) -> Result<(Self, Vec<Publication>), String> {
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("create journal dir {}: {e}", parent.display()))?;
        }
        let (rows, _) = read_publication_journal(path, true)?;
        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)
            .map_err(|e| format!("open zstar journal append {}: {e}", path.display()))?;
        Ok((
            Self {
                writer: BufWriter::new(file),
            },
            rows,
        ))
    }

    fn append_batch(&mut self, rows: &[Publication]) -> Result<(), String> {
        if rows.is_empty() {
            return Ok(());
        }
        for row in rows {
            forecast::append(&mut self.writer, row)?;
        }
        self.writer
            .flush()
            .map_err(|e| format!("flush zstar journal: {e}"))?;
        self.writer
            .get_ref()
            .sync_data()
            .map_err(|e| format!("sync zstar journal: {e}"))?;
        Ok(())
    }
}

fn record_prints(history: &mut History, transition: &Transition) -> Result<(), String> {
    for ev in transition.events() {
        if let Event::TradePrint { listing, price, .. } = ev {
            history.record_print_scale(listing, value(price)?);
        }
    }
    Ok(())
}

fn build_order_context(
    folded: &Folded,
    history: &History,
    action: &Action,
    listing: &Agreement,
) -> OrderContext {
    let (bids, asks, is_full) = if let Some(b) = folded
        .market
        .book(&action.origin, listing)
        .filter(|b| b.cut == action.book_seq)
    {
        (Some(&b.bids), Some(&b.asks), true)
    } else if let Some(top) = folded
        .market
        .top(&action.origin, listing)
        .filter(|top| top.cut == action.book_seq)
    {
        (Some(&top.bids), Some(&top.asks), false)
    } else {
        (None, None, false)
    };
    OrderContext::from_book(
        action.side,
        &action.limit,
        &action.quantity,
        &OrderBookSnapshot {
            bids,
            asks,
            is_full,
            tick_step: history.tick_step_f64(listing),
            recent_flow_rate: history.recent_flow_rate(listing),
        },
    )
}

struct PreparedAction {
    action: Arc<Action>,
    baseline: Arc<Baseline>,
    observation: Option<Arc<Observation>>,
    context: Option<OrderContext>,
    ex_ante_tte_ns: Option<u64>,
    chain: Digest,
}

struct PreparedJointIssue {
    chain: Digest,
    observations: Vec<Arc<Observation>>,
    subjects: Vec<Subject>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CodingDrain {
    None,
    PriorityOnly,
    Any,
}

struct ZStarWork {
    cut: u64,
    next_cut: u64,
    chain: Digest,
    serving: bool,
    began_run: bool,
    is_probe: bool,
    has_coding: bool,
    uncoded: Vec<(usize, u64, Vec<Text>)>,
    actions: Vec<PreparedAction>,
    joint_issues: Vec<PreparedJointIssue>,
    labels: Vec<Label>,
    invalidations: Vec<Publication>,
    frontend_stats: FrontendStats,
}

#[derive(Clone, Copy, Default)]
struct FrontendStats {
    steps: u64,
    first_seq: Option<u64>,
    last_seq: Option<u64>,
    observations: u64,
    incomplete_sources: u64,
    live_book_requests: u64,
    candidate_requests: u64,
    dropped_probes: u64,
    evicted_tracks: u64,
    model_invalidated_at: Option<u64>,
}

struct CodedBatch {
    codes: Vec<(usize, u64, Code)>,
    elapsed_ns: u128,
}

type CandidateKey = (
    Vec<(String, Key, bool, Option<bool>, Option<bool>)>,
    Option<u64>,
);

/// Fast, strictly microsecond-bounded frontend running directly on ONE canonical [`view::Folded`].
/// Performs zero DeBERTa forward passes, zero Burn inference, and zero disk fsyncs when
/// `allow_sync_coding == false`.
struct Frontend {
    model: Model,
    same_tape: bool,
    designs: Vec<Design>,
    designed_origins: BTreeSet<String>,
    origin_live_delays: BTreeMap<String, Vec<u64>>,
    fallback_horizons: Vec<u64>,
    last_live_request_ns: BTreeMap<(String, Key), u64>,
    last_candidate_books: BTreeMap<CandidateKey, (Vec<u64>, u64)>,
    candidate_refresh_ns: u64,
    joint_scope_nonce: u64,
    last_step_serving: bool,
    replayed_cuts: BTreeSet<u64>,
    max_replayed_cut: Option<u64>,
    history: History,
    processor: Processor,
    compiler: Compiler,
    panel: observed::Fold,
    sampler: Option<Sampler>,
    grids: Grids,
    finals: Finals,
    exchanges: BTreeSet<Key>,
    snapshots: BTreeMap<(String, Key, Option<u64>), Arc<Observation>>,
    evict_every_steps: u64,
    max_ended_exemplars: usize,
    stats: FrontendStats,
    support_errors: BTreeMap<String, u64>,
}

impl Frontend {
    fn allows_subject(&self, subject: &Subject) -> bool {
        if self.designs.is_empty() {
            return true;
        }
        self.designs.iter().any(|d| d.matches_subject(subject))
    }

    fn delays_for_origin(&self, origin: &str) -> Vec<u64> {
        if let Some(delays) = self.origin_live_delays.get(origin) {
            return delays.clone();
        }
        match self.fallback_horizons.first().copied() {
            Some(first) => vec![first],
            None => Vec::new(),
        }
    }

    fn observe_listing(
        &mut self,
        folded: &Folded,
        stamp: Stamp,
        origin: &str,
        listing: &Agreement,
        book_seq: Option<u64>,
        allow_sync_coding: bool,
    ) -> Result<Arc<Observation>, String> {
        let key = (origin.to_owned(), scoped_key(listing.id()), book_seq);
        if let Some(existing) = self.snapshots.get(&key) {
            return Ok(Arc::clone(existing));
        }
        let mut obs = if allow_sync_coding {
            self.history.observe(
                folded,
                &self.processor,
                stamp,
                origin,
                listing,
                book_seq,
            )?
        } else {
            self.history.observe_nonblocking(
                folded,
                &self.processor,
                stamp,
                origin,
                listing,
                book_seq,
            )?
        };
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
                    *self.support_errors.entry(reason).or_default() += 1;
                }
            }
        }
        self.stats.observations += 1;
        self.stats.incomplete_sources += u64::from(obs.missing_sources > 0);
        let obs = Arc::new(obs);
        self.snapshots.insert(key, Arc::clone(&obs));
        Ok(obs)
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_items(
        &mut self,
        folded: &Folded,
        items: Vec<Emitted>,
        t: &Transition,
        chain: Digest,
        serving: bool,
        allow_sync_coding: bool,
        shed_live_probes: bool,
        actions_out: &mut Vec<PreparedAction>,
        labels_out: &mut Vec<Label>,
    ) -> Result<(), String> {
        for item in items {
            match item {
                Emitted::Action(action, baseline) => {
                    if !serving || self.exchanges.contains(&action.listing) {
                        actions_out.push(PreparedAction {
                            action,
                            baseline,
                            observation: None,
                            context: None,
                            ex_ante_tte_ns: None,
                            chain,
                        });
                        continue;
                    }
                    if shed_live_probes {
                        self.stats.dropped_probes += 1;
                        actions_out.push(PreparedAction {
                            action,
                            baseline,
                            observation: None,
                            context: None,
                            ex_ante_tte_ns: None,
                            chain,
                        });
                        continue;
                    }
                    let listing = Agreement::of(Scoped::of(&action.listing.0, &action.listing.1));
                    if folded.view.payout_fix(&listing).is_some() {
                        actions_out.push(PreparedAction {
                            action,
                            baseline,
                            observation: None,
                            context: None,
                            ex_ante_tte_ns: None,
                            chain,
                        });
                        continue;
                    }
                    let observation = self.observe_listing(
                        folded,
                        t.stamp,
                        &action.origin,
                        &listing,
                        Some(action.book_seq),
                        allow_sync_coding,
                    )?;
                    if baseline.bid.as_ref().map(value).transpose()? != observation.bid
                        || baseline.ask.as_ref().map(value).transpose()? != observation.ask
                    {
                        return Err("action baseline changed".into());
                    }
                    let order_ctx = build_order_context(folded, &self.history, &action, &listing);
                    let ex_ante_tte_ns = self.history.ex_ante_tte_ns(&listing, t.stamp.wall_ns);
                    actions_out.push(PreparedAction {
                        action,
                        baseline,
                        observation: Some(observation),
                        context: Some(order_ctx),
                        ex_ante_tte_ns,
                        chain,
                    });
                }
                Emitted::Label(label) => {
                    labels_out.push(*label);
                }
            }
        }
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_step(
        &mut self,
        env: &Envelope,
        folded: &Folded,
        step: &FoldOutcome,
        chain: Digest,
        serving: bool,
        allow_sync_coding: bool,
        shed_live_probes: bool,
        coding_drain: CodingDrain,
    ) -> Result<ZStarWork, String> {
        let t = &step.transition;
        let cut = t.cut;
        let next_cut = folded.view.cut_u64();

        self.stats.steps += 1;
        self.stats.first_seq.get_or_insert(cut);
        self.stats.last_seq = Some(cut);

        let mut actions = Vec::new();
        let mut labels = Vec::new();
        let mut invalidations = Vec::new();

        let began_run = matches!(env.record, Record::Began { .. });
        if matches!(env.record, Record::Began { .. } | Record::Stopped { .. }) {
            self.history.reset(cut)?;
            self.last_live_request_ns.clear();
            self.last_candidate_books.clear();
            let interrupted = self.panel.interrupt(cut);
            if !interrupted.is_empty() {
                self.collect_items(
                    folded,
                    interrupted,
                    t,
                    chain,
                    false,
                    allow_sync_coding,
                    true,
                    &mut actions,
                    &mut labels,
                )?;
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

        for (claim, first) in self.finals.advance(&folded.view, t) {
            if self.same_tape
                && self.stats.model_invalidated_at.is_none()
                && first <= self.model.trained_through
                && self.model.trained_through < cut
            {
                self.stats.model_invalidated_at = Some(cut);
                invalidations.push(Publication::Invalidate {
                    evidence: cut,
                    model: self.model.clone(),
                    claim,
                    first,
                });
            }
        }

        let prospective = if self.same_tape {
            cut > self.model.trained_through
        } else {
            self.model
                .max_maturity_wall_ns
                .is_some_and(|max_wall| t.stamp.wall_ns > max_wall)
        };
        let past_journal = self
            .max_replayed_cut
            .is_none_or(|max_ev| cut > max_ev);
        let active_serving =
            serving && prospective && past_journal && self.stats.model_invalidated_at.is_none();

        self.last_step_serving = active_serving;

        self.panel.routes_mut().observe_record(&env.record, step)?;
        let stepped = self.panel.step(folded, t)?;
        self.collect_items(
            folded,
            stepped,
            t,
            chain,
            active_serving,
            allow_sync_coding,
            shed_live_probes,
            &mut actions,
            &mut labels,
        )?;

        if self.sampler.is_some() {
            if !active_serving || shed_live_probes {
                if active_serving && shed_live_probes {
                    self.stats.dropped_probes += 1;
                }
                if let Some(sampler) = &mut self.sampler {
                    sampler.observe_books(t);
                }
            } else {
                let mut requested_this_cut: BTreeSet<(String, Key)> = BTreeSet::new();
                // 1. Live designed-origin book prioritization: actively ticking books on
                // authorized venues receive immediate short-horizon Z* pricing so `active_bounds`
                // stays fresh at `b.cut == bound.book` instead of waiting on random `Sampler`
                // draws across 87k mostly quiet listings.
                if !self.designed_origins.is_empty() {
                    let mut live_requested = 0usize;
                    let mut resolver = folded.view.listing_resolver();
                    for ev in t.events() {
                        if live_requested >= MAX_LIVE_BOOK_REQUESTS_PER_STEP {
                            break;
                        }
                        let (Event::BookSnapshot {
                            origin, listing, ..
                        }
                        | Event::BookUpdates {
                            origin, listing, ..
                        }) = ev
                        else {
                            continue;
                        };
                        if !self.designed_origins.contains(origin) {
                            continue;
                        }
                        let mkey = (origin.clone(), scoped_key(listing.id()));
                        if requested_this_cut.contains(&mkey) {
                            continue;
                        }
                        if self.last_live_request_ns.get(&mkey).is_some_and(|&prev| {
                            t.stamp
                                .monotonic_ns
                                .checked_sub(prev)
                                .is_some_and(|dt| dt < LIVE_BOOK_MIN_INTERVAL_NS)
                        }) {
                            continue;
                        }
                        if self
                            .panel
                            .labelable_with(folded, &mut resolver, origin, listing)
                            .is_err()
                        {
                            continue;
                        }
                        let delays = self.delays_for_origin(origin);
                        if delays.is_empty() {
                            continue;
                        }
                        match self.panel.request(folded, t, origin, listing, &delays, 1) {
                            Ok(rows) => {
                                requested_this_cut.insert(mkey.clone());
                                self.last_live_request_ns.insert(mkey, t.stamp.monotonic_ns);
                                live_requested += 1;
                                self.stats.live_book_requests += 1;
                                self.collect_items(
                                    folded,
                                    rows,
                                    t,
                                    chain,
                                    active_serving,
                                    allow_sync_coding,
                                    shed_live_probes,
                                    &mut actions,
                                    &mut labels,
                                )?;
                            }
                            Err(reason) => {
                                *self
                                    .support_errors
                                    .entry(format!("{origin}: {reason}"))
                                    .or_default() += 1;
                            }
                        }
                    }
                }
                // 2. Stratified background Sampler coverage across longer horizons (60s / 1h),
                // skipping any `(origin, listing)` already requested on this exact cut so
                // `(action_id, horizon_ns)` never collides.
                let draws = {
                    let sampler = self.sampler.as_mut().ok_or("missing sampler")?;
                    let panel = &mut self.panel;
                    let mut resolver = folded.view.listing_resolver();
                    sampler.step(t, &mut |origin, listing| {
                        panel.labelable_with(folded, &mut resolver, origin, listing)
                    })?
                };
                for draw in draws {
                    let mkey = (draw.origin.clone(), scoped_key(draw.listing.id()));
                    if requested_this_cut.contains(&mkey) {
                        continue;
                    }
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
                            requested_this_cut.insert(mkey);
                            self.collect_items(
                                folded,
                                rows,
                                t,
                                chain,
                                active_serving,
                                allow_sync_coding,
                                shed_live_probes,
                                &mut actions,
                                &mut labels,
                            )?;
                        }
                        Err(reason) => {
                            *self
                                .support_errors
                                .entry(format!("{}: {reason}", draw.origin))
                                .or_default() += 1;
                        }
                    }
                }
            }
        }

        let has_live_actions = actions.iter().any(|a| a.observation.is_some());
        let uncoded = if allow_sync_coding {
            Vec::new()
        } else {
            match coding_drain {
                CodingDrain::None => Vec::new(),
                CodingDrain::PriorityOnly => self.history.drain_priority_uncoded(
                    &folded.view,
                    &self.processor,
                    MAX_UNCODED_PER_STEP,
                )?,
                CodingDrain::Any if has_live_actions => self.history.drain_priority_uncoded(
                    &folded.view,
                    &self.processor,
                    MAX_UNCODED_PER_STEP,
                )?,
                CodingDrain::Any => {
                    if self.history.uncoded_len() > 0 {
                        self.history.drain_uncoded(
                            &folded.view,
                            &self.processor,
                            MAX_UNCODED_PER_STEP,
                        )?
                    } else {
                        Vec::new()
                    }
                }
            }
        };

        if self.evict_every_steps > 0 && self.stats.steps.is_multiple_of(self.evict_every_steps) {
            let evicted = self.history.evict_ended(self.max_ended_exemplars)?;
            self.stats.evicted_tracks +=
                u64::try_from(evicted).map_err(|_| "evicted track count overflow")?;
        }

        let has_coding = !uncoded.is_empty();
        let is_probe = has_live_actions;

        Ok(ZStarWork {
            cut,
            next_cut,
            chain,
            serving: active_serving,
            began_run,
            is_probe,
            has_coding,
            uncoded,
            actions,
            joint_issues: Vec::new(),
            labels,
            invalidations,
            frontend_stats: self.stats,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_live_candidates(
        &mut self,
        folded: &Folded,
        candidates: &[JointCandidate],
        t: &Transition,
        chain: Digest,
        allow_sync_coding: bool,
        shed_live_probes: bool,
        allow_priority_coding: bool,
    ) -> Result<Option<ZStarWork>, String> {
        if candidates.is_empty() || !self.last_step_serving {
            return Ok(None);
        }
        if shed_live_probes {
            self.stats.dropped_probes += 1;
            return Ok(None);
        }
        let next_cut = folded.view.cut_u64();
        if t.cut.checked_add(1) != Some(next_cut) {
            return Err("candidate request transition does not match folded cut".into());
        }

        let mut joint_issues: Vec<PreparedJointIssue> = Vec::new();
        let mut extra_labels: Vec<Label> = Vec::new();
        let mut dispatched_candidates = 0usize;

        for candidate in candidates {
            if dispatched_candidates >= MAX_CANDIDATE_REQUESTS_PER_STEP {
                break;
            }
            if candidate.legs.is_empty() || candidate.legs.len() > MAX_JOINT_CANDIDATE_LEGS {
                continue;
            }
            // Pre-check every leg (authorized origin, non-exchange, labelable standing book, and
            // current book_cut) BEFORE opening any trial so a missing/unauthorized leg 1 never
            // opens an orphaned trial on leg 0, and unchanged books never thrash re-pricing.
            let mut all_ready = true;
            let mut leg_book_cuts = Vec::with_capacity(candidate.legs.len());
            let mut ckey_legs = Vec::with_capacity(candidate.legs.len());
            {
                let mut resolver = folded.view.listing_resolver();
                for leg in &candidate.legs {
                    if !self.designs.is_empty() && !self.designed_origins.contains(&leg.origin) {
                        all_ready = false;
                        break;
                    }
                    let key = scoped_key(leg.listing.id());
                    if self.exchanges.contains(&key)
                        || self
                            .panel
                            .labelable_with(folded, &mut resolver, &leg.origin, &leg.listing)
                            .is_err()
                    {
                        all_ready = false;
                        break;
                    }
                    let book_cut = match folded.market.book(&leg.origin, &leg.listing) {
                        Some(b) => Some(b.cut),
                        None => folded
                            .market
                            .top(&leg.origin, &leg.listing)
                            .map(|top| top.cut),
                    };
                    let Some(book_cut) = book_cut else {
                        all_ready = false;
                        break;
                    };
                    leg_book_cuts.push(book_cut);
                    ckey_legs.push((
                        leg.origin.clone(),
                        key,
                        leg.side == Side::Buy,
                        leg.immediate,
                        leg.post_only,
                    ));
                }
            }
            if !all_ready {
                continue;
            }
            let ckey: CandidateKey = (ckey_legs, candidate.horizon_ns);
            if self
                .last_candidate_books
                .get(&ckey)
                .is_some_and(|(prev_cuts, prev_ns)| {
                    *prev_cuts == leg_book_cuts
                        && t.stamp
                            .monotonic_ns
                            .checked_sub(*prev_ns)
                            .is_some_and(|dt| dt < self.candidate_refresh_ns)
                })
            {
                continue;
            }

            let before_issues = joint_issues.len();
            if candidate.legs.len() == 1 {
                let leg = &candidate.legs[0];
                let delays = match candidate.horizon_ns {
                    Some(h) if h > 0 => vec![h],
                    Some(_) => continue,
                    None => self.delays_for_origin(&leg.origin),
                };
                if delays.is_empty() {
                    continue;
                }
                self.joint_scope_nonce = self
                    .joint_scope_nonce
                    .checked_add(1)
                    .ok_or("joint scope nonce overflow")?;
                let scope_tag = self.joint_scope_nonce;
                let Ok(rows) = self.panel.request_joint_leg(
                    folded,
                    t,
                    &leg.origin,
                    &leg.listing,
                    &delays,
                    scope_tag,
                    Some(leg.side),
                    leg.immediate,
                    leg.post_only,
                ) else {
                    continue;
                };
                for item in rows {
                    match item {
                        Emitted::Label(label) => extra_labels.push(*label),
                        Emitted::Action(action, _baseline) => {
                            let obs = self.observe_listing(
                                folded,
                                t.stamp,
                                &action.origin,
                                &leg.listing,
                                Some(action.book_seq),
                                allow_sync_coding,
                            )?;
                            if obs.payout_limit.is_none() && obs.settlement_scale.is_none() {
                                continue;
                            }
                            let ctx =
                                build_order_context(folded, &self.history, &action, &leg.listing);
                            let tte = self.history.ex_ante_tte_ns(&leg.listing, t.stamp.wall_ns);
                            for &h in action.horizons.iter() {
                                if candidate.horizon_ns.is_some_and(|want| want != h) {
                                    continue;
                                }
                                let subject = Subject::of_with_context(&action, h, Some(ctx))?
                                    .with_ex_ante_tte(tte);
                                if !self.allows_subject(&subject) {
                                    continue;
                                }
                                joint_issues.push(PreparedJointIssue {
                                    chain,
                                    observations: vec![Arc::clone(&obs)],
                                    subjects: vec![subject],
                                });
                            }
                        }
                    }
                }
            } else {
                let mut observations: Vec<Arc<Observation>> =
                    Vec::with_capacity(candidate.legs.len());
                let mut subjects: Vec<Subject> = Vec::with_capacity(candidate.legs.len());
                let mut complete = true;
                for leg in &candidate.legs {
                    let delays = match candidate.horizon_ns {
                        Some(h) if h > 0 => vec![h],
                        Some(_) => {
                            complete = false;
                            break;
                        }
                        None => self.delays_for_origin(&leg.origin),
                    };
                    if delays.is_empty() {
                        complete = false;
                        break;
                    }
                    self.joint_scope_nonce = self
                        .joint_scope_nonce
                        .checked_add(1)
                        .ok_or("joint scope nonce overflow")?;
                    let scope_tag = self.joint_scope_nonce;
                    let Ok(rows) = self.panel.request_joint_leg(
                        folded,
                        t,
                        &leg.origin,
                        &leg.listing,
                        &delays,
                        scope_tag,
                        Some(leg.side),
                        leg.immediate,
                        leg.post_only,
                    ) else {
                        complete = false;
                        break;
                    };
                    let mut chosen: Option<(Arc<Observation>, Subject, bool)> = None;
                    for item in rows {
                        match item {
                            Emitted::Label(label) => extra_labels.push(*label),
                            Emitted::Action(action, _baseline) => {
                                let obs = self.observe_listing(
                                    folded,
                                    t.stamp,
                                    &action.origin,
                                    &leg.listing,
                                    Some(action.book_seq),
                                    allow_sync_coding,
                                )?;
                                if obs.payout_limit.is_none() && obs.settlement_scale.is_none() {
                                    continue;
                                }
                                let ctx = build_order_context(
                                    folded,
                                    &self.history,
                                    &action,
                                    &leg.listing,
                                );
                                let tte =
                                    self.history.ex_ante_tte_ns(&leg.listing, t.stamp.wall_ns);
                                for &h in action.horizons.iter() {
                                    if candidate.horizon_ns.is_some_and(|want| want != h) {
                                        continue;
                                    }
                                    let subject =
                                        Subject::of_with_context(&action, h, Some(ctx))?
                                            .with_ex_ante_tte(tte);
                                    if !self.allows_subject(&subject) {
                                        continue;
                                    }
                                    let is_immediate = subject.immediate;
                                    let replace = match &chosen {
                                        None => true,
                                        Some((_, _, prev_imm)) => !*prev_imm && is_immediate,
                                    };
                                    if replace {
                                        chosen = Some((Arc::clone(&obs), subject, is_immediate));
                                    }
                                }
                            }
                        }
                    }
                    let Some((obs, subject, _)) = chosen else {
                        complete = false;
                        break;
                    };
                    observations.push(obs);
                    subjects.push(subject);
                }
                if complete && subjects.len() == candidate.legs.len() {
                    joint_issues.push(PreparedJointIssue {
                        chain,
                        observations,
                        subjects,
                    });
                }
            }
            if joint_issues.len() > before_issues {
                self.last_candidate_books
                    .insert(ckey, (leg_book_cuts, t.stamp.monotonic_ns));
                dispatched_candidates += 1;
            }
        }

        let uncoded = if !allow_sync_coding
            && allow_priority_coding
            && self.history.priority_uncoded_len() > 0
        {
            self.history.drain_priority_uncoded(
                &folded.view,
                &self.processor,
                MAX_UNCODED_PER_STEP,
            )?
        } else {
            Vec::new()
        };
        if joint_issues.is_empty() && extra_labels.is_empty() && uncoded.is_empty() {
            return Ok(None);
        }
        let requested = u64::try_from(joint_issues.len()).map_err(|_| "candidate count")?;
        self.stats.candidate_requests += requested;
        let is_probe = !joint_issues.is_empty();
        let has_coding = !uncoded.is_empty();
        Ok(Some(ZStarWork {
            cut: t.cut,
            next_cut,
            chain,
            serving: true,
            began_run: false,
            is_probe,
            has_coding,
            uncoded,
            actions: Vec::new(),
            joint_issues,
            labels: extra_labels,
            invalidations: Vec::new(),
            frontend_stats: self.stats,
        }))
    }
}

/// Neural coding, Burn inference, `joint::Panel`, anytime-valid `Calibration` (`Ledger`), and
/// durable journal state machine. Runs synchronously in [`DirectZStar`] or on the dedicated
/// `"one-view-zstar"` worker thread in [`AsyncDirectZStar`].
struct WorkerState {
    trainer: Trainer,
    coder: Arc<Coder>,
    model: Model,
    table: observed::Table,
    joint: joint::Panel,
    ledger: Ledger,
    journal: Option<JournalWriter>,
    replayed_by_cut: BTreeMap<u64, Vec<Publication>>,
    max_replayed_cut: Option<u64>,
    report: DirectZStarReport,
}

impl WorkerState {
    fn apply_journal_through(&mut self, cut: u64, next_cut: u64) -> Result<Vec<Publication>, String> {
        let mut applied = Vec::new();
        while self
            .replayed_by_cut
            .first_key_value()
            .is_some_and(|(&ev, _)| ev <= cut)
        {
            let Some((_, rows)) = self.replayed_by_cut.pop_first() else {
                break;
            };
            self.report.replayed_publications +=
                u64::try_from(rows.len()).map_err(|_| "replayed count overflow")?;
            applied.extend(rows);
        }
        if !applied.is_empty() {
            self.ledger.apply_direct(next_cut, applied.clone())?;
        }
        Ok(applied)
    }

    fn process(
        &mut self,
        work: ZStarWork,
    ) -> Result<(Option<CodedBatch>, Vec<Publication>), String> {
        self.report.steps = work.frontend_stats.steps;
        self.report.first_seq = work.frontend_stats.first_seq;
        self.report.last_seq = work.frontend_stats.last_seq;
        self.report.observations = work.frontend_stats.observations;
        self.report.incomplete_sources = work.frontend_stats.incomplete_sources;
        self.report.live_book_requests = work.frontend_stats.live_book_requests;
        self.report.candidate_requests = work.frontend_stats.candidate_requests;
        self.report.dropped_probes = work.frontend_stats.dropped_probes;
        self.report.evicted_tracks = work.frontend_stats.evicted_tracks;
        self.report.model_invalidated_at = work.frontend_stats.model_invalidated_at;

        // 1. Background DeBERTa coding off `"one-view"`.
        let coded = if !work.uncoded.is_empty() {
            let started = Instant::now();
            let mut out = Vec::with_capacity(work.uncoded.len());
            for chunk in work.uncoded.chunks(WORKER_CODING_BATCH) {
                let groups: Vec<&[Text]> = chunk.iter().map(|(_, _, t)| t.as_slice()).collect();
                let codes = self.coder.codes(&groups)?;
                for ((row, generation, _), code) in chunk.iter().zip(codes) {
                    out.push((*row, *generation, code));
                }
            }
            Some(CodedBatch {
                codes: out,
                elapsed_ns: started.elapsed().as_nanos(),
            })
        } else {
            None
        };

        // 2. Replay persisted durable `Publication`s into `Ledger` (`Calibration`) through `work.cut`.
        let replayed = self.apply_journal_through(work.cut, work.next_cut)?;

        let past_journal = self
            .max_replayed_cut
            .is_none_or(|max_ev| work.cut > max_ev);

        // 3. Keep empirical `Table` updated across both catch-up and live receipts.
        let mut emitted = Vec::new();
        for prepared in work.actions {
            let em = Emitted::Action(prepared.action, prepared.baseline);
            self.table.observe(&em);
            let Emitted::Action(action, baseline) = em else {
                continue;
            };
            if !past_journal || !work.serving {
                continue;
            }
            let Some(observation) = prepared.observation else {
                continue;
            };
            let report = &mut self.report;
            let ledger = &self.ledger;
            self.joint.register_matching(
                joint::AtIssue {
                    action: &action,
                    observation: &observation,
                    baseline: &baseline,
                    table: &self.table,
                    model: Some((&self.trainer, self.model.clone())),
                    chain: prepared.chain,
                    training: false,
                    context: prepared.context,
                    ex_ante_tte_ns: prepared.ex_ante_tte_ns,
                },
                |subject| ledger.allows_subject(subject),
                |row| {
                    report.publications += 1;
                    report.predictions += u64::from(matches!(row, Publication::Issue(_)));
                    emitted.push(row.clone());
                    Ok(())
                },
            )?;
        }

        for prepared in work.joint_issues {
            if !past_journal || !work.serving {
                continue;
            }
            if !prepared
                .subjects
                .iter()
                .all(|subject| self.ledger.allows_subject(subject))
            {
                continue;
            }
            let issue = Issue::predict(
                &self.trainer,
                &self.model,
                prepared.chain,
                &prepared.observations,
                prepared.subjects.clone(),
            )?;
            for subject in prepared.subjects {
                self.joint.enroll_joint_leg(subject)?;
            }
            self.report.publications += 1;
            self.report.predictions += 1;
            emitted.push(Publication::Issue(issue));
        }

        for label in work.labels {
            let em = Emitted::Label(Box::new(label));
            self.table.observe(&em);
            let Emitted::Label(label) = em else {
                continue;
            };
            if !past_journal || label.change {
                continue;
            }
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

        if past_journal {
            // Conservatively close any dangling unresolved pre-crash trial at `Record::Began`
            // so SIGKILL recovery never leaves a Calibration stratum deadlocked on `pending`.
            if work.began_run {
                let already_closed: BTreeSet<(Digest, u64)> = emitted
                    .iter()
                    .filter_map(|row| match row {
                        Publication::Outcome {
                            action, horizon_ns, ..
                        }
                        | Publication::Censored {
                            action, horizon_ns, ..
                        } => Some((*action, *horizon_ns)),
                        Publication::Issue(_)
                        | Publication::Invalidate { .. }
                        | Publication::Retract { .. } => None,
                    })
                    .collect();
                for (action, horizon_ns) in self.ledger.unresolved_ids() {
                    if !already_closed.contains(&(action, horizon_ns)) {
                        self.report.publications += 1;
                        emitted.push(Publication::Censored {
                            evidence: work.cut,
                            action,
                            horizon_ns,
                            label: work.chain,
                        });
                    }
                }
            }
            for row in work.invalidations {
                self.report.publications += 1;
                emitted.push(row);
            }
            if !emitted.is_empty() {
                if let Some(journal) = &mut self.journal {
                    journal.append_batch(&emitted)?;
                }
                self.ledger.apply_direct(work.next_cut, emitted.clone())?;
            }
        }

        self.report.joint_orders = self.joint.scores.clone();
        if past_journal {
            Ok((coded, emitted))
        } else {
            Ok((coded, replayed))
        }
    }
}

fn build_components(
    cfg: DirectZStarConfig,
    blobs: BlobStore,
    writable_journal: bool,
) -> Result<(Frontend, WorkerState), String> {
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
    let coder = Arc::clone(&learned.coder);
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
    let trained_tape = trainer
        .lineage()
        .trained_tape
        .ok_or("trained checkpoint lacks trained_tape identity")?;
    let same_tape = trained_tape == cfg.tape_id;
    let model = Model {
        tape: trained_tape,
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

    let designs_for_frontend = cfg.designs.clone();
    let mut designed_origins = BTreeSet::new();
    let mut origin_fixed: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    for d in &designs_for_frontend {
        designed_origins.insert(d.origin.clone());
        if !d.route_rtt && d.horizon_ns > 0 {
            origin_fixed
                .entry(d.origin.clone())
                .or_default()
                .push(d.horizon_ns);
        }
    }
    let fallback_horizons = cfg.horizons_ns.clone();
    let mut origin_live_delays: BTreeMap<String, Vec<u64>> = BTreeMap::new();
    for origin in &designed_origins {
        if let Some(hs) = origin_fixed.get_mut(origin) {
            hs.sort_unstable();
            hs.dedup();
            if let Some(&first) = hs.first() {
                origin_live_delays.insert(origin.clone(), vec![first]);
                continue;
            }
        }
        if let Some(&first) = fallback_horizons.first() {
            origin_live_delays.insert(origin.clone(), vec![first]);
        }
    }

    let mut ledger = Ledger::in_memory(cfg.tape_id);
    if !cfg.designs.is_empty() {
        ledger.authorize_designs(&blobs, cfg.designs)?;
    }

    let (journal, existing_rows) = match (&cfg.journal_path, writable_journal) {
        (Some(path), true) => {
            let (writer, rows) = JournalWriter::open_append(path)?;
            (Some(writer), rows)
        }
        (Some(path), false) => {
            let (rows, _) = read_publication_journal(path, false)?;
            (None, rows)
        }
        (None, _) => (None, Vec::new()),
    };
    let mut replayed_by_cut: BTreeMap<u64, Vec<Publication>> = BTreeMap::new();
    let mut max_replayed_cut: Option<u64> = None;
    for row in existing_rows {
        let ev = row.evidence();
        max_replayed_cut = Some(match max_replayed_cut {
            Some(prev) => prev.max(ev),
            None => ev,
        });
        replayed_by_cut.entry(ev).or_default().push(row);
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

    let replayed_cuts: BTreeSet<u64> = replayed_by_cut.keys().copied().collect();

    // classified(wire_fact): refresh unchanged candidate bounds at half the minimum design max_age_ns
    const REFRESH_DIVISOR: u64 = 2;
    let candidate_refresh_ns = match designs_for_frontend.iter().map(|d| d.max_age_ns).min() {
        Some(min_age) => (min_age / REFRESH_DIVISOR).max(1),
        None => DEFAULT_CANDIDATE_REFRESH_NS,
    };

    let frontend = Frontend {
        model: model.clone(),
        same_tape,
        designs: designs_for_frontend,
        designed_origins,
        origin_live_delays,
        fallback_horizons,
        last_live_request_ns: BTreeMap::new(),
        last_candidate_books: BTreeMap::new(),
        candidate_refresh_ns,
        joint_scope_nonce: 0,
        last_step_serving: false,
        replayed_cuts,
        max_replayed_cut,
        history,
        processor,
        compiler,
        panel,
        sampler,
        grids: Grids::default(),
        finals: Finals::default(),
        exchanges: BTreeSet::new(),
        snapshots: BTreeMap::new(),
        evict_every_steps: cfg.evict_every_steps,
        max_ended_exemplars: cfg.max_ended_exemplars,
        stats: FrontendStats::default(),
        support_errors: BTreeMap::new(),
    };
    let worker = WorkerState {
        trainer,
        coder,
        model,
        table: observed::Table::default(),
        joint: joint::Panel::default(),
        ledger,
        journal,
        replayed_by_cut,
        max_replayed_cut,
        report,
    };
    Ok((frontend, worker))
}

/// Synchronous in-process Z* engine over ONE canonical [`view::Folded`] (deterministic
/// `semarb replay` and unit/integration controls).
pub struct DirectZStar {
    frontend: Frontend,
    worker: WorkerState,
}

impl DirectZStar {
    /// Load the graduated Format-6 checkpoint, reader, authorized transport designs, and any
    /// existing read-only publication journal (`cfg.journal_path`).
    pub fn open(cfg: DirectZStarConfig, blobs: BlobStore) -> Result<Self, String> {
        let (frontend, worker) = build_components(cfg, blobs, false)?;
        Ok(Self { frontend, worker })
    }

    /// Advance Z* synchronously by one folded tape record already applied to ONE [`view::Folded`].
    pub fn observe_step(
        &mut self,
        env: &Envelope,
        folded: &Folded,
        step: &FoldOutcome,
        chain: Digest,
        serving: bool,
    ) -> Result<Vec<Publication>, String> {
        let work = self.frontend.prepare_step(
            env,
            folded,
            step,
            chain,
            serving,
            true,
            false,
            CodingDrain::None,
        )?;
        let (_, emitted) = self.worker.process(work)?;
        self.worker.report.support_errors = self.frontend.support_errors.clone();
        Ok(emitted)
    }

    /// Request on-demand single- or multi-leg (`K >= 1`) `4^K`-cell joint `Z*` pricing for live
    /// executable candidates (e.g. cross-venue `DirectSystemOne` coupled factors) synchronously
    /// at the current folded transition.
    pub fn request_live_candidates(
        &mut self,
        folded: &Folded,
        candidates: &[JointCandidate],
        transition: &Transition,
        chain: Digest,
    ) -> Result<Vec<Publication>, String> {
        let Some(work) = self.frontend.prepare_live_candidates(
            folded,
            candidates,
            transition,
            chain,
            true,
            false,
            false,
        )?
        else {
            return Ok(Vec::new());
        };
        let (_, emitted) = self.worker.process(work)?;
        self.worker.report.support_errors = self.frontend.support_errors.clone();
        Ok(emitted)
    }

    /// Manually trigger ended-track eviction (`History::evict_ended`) to reclaim RAM immediately.
    pub fn evict_ended(&mut self) -> Result<usize, String> {
        let evicted = self
            .frontend
            .history
            .evict_ended(self.frontend.max_ended_exemplars)?;
        let count = u64::try_from(evicted).map_err(|_| "evicted track count overflow")?;
        self.frontend.stats.evicted_tracks += count;
        self.worker.report.evicted_tracks = self.frontend.stats.evicted_tracks;
        Ok(evicted)
    }

    /// Active, calibrated, non-disputed, unfixed, book-cut-matched, time-valid `Z*` bounds
    /// ready to pass straight as `&[Arc<Bound>]` into [`crate::engine::Engine::prepare_cut`].
    pub fn active_bounds(&self, folded: &Folded, now_monotonic_ns: u64) -> Vec<Arc<Bound>> {
        self.worker.ledger.active_bounds(
            folded,
            folded.view.cut_u64(),
            now_monotonic_ns,
            &self.frontend.finals.disputes,
        )
    }

    /// Immutable snapshot of all calibrated bounds currently held by the in-memory ledger.
    pub fn snapshot(&self) -> Snapshot {
        self.worker.ledger.snapshot()
    }

    /// Current authenticated history citation (`None` before first publication).
    pub fn citation(&self) -> Option<Citation> {
        self.worker.ledger.citation()
    }

    /// Active settlement disputes tracked on this tape.
    pub fn disputes(&self) -> &Arc<Disputes> {
        &self.frontend.finals.disputes
    }

    /// Loaded model lineage metadata.
    pub fn model(&self) -> &Model {
        &self.frontend.model
    }

    /// Cumulative telemetry counters.
    pub fn report(&self) -> &DirectZStarReport {
        &self.worker.report
    }

    /// Current `(active_tracks, allocated_track_slots)` in `History` for memory telemetry.
    pub fn history_tracks(&self) -> (usize, usize) {
        (
            self.frontend.history.active_tracks(),
            self.frontend.history.track_slots(),
        )
    }
}

enum WorkerMsg {
    Step(Box<ZStarWork>),
    Flush(mpsc::SyncSender<Result<(), String>>),
}

struct PublishedState {
    snapshot: Arc<Snapshot>,
    citation: Option<Citation>,
    report: DirectZStarReport,
    error: Option<String>,
}

/// Non-blocking single-process ONE-`View` Z* engine (`ACCEPTANCE.md` B3/E3).
///
/// Runs microsecond state tracking on `"one-view"` and offloads 100% of CPU DeBERTa text coding,
/// Burn neural forward inference (`Issue::predict`), anytime-valid `Calibration` updates, and
/// durable journal persistence (`<tape_dir>/zstar_publications.bin`) onto a dedicated
/// `"one-view-zstar"` background thread.
pub struct AsyncDirectZStar {
    frontend: Frontend,
    work_tx: Option<mpsc::Sender<WorkerMsg>>,
    codes_rx: mpsc::Receiver<CodedBatch>,
    inflight_probes: Arc<AtomicUsize>,
    inflight_coding: Arc<AtomicUsize>,
    shutting_down: Arc<AtomicBool>,
    published: Arc<Mutex<PublishedState>>,
    worker_handle: Option<JoinHandle<()>>,
}

impl AsyncDirectZStar {
    /// Open `DirectZStar`, replay any existing durable publication journal cleanly (truncating
    /// torn crash tails), and spawn the dedicated `"one-view-zstar"` worker thread.
    pub fn spawn(cfg: DirectZStarConfig, blobs: BlobStore) -> Result<Self, String> {
        let (frontend, mut worker) = build_components(cfg, blobs, true)?;
        let initial_published = Arc::new(Mutex::new(PublishedState {
            snapshot: Arc::new(worker.ledger.snapshot()),
            citation: worker.ledger.citation(),
            report: worker.report.clone(),
            error: None,
        }));
        let (work_tx, work_rx) = mpsc::channel::<WorkerMsg>();
        let (codes_tx, codes_rx) = mpsc::channel::<CodedBatch>();
        let inflight_probes = Arc::new(AtomicUsize::new(0));
        let inflight_coding = Arc::new(AtomicUsize::new(0));
        let shutting_down = Arc::new(AtomicBool::new(false));

        let worker_published = Arc::clone(&initial_published);
        let worker_inflight = Arc::clone(&inflight_probes);
        let worker_coding = Arc::clone(&inflight_coding);
        let worker_shutting_down = Arc::clone(&shutting_down);
        let worker_handle = thread::Builder::new()
            .name("one-view-zstar".to_owned())
            .spawn(move || {
                let mut fatal: Option<String> = None;
                for msg in work_rx {
                    match msg {
                        WorkerMsg::Step(mut work) => {
                            let is_probe = work.is_probe;
                            let has_coding = work.has_coding;
                            if fatal.is_none() {
                                // During clean shutdown, drop queued background DeBERTa coding
                                // and new probe predictions immediately while still persisting
                                // already-arrived outcomes, censors, retractions, and invalidations.
                                if worker_shutting_down.load(Ordering::Acquire) {
                                    work.uncoded.clear();
                                    work.actions.clear();
                                    work.joint_issues.clear();
                                }
                                match worker.process(*work) {
                                    Ok((coded, changed_pubs)) => {
                                        if let Some(batch) = coded {
                                            let _ = codes_tx.send(batch);
                                        }
                                        if !changed_pubs.is_empty() {
                                            let snap = Arc::new(worker.ledger.snapshot());
                                            let cit = worker.ledger.citation();
                                            let rep = worker.report.clone();
                                            let mut guard = worker_published
                                                .lock()
                                                .expect("zstar published poisoned");
                                            guard.snapshot = snap;
                                            guard.citation = cit;
                                            guard.report = rep;
                                        }
                                    }
                                    Err(err) => {
                                        fatal = Some(err.clone());
                                        let mut guard = worker_published
                                            .lock()
                                            .expect("zstar published poisoned");
                                        guard.error = Some(err);
                                    }
                                }
                            }
                            if is_probe {
                                worker_inflight.fetch_sub(1, Ordering::AcqRel);
                            }
                            if has_coding {
                                worker_coding.fetch_sub(1, Ordering::AcqRel);
                            }
                        }
                        WorkerMsg::Flush(reply) => {
                            let res = match &fatal {
                                Some(err) => Err(err.clone()),
                                None => {
                                    let snap = Arc::new(worker.ledger.snapshot());
                                    let cit = worker.ledger.citation();
                                    let rep = worker.report.clone();
                                    let mut guard = worker_published
                                        .lock()
                                        .expect("zstar published poisoned");
                                    guard.snapshot = snap;
                                    guard.citation = cit;
                                    guard.report = rep;
                                    Ok(())
                                }
                            };
                            let _ = reply.send(res);
                        }
                    }
                }
            })
            .map_err(|e| format!("spawn one-view-zstar: {e}"))?;

        Ok(Self {
            frontend,
            work_tx: Some(work_tx),
            codes_rx,
            inflight_probes,
            inflight_coding,
            shutting_down,
            published: initial_published,
            worker_handle: Some(worker_handle),
        })
    }

    /// Advance the fast `"one-view"` frontend by one folded receipt in microseconds (zero DeBERTa,
    /// zero Burn inference, zero disk fsync) and hand off coding/inference/persistence work to the
    /// `"one-view-zstar"` worker thread.
    pub fn observe_step(
        &mut self,
        env: &Envelope,
        folded: &Folded,
        step: &FoldOutcome,
        chain: Digest,
        serving: bool,
    ) -> Result<(), String> {
        // 1. Drain any completed background DeBERTa codes into `History` non-blocking.
        while let Ok(batch) = self.codes_rx.try_recv() {
            let _ = self
                .frontend
                .history
                .install_codes(&batch.codes, batch.elapsed_ns)?;
        }
        // 2. Surface any fatal worker error fail-closed immediately.
        if let Some(err) = self
            .published
            .lock()
            .expect("zstar published poisoned")
            .error
            .clone()
        {
            return Err(format!("one-view-zstar worker: {err}"));
        }

        let probes_in_flight = self.inflight_probes.load(Ordering::Acquire);
        let coding_in_flight = self.inflight_coding.load(Ordering::Acquire);
        let shed_live_probes = probes_in_flight >= MAX_INFLIGHT_SINGLE_PROBES;
        let coding_drain = if coding_in_flight >= MAX_INFLIGHT_CODING {
            CodingDrain::None
        } else if probes_in_flight > 0 {
            CodingDrain::PriorityOnly
        } else {
            CodingDrain::Any
        };
        let work = self.frontend.prepare_step(
            env,
            folded,
            step,
            chain,
            serving,
            false,
            shed_live_probes,
            coding_drain,
        )?;

        let mut needs_journal_replay = false;
        while self
            .frontend
            .replayed_cuts
            .first()
            .is_some_and(|&ev| ev <= work.cut)
        {
            let _ = self.frontend.replayed_cuts.pop_first();
            needs_journal_replay = true;
        }
        // Always deliver steps carrying live probes, background coding slices, panel
        // actions/labels, invalidations, run boundaries, or due durable-journal catch-up cuts;
        // skip empty idle catch-up ticks so restart replay never allocates no-op queue entries.
        let needs_worker = work.is_probe
            || work.has_coding
            || !work.actions.is_empty()
            || !work.labels.is_empty()
            || !work.invalidations.is_empty()
            || work.began_run
            || needs_journal_replay;
        if needs_worker {
            if work.is_probe {
                self.inflight_probes.fetch_add(1, Ordering::AcqRel);
            }
            if work.has_coding {
                self.inflight_coding.fetch_add(1, Ordering::AcqRel);
            }
            let tx = self
                .work_tx
                .as_ref()
                .ok_or("one-view-zstar channel closed")?;
            tx.send(WorkerMsg::Step(Box::new(work)))
                .map_err(|_| "one-view-zstar worker exited".to_owned())?;
        }
        Ok(())
    }

    /// Request on-demand single- or multi-leg (`K >= 1`) `4^K`-cell joint `Z*` pricing for live
    /// executable candidates non-blocking on `"one-view"`, offloading neural inference,
    /// `Calibration` enrollment, and durable journal sync onto `"one-view-zstar"`.
    pub fn request_live_candidates(
        &mut self,
        folded: &Folded,
        candidates: &[JointCandidate],
        transition: &Transition,
        chain: Digest,
    ) -> Result<usize, String> {
        if let Some(err) = self
            .published
            .lock()
            .expect("zstar published poisoned")
            .error
            .clone()
        {
            return Err(format!("one-view-zstar worker: {err}"));
        }
        let shed_live_probes =
            self.inflight_probes.load(Ordering::Acquire) >= MAX_INFLIGHT_PROBES;
        let allow_priority_coding =
            self.inflight_coding.load(Ordering::Acquire) < MAX_INFLIGHT_CODING;
        let Some(work) = self.frontend.prepare_live_candidates(
            folded,
            candidates,
            transition,
            chain,
            false,
            shed_live_probes,
            allow_priority_coding,
        )?
        else {
            return Ok(0);
        };
        let queued = work.joint_issues.len();
        if work.is_probe {
            self.inflight_probes.fetch_add(1, Ordering::AcqRel);
        }
        if work.has_coding {
            self.inflight_coding.fetch_add(1, Ordering::AcqRel);
        }
        let tx = self
            .work_tx
            .as_ref()
            .ok_or("one-view-zstar channel closed")?;
        tx.send(WorkerMsg::Step(Box::new(work)))
            .map_err(|_| "one-view-zstar worker exited".to_owned())?;
        Ok(queued)
    }

    /// Wait until all queued work has been processed and persisted on `"one-view-zstar"`.
    pub fn flush(&mut self) -> Result<(), String> {
        let tx = self
            .work_tx
            .as_ref()
            .ok_or("one-view-zstar channel closed")?;
        let (reply_tx, reply_rx) = mpsc::sync_channel(1);
        tx.send(WorkerMsg::Flush(reply_tx))
            .map_err(|_| "one-view-zstar worker exited".to_owned())?;
        let res = reply_rx
            .recv()
            .map_err(|_| "one-view-zstar worker dropped flush".to_owned())?;
        while let Ok(batch) = self.codes_rx.try_recv() {
            let _ = self
                .frontend
                .history
                .install_codes(&batch.codes, batch.elapsed_ns)?;
        }
        res
    }

    /// Active, calibrated, non-disputed, unfixed, book-cut-matched, time-valid `Z*` bounds
    /// filtered directly against ONE canonical [`view::Folded`] in nanoseconds (lock-free read
    /// of the latest worker-published immutable `Arc<Snapshot>`).
    pub fn active_bounds(&self, folded: &Folded, now_monotonic_ns: u64) -> Vec<Arc<Bound>> {
        let snap = Arc::clone(
            &self
                .published
                .lock()
                .expect("zstar published poisoned")
                .snapshot,
        );
        snap.active_bounds(
            folded,
            folded.view.cut_u64(),
            now_monotonic_ns,
            &self.frontend.finals.disputes,
        )
    }

    /// Latest worker-published immutable snapshot.
    pub fn snapshot(&self) -> Arc<Snapshot> {
        Arc::clone(
            &self
                .published
                .lock()
                .expect("zstar published poisoned")
                .snapshot,
        )
    }

    /// Latest worker-published authenticated history citation.
    pub fn citation(&self) -> Option<Citation> {
        self.published
            .lock()
            .expect("zstar published poisoned")
            .citation
    }

    /// Latest cumulative telemetry snapshot.
    pub fn report(&self) -> DirectZStarReport {
        let mut rep = self
            .published
            .lock()
            .expect("zstar published poisoned")
            .report
            .clone();
        rep.support_errors = self.frontend.support_errors.clone();
        rep.steps = self.frontend.stats.steps;
        rep.live_book_requests = self.frontend.stats.live_book_requests;
        rep.candidate_requests = self.frontend.stats.candidate_requests;
        rep.dropped_probes = self.frontend.stats.dropped_probes;
        rep.evicted_tracks = self.frontend.stats.evicted_tracks;
        rep
    }

    /// Current `(active_tracks, allocated_track_slots)` in `History`.
    pub fn history_tracks(&self) -> (usize, usize) {
        (
            self.frontend.history.active_tracks(),
            self.frontend.history.track_slots(),
        )
    }
}

impl Drop for AsyncDirectZStar {
    fn drop(&mut self) {
        self.shutting_down.store(true, Ordering::Release);
        self.work_tx.take();
        if let Some(handle) = self.worker_handle.take() {
            let _ = handle.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outcome::forecast::{Basis, Issue, Subject, CELLS};
    use exact::num::{PosMag, Sign, Q};
    use intake::order_wire::format_ratio;
    use serde_json::Value;

    #[test]
    fn durable_journal_survives_torn_tail_and_preserves_calibration_and_sigkill_recovery()
    -> Result<(), String> {
        let dir = std::env::temp_dir().join(format!(
            "semarb-zstar-journal-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let blobs = BlobStore::for_tape_dir(&dir);
        let tape_id = tape::blob::sha256_bytes(b"durable-zstar-journal-tape");
        let chain = tape::blob::sha256_bytes(b"durable-zstar-chain");
        let evidence_sha256 = blobs
            .put(b"h4-graduation-scorecard-proof")
            .map_err(|e| e.to_string())?;
        let model = Model {
            tape: tape_id,
            trained_through: 0,
            weights_sha256: tape::blob::sha256_bytes(b"grad_v6bal_ep1_33e8ee29c"),
            prior_sha256: None,
            max_maturity_wall_ns: None,
        };
        let design = Design {
            model: model.clone(),
            registered_through: 0,
            evidence_sha256,
            origin: "kalshi".into(),
            account: None,
            basis: Basis::Displayed,
            horizon_ns: 0,
            route_rtt: true,
            max_age_ns: 60_000_000_000,
            drift: "1/100".into(),
            risk_rank: 0,
        };
        let journal_path = dir.join(PUBLICATIONS_FILE);

        // Run 1: persist 200 calibrated 15-min trials + 1 dangling unresolved pre-SIGKILL Issue.
        let (mut writer, initial) = JournalWriter::open_append(&journal_path)?;
        assert!(initial.is_empty());
        let mut ledger1 = Ledger::in_memory(tape_id);
        ledger1.authorize_designs(&blobs, vec![design.clone()])?;

        let make_issue = |ev: u64, code: &str, rtt: u64, cents: u64| {
            let subj = Subject {
                action_id: tape::blob::sha256_bytes(&ev.to_le_bytes()),
                origin: "kalshi".into(),
                listing: (b"kalshi market".to_vec(), code.as_bytes().to_vec()),
                book: 1,
                buy: true,
                immediate: true,
                post_only: false,
                limit: format_ratio(&Q::from_u64_ratio(
                    Sign::Pos,
                    cents,
                    PosMag::from_u64(100).unwrap(),
                )),
                quantity: "10".into(),
                arrival_ns: Some(rtt),
                horizon_ns: rtt,
                basis: Basis::Displayed,
                one_in: 1,
                context: None,
                ex_ante_tte_ns: Some(600_000_000_000),
            };
            Publication::Issue(Issue {
                monotonic_ns: ev,
                wall_ns: None,
                evidence: ev,
                chain,
                model: model.clone(),
                orders: vec![subj],
                cells: CELLS
                    .map(|b| (vec![b], if b == (true, true) { "9/10" } else { "1/30" }.into()))
                    .into(),
                lineage: vec![vec![chain]],
                missing_sources: vec![0],
                epistemic: None,
            })
        };

        let mut cut = 1u64;
        for i in 0..200u64 {
            let rtt = 15_000_000 + i * 1_000;
            let iss = make_issue(cut, &format!("KXBTC15M-{i}"), rtt, 20 + (i % 60));
            let settlement = tape::blob::sha256_bytes(&format!("settle-{i}").into_bytes());
            let paid = i % 10 != 0;
            let out = Publication::Outcome {
                evidence: cut + 1,
                action: tape::blob::sha256_bytes(&cut.to_le_bytes()),
                horizon_ns: rtt,
                fill: settlement,
                settlement,
                whole: paid,
                paid,
            };
            writer.append_batch(&[iss.clone(), out.clone()])?;
            ledger1.apply_direct(cut + 2, vec![iss, out])?;
            cut += 2;
        }
        // Dangling unresolved trial right before simulated SIGKILL.
        let dangling_rtt = 16_000_000;
        let dangling_ev = cut;
        let dangling = make_issue(dangling_ev, "KXBTC15M-DANGLING", dangling_rtt, 55);
        writer.append_batch(std::slice::from_ref(&dangling))?;
        ledger1.apply_direct(dangling_ev + 1, vec![dangling])?;
        drop(writer);

        // Corrupt the tail with 11 truncated bytes simulating mid-write SIGKILL.
        {
            let mut f = OpenOptions::new()
                .append(true)
                .open(&journal_path)
                .map_err(|e| e.to_string())?;
            f.write_all(&[99, 0, 0, 0, 0, 0, 0, 0, b'{', b'"', b'x'])
                .map_err(|e| e.to_string())?;
            f.sync_data().map_err(|e| e.to_string())?;
        }

        // Run 2 (restart): open_append truncates the torn tail and replays all 401 valid rows.
        let (mut writer2, replayed) = JournalWriter::open_append(&journal_path)?;
        assert_eq!(replayed.len(), 401);
        let mut ledger2 = Ledger::in_memory(tape_id);
        ledger2.authorize_designs(&blobs, vec![design])?;
        let mut by_cut: BTreeMap<u64, Vec<Publication>> = BTreeMap::new();
        for row in replayed {
            by_cut.entry(row.evidence()).or_default().push(row);
        }
        for (ev, batch) in by_cut {
            ledger2.apply_direct(ev + 1, batch)?;
        }

        // Verify dangling pre-SIGKILL trial is detected and conservatively censored at Record::Began.
        let unresolved = ledger2.unresolved_ids();
        assert_eq!(unresolved.len(), 1);
        let began_cut = dangling_ev + 5;
        let censor_rows: Vec<Publication> = unresolved
            .into_iter()
            .map(|(action, horizon_ns)| Publication::Censored {
                evidence: began_cut,
                action,
                horizon_ns,
                label: chain,
            })
            .collect();
        writer2.append_batch(&censor_rows)?;
        ledger2.apply_direct(began_cut + 1, censor_rows)?;
        assert!(ledger2.unresolved_ids().is_empty());

        // Immediately after restart recovery, a brand-new post-restart Issue must STILL receive
        // a narrowed active CredalSet law (NOT wiped back to n = 0 / radius = 1.0!).
        let post_ev = began_cut + 1;
        let post_issue = make_issue(post_ev, "KXBTC15M-POST-RESTART", 16_555_000, 70);
        writer2.append_batch(std::slice::from_ref(&post_issue))?;
        ledger2.apply_direct(post_ev + 1, vec![post_issue])?;
        let snap = ledger2.snapshot();
        let data: Vec<Value> =
            serde_json::from_str(include_str!("../../bin/zstar-state/btc_pair.json"))
                .map_err(|e| e.to_string())?;
        let raw = data[0]["body"].as_str().ok_or("raw")?;
        assert!(!raw.is_empty());

        let mut folded = Folded::default();
        let at = Stamp {
            wall_ns: 1,
            monotonic_ns: 1,
        };
        folded.apply(
            1,
            at,
            &Event::BookSnapshot {
                origin: "kalshi".into(),
                stream_id: 1,
                listing: Agreement::of(Scoped::of(b"kalshi market", b"KXBTC15M-POST-RESTART")),
                extent: exact::schema::BookExtent::Full,
                bids: vec![exact::schema::BookLevel {
                    price: Q::from_u64_ratio(Sign::Pos, 69, PosMag::from_u64(100).unwrap()),
                    qty: Q::from_u64(10),
                }],
                asks: vec![exact::schema::BookLevel {
                    price: Q::from_u64_ratio(Sign::Pos, 70, PosMag::from_u64(100).unwrap()),
                    qty: Q::from_u64(10),
                }],
                sequence: None,
            },
        );
        folded.view.advance(post_ev + 1, Stamp { wall_ns: post_ev + 1, monotonic_ns: post_ev + 1 });
        let active = snap.active_bounds(&folded, post_ev + 1, post_ev + 1, &Disputes::default());
        assert_eq!(
            active.len(),
            1,
            "restarted DirectZStar must preserve narrowed Calibration radius < 1 and emit active Bound immediately"
        );
        // Verify read-only replay sees all 403 complete records cleanly (no torn bytes left).
        let (ro_rows, _) = read_publication_journal(&journal_path, false)?;
        assert_eq!(ro_rows.len(), 403);
        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }

    #[test]
    fn multi_leg_joint_panel_propagates_outcome_censored_and_retract_and_filters_authorized_horizons()
    -> Result<(), String> {
        let dir = std::env::temp_dir().join(format!(
            "semarb-zstar-multileg-panel-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        ));
        std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
        let blobs = BlobStore::for_tape_dir(&dir);
        let tape_id = tape::blob::sha256_bytes(b"multileg-panel-tape");
        let chain = tape::blob::sha256_bytes(b"multileg-panel-chain");
        let evidence_sha256 = blobs
            .put(b"h4-multileg-panel-evidence")
            .map_err(|e| e.to_string())?;
        let model = Model {
            tape: tape_id,
            trained_through: 0,
            weights_sha256: tape::blob::sha256_bytes(b"grad_v6bal_ep1_33e8ee29c"),
            prior_sha256: None,
            max_maturity_wall_ns: None,
        };
        let d_kalshi_rtt = Design {
            model: model.clone(),
            registered_through: 0,
            evidence_sha256,
            origin: "kalshi".into(),
            account: None,
            basis: Basis::Displayed,
            horizon_ns: 0,
            route_rtt: true,
            max_age_ns: 60_000_000_000,
            drift: "1/100".into(),
            risk_rank: 0,
        };
        let d_pmus_1s = Design {
            model: model.clone(),
            registered_through: 0,
            evidence_sha256,
            origin: "polymarket-us".into(),
            account: None,
            basis: Basis::TradedThrough,
            horizon_ns: 1_000_000_000,
            route_rtt: false,
            max_age_ns: 60_000_000_000,
            drift: "1/100".into(),
            risk_rank: 1,
        };
        let mut ledger = Ledger::in_memory(tape_id);
        ledger.authorize_designs(&blobs, vec![d_kalshi_rtt, d_pmus_1s])?;

        let kalshi_rtt_subj = Subject {
            action_id: tape::blob::sha256_bytes(b"leg-kalshi-rtt"),
            origin: "kalshi".into(),
            listing: (b"kalshi market".to_vec(), b"KXBTC-A".to_vec()),
            book: 1,
            buy: true,
            immediate: true,
            post_only: false,
            limit: "1/2".into(),
            quantity: "10".into(),
            arrival_ns: Some(15_000_000),
            horizon_ns: 15_000_000,
            basis: Basis::Displayed,
            one_in: 1,
            context: None,
            ex_ante_tte_ns: Some(300_000_000_000),
        };
        let mut kalshi_1s_uncovered = kalshi_rtt_subj.clone();
        kalshi_1s_uncovered.horizon_ns = 1_000_000_000;
        let pmus_1s_subj = Subject {
            action_id: tape::blob::sha256_bytes(b"leg-pmus-1s"),
            origin: "polymarket-us".into(),
            listing: (b"pmus market".to_vec(), b"PMUS-BTC-A".to_vec()),
            book: 1,
            buy: false,
            immediate: false,
            post_only: true,
            limit: "1/2".into(),
            quantity: "10".into(),
            arrival_ns: Some(18_000_000),
            horizon_ns: 1_000_000_000,
            basis: Basis::TradedThrough,
            one_in: 1,
            context: None,
            ex_ante_tte_ns: Some(300_000_000_000),
        };
        let mut pmus_rtt_uncovered = pmus_1s_subj.clone();
        pmus_rtt_uncovered.horizon_ns = 18_000_000;

        // Authorized-horizon filtering skips uncovered `(Displayed, 1s)` & `(TradedThrough, rtt)`
        // while allowing `(Displayed, route_rtt)` & `(TradedThrough, 1s)`.
        assert!(ledger.allows_subject(&kalshi_rtt_subj));
        assert!(!ledger.allows_subject(&kalshi_1s_uncovered));
        assert!(ledger.allows_subject(&pmus_1s_subj));
        assert!(!ledger.allows_subject(&pmus_rtt_uncovered));

        // Issue a 2-leg cross-venue `Publication::Issue` and enroll BOTH legs in `joint::Panel`.
        let mut cells = Vec::new();
        for a in CELLS {
            for b in CELLS {
                cells.push((vec![a, b], "1/16".into()));
            }
        }
        let issue = Publication::Issue(Issue {
            monotonic_ns: 10,
            wall_ns: None,
            evidence: 10,
            chain,
            model: model.clone(),
            orders: vec![kalshi_rtt_subj.clone(), pmus_1s_subj.clone()],
            cells,
            lineage: vec![vec![chain], vec![chain]],
            missing_sources: vec![0, 0],
            epistemic: None,
        });
        ledger.apply_direct(11, vec![issue])?;

        let mut panel = joint::Panel::default();
        panel.enroll_joint_leg(kalshi_rtt_subj.clone())?;
        panel.enroll_joint_leg(pmus_1s_subj.clone())?;

        // Fill both legs, settle both legs -> `joint::Panel` MUST emit BOTH `Publication::Outcome`s
        // even though `point == None`, and `Ledger` MUST accept them cleanly.
        let mut emitted = Vec::new();
        let fill_k = Label {
            id: tape::blob::sha256_bytes(b"fill-k"),
            action: kalshi_rtt_subj.action_id,
            usable: 12,
            horizon_ns: kalshi_rtt_subj.horizon_ns,
            observed_through: 12,
            censored: false,
            censor_cause: observed::CensorCause::None,
            elapsed_ns: Some(kalshi_rtt_subj.horizon_ns),
            change: false,
            kind: observed::Kind::Fill {
                filled: Q::from_u64(10),
                basis: observed::Basis::Displayed { book_seq: 12 },
                cash: None,
            },
        };
        let fill_p = Label {
            id: tape::blob::sha256_bytes(b"fill-p"),
            action: pmus_1s_subj.action_id,
            usable: 13,
            horizon_ns: pmus_1s_subj.horizon_ns,
            observed_through: 13,
            censored: false,
            censor_cause: observed::CensorCause::None,
            elapsed_ns: Some(pmus_1s_subj.horizon_ns),
            change: false,
            kind: observed::Kind::Fill {
                filled: Q::from_u64(10),
                basis: observed::Basis::TradedThrough { print_seq: Some(13) },
                cash: None,
            },
        };
        panel.observe(&fill_k, |r| {
            emitted.push(r.clone());
            Ok(())
        })?;
        panel.observe(&fill_p, |r| {
            emitted.push(r.clone());
            Ok(())
        })?;
        assert!(emitted.is_empty());

        let mk_award = |listing: Key, side: Side, positive: bool, cut: u64| {
            Some(Box::new(reading::outcome::Award {
                listing,
                asset: exact::name::Asset::of(Scoped::of(b"currency", b"USD")),
                side,
                amount: if positive { Q::one() } else { Q::zero() },
                long_unit: if positive { Q::one() } else { Q::zero() },
                basis: None,
                label: if positive { "yes".into() } else { "no".into() },
                preliminary: false,
                determination: exact::num::Mag::from_u64(cut),
                schedule: reading::outcome::Schedule::default(),
            }))
        };
        let settle_k = Label {
            id: tape::blob::sha256_bytes(b"settle-k"),
            action: kalshi_rtt_subj.action_id,
            usable: 14,
            horizon_ns: 0,
            observed_through: 14,
            censored: false,
            censor_cause: observed::CensorCause::None,
            elapsed_ns: None,
            change: false,
            kind: observed::Kind::Settled {
                outcome: kalshi_rtt_subj.listing.clone(),
                grade: "yes".into(),
                pay: Q::one(),
                long: mk_award(kalshi_rtt_subj.listing.clone(), Side::Buy, true, 14),
                short: mk_award(kalshi_rtt_subj.listing.clone(), Side::Sell, false, 14),
                preliminary: false,
            },
        };
        let settle_p = Label {
            id: tape::blob::sha256_bytes(b"settle-p"),
            action: pmus_1s_subj.action_id,
            usable: 15,
            horizon_ns: 0,
            observed_through: 15,
            censored: false,
            censor_cause: observed::CensorCause::None,
            elapsed_ns: None,
            change: false,
            kind: observed::Kind::Settled {
                outcome: pmus_1s_subj.listing.clone(),
                grade: "no".into(),
                pay: Q::zero(),
                long: mk_award(pmus_1s_subj.listing.clone(), Side::Buy, false, 15),
                short: mk_award(pmus_1s_subj.listing.clone(), Side::Sell, true, 15),
                preliminary: false,
            },
        };
        panel.observe(&settle_k, |r| {
            emitted.push(r.clone());
            Ok(())
        })?;
        panel.observe(&settle_p, |r| {
            emitted.push(r.clone());
            Ok(())
        })?;
        assert_eq!(emitted.len(), 2);
        assert!(emitted
            .iter()
            .all(|r| matches!(r, Publication::Outcome { .. })));
        ledger.apply_direct(16, std::mem::take(&mut emitted))?;
        assert!(ledger.unresolved_ids().is_empty());

        // Retracting leg 0's settlement MUST emit `Publication::Retract` even with `point == None`.
        let retract_k = Label {
            id: tape::blob::sha256_bytes(b"retract-k"),
            action: kalshi_rtt_subj.action_id,
            usable: 17,
            horizon_ns: 0,
            observed_through: 17,
            censored: false,
            censor_cause: observed::CensorCause::None,
            elapsed_ns: None,
            change: false,
            kind: observed::Kind::Retracted { label: settle_k.id },
        };
        panel.observe(&retract_k, |r| {
            emitted.push(r.clone());
            Ok(())
        })?;
        assert_eq!(emitted.len(), 1);
        assert!(matches!(emitted[0], Publication::Retract { .. }));
        ledger.apply_direct(18, std::mem::take(&mut emitted))?;
        assert_eq!(ledger.unresolved_ids().len(), 1);

        // Enrolling another multi-leg subject and censoring its fill MUST emit `Publication::Censored`.
        let mut censored_subj = kalshi_rtt_subj.clone();
        censored_subj.action_id = tape::blob::sha256_bytes(b"leg-censored");
        panel.enroll_joint_leg(censored_subj.clone())?;
        let fill_censored = Label {
            id: tape::blob::sha256_bytes(b"fill-censored"),
            action: censored_subj.action_id,
            usable: 19,
            horizon_ns: censored_subj.horizon_ns,
            observed_through: 19,
            censored: true,
            censor_cause: observed::CensorCause::ExogenousGap,
            elapsed_ns: Some(1_000_000),
            change: false,
            kind: observed::Kind::Fill {
                filled: Q::zero(),
                basis: observed::Basis::Displayed { book_seq: 19 },
                cash: None,
            },
        };
        panel.observe(&fill_censored, |r| {
            emitted.push(r.clone());
            Ok(())
        })?;
        assert_eq!(emitted.len(), 1);
        assert!(matches!(emitted[0], Publication::Censored { .. }));

        let _ = std::fs::remove_dir_all(&dir);
        Ok(())
    }
}
