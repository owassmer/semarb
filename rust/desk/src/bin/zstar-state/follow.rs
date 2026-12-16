//! Live single-decode bus follower for $Z^*$.
//!
//! Follows `capture`'s shared-memory ring through [`intake::bus::Follower`] and emits sequenced
//! typed reads bound to the publisher's chain digest. Where the ring no longer holds the steps the
//! follower needs (it attaches late, or the publisher laps it), [`Replica`] and [`History`] are
//! rebuilt from the tape's ops store as capture restarts from it, and the tape is folded only
//! from where the store leaves off to the ring's next step ([`rebuild`]). History holds no path
//! through steps it did not read: it starts again where the rebuild starts folding, as at a run's
//! start or a pruned hole. Holds zero credentials, zero order channels, and zero private account
//! predictors.

use super::{score::label, PriorOptions};
use exact::name::Agreement;
use intake::{
    bus::{Applied, Followed, Follower, Publisher, Receipt, Replica},
    ops, Fold as Intake,
};
use latent::world::{
    device, value, History, Learned, Measure, Observation, Processor, Query, Trainer,
};
use reading::{
    archive::Prior,
    outcome::{Compiler, Law},
};
use serde::Serialize;
use serde_json::json;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{BufWriter, Write},
    path::{Path, PathBuf},
    sync::Arc,
};
use tape::{
    record::{Record, Seq},
    store::TapeReader,
};
use view::{scoped_key, Event, Key, Stamp, View};

pub(super) struct FollowOptions {
    pub ring: PathBuf,
    pub tape: PathBuf,
    pub reader: PathBuf,
    pub checkpoint: PathBuf,
    pub reads: PathBuf,
    pub report: PathBuf,
    pub device: String,
    pub prior: Option<PriorOptions>,
    pub until: Option<u64>,
}

impl FollowOptions {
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
        let prior = super::parse_prior(&mut fields)?;
        let device = match fields.remove("--device") {
            Some(x) => x,
            None => "flex".into(),
        };
        let until = fields
            .remove("--until")
            .map(|s| s.parse::<u64>().map_err(|_| "invalid --until"))
            .transpose()?;
        let mut path = |name: &str| {
            fields
                .remove(name)
                .map(PathBuf::from)
                .ok_or_else(|| format!("missing {name}"))
        };
        let options = Self {
            ring: path("--ring")?,
            tape: path("--tape")?,
            reader: path("--reader")?,
            checkpoint: path("--checkpoint")?,
            reads: path("--reads")?,
            report: path("--report")?,
            device,
            prior,
            until,
        };
        if !fields.is_empty() {
            return Err(format!("unknown arguments: {:?}", fields.keys()));
        }
        Ok(options)
    }
}

#[derive(Default, Serialize)]
pub(super) struct FollowReport {
    pub steps: u64,
    pub first_seq: Option<u64>,
    pub last_seq: Option<u64>,
    pub writer: u64,
    pub trained_through: u64,
    pub checkpoint_sha256: [u8; 32],
    pub prior_sha256: Option<[u8; 32]>,
    pub last_chain: Option<[u8; 32]>,
    pub gaps: u64,
    pub resyncs: u64,
    pub decode_errors: u64,
    pub route_observations: u64,
    pub observations: u64,
    pub incomplete_sources: u64,
    pub stale_book_updates: u64,
    pub predictions: u64,
    pub issued_to_file: u64,
    pub support_errors: BTreeMap<String, u64>,
    pub learned_timescales_s: Vec<f32>,
    pub learned_tail_df: Vec<f32>,
    /// Each rebuild: the store it restarted from, and how far the store and the tape took it.
    pub restarts: Vec<Restart>,
}

fn create_file(path: &Path) -> Result<File, String> {
    File::options()
        .write(true)
        .create_new(true)
        .open(path)
        .map_err(|e| format!("{}: {e}", path.display()))
}

fn record_prints(history: &mut History, transition: &view::Transition) -> Result<(), String> {
    for ev in transition.events() {
        if let Event::TradePrint { listing, price, .. } = ev {
            history.record_print_scale(listing, value(price)?);
        }
    }
    Ok(())
}

/// Where a rebuild restarted the fold, and how far the store and the tape took it.
#[derive(Clone, Debug, Serialize)]
pub(super) struct Restart {
    /// The ops store it restarted from.
    pub store: PathBuf,
    /// The store's checkpoint it restarted from; none where the store holds none yet, and the
    /// tape is folded from its first record.
    pub checkpoint: Option<u64>,
    /// The stored receipts applied after the checkpoint.
    pub applied: u64,
    /// The first receipt folded from the tape after them.
    pub folded_from: u64,
    /// How many receipts were folded from the tape.
    pub folded: u64,
    /// The first step the rebuilt replica does not hold: the ring goes on from there.
    pub next: u64,
}

/// The ops store a follower of `tape` restarts from: the one of the tape's stores this build
/// reads whole ([`ops::forms`]), as capture restarts from its own. A tape is folded live by one
/// capture build, so it has one; none, or more than one, is refused by name.
fn readable_store(tape: &Path) -> Result<PathBuf, String> {
    let own = ops::forms();
    let readable: Vec<PathBuf> = ops::stores(tape)
        .map_err(|e| format!("{}: {e}", tape.display()))?
        .into_iter()
        .filter(|(_, stated)| stated.as_ref().is_some_and(|stated| own.reads(stated).is_ok()))
        .map(|(dir, _)| dir)
        .collect();
    match readable.as_slice() {
        [one] => Ok(one.clone()),
        [] => Err(format!(
            "{} has no ops store this build reads, so a follower the ring no longer feeds cannot restart",
            tape.display()
        )),
        [_, _, ..] => Err(format!(
            "{} has more than one ops store this build reads: {readable:?}",
            tape.display()
        )),
    }
}

/// [`Replica`] and causal [`History`] for a follower the ring no longer feeds, holding at least
/// every step before `target`, the step the ring delivers next. The fold restarts from the tape's
/// ops store as capture restarts from it ([`ops::restore_dir`]: its newest checkpoint, and the
/// steps stored after it as far as the fold's session is known there), or from the empty state
/// where the store holds no checkpoint yet; the tape is then folded from there up to `target`.
/// Where the store already holds `target`, every stored step is applied and nothing is folded:
/// the replica stands past the ring's next step, and the follower passes over the ring's steps it
/// holds ([`Follower::resume`]). Stored steps are applied faster than capture records, which
/// folding a long tape again from its first record never is.
///
/// History holds no path through steps it did not read: it starts where the tape's fold starts
/// (where the replica stands, when nothing is folded), as at a run's start or a pruned hole, and
/// is advanced over every step folded.
pub(super) fn rebuild(
    tape: &Path,
    target: u64,
    learned: Learned,
    prior: Option<Arc<Prior>>,
) -> Result<(Replica, History, Restart), String> {
    let blobs = TapeReader::open(tape)
        .map_err(|e| format!("open tape: {e}"))?
        .blob_store();
    let loader_blobs = blobs.clone();
    let mut history = History::with_blobs(
        learned,
        move |digest| loader_blobs.get_verified(digest).map_err(|e| e.to_string()),
        prior,
    )?;
    let store = readable_store(tape)?;
    // `target` stands for the tape's end: the tape holds every receipt before it and the ring
    // every step from it on. So where the store reaches it, every stored step is applied (the
    // replica needs no session past them); otherwise only as far as the session is known, and
    // the tape is folded from there.
    let restored = ops::restore_dir(&store, Some(blobs.clone()), target, |cut| ops::begins_run(tape, cut))
        .map_err(|e| format!("{}: {e}", store.display()))?;
    let (mut publisher, checkpoint, applied) = match restored {
        Some(restored) => (restored.publisher, Some(restored.checkpoint), restored.applied),
        None => (Publisher::new(Intake::with_blob_store(blobs.clone())), None, 0),
    };
    if !publisher.fold().full_observations() {
        return Err(format!("{} omits market observations required by Z* history", store.display()));
    }
    let folded_from = publisher.taken();
    let mut folded = 0u64;
    if folded_from < target {
        let mut reader =
            TapeReader::open_at(tape, Seq(folded_from)).map_err(|e| format!("open tape: {e}"))?;
        while publisher.taken() < target {
            let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? else {
                return Err(format!(
                    "the tape ends at {}, before the ring's next step {target}",
                    publisher.taken()
                ));
            };
            let seq = env.seq.0;
            if matches!(env.record, Record::Began { .. } | Record::Stopped { .. })
                || seq > history.next()
            {
                history.reset(seq)?;
            }
            let published = publisher
                .take(&env)
                .map_err(|e| format!("fold the tape at {seq}: {e}"))?
                .ok_or_else(|| format!("full observation fold skipped receipt {seq}"))?;
            history.advance(publisher.folded(), &published.step.transition)?;
            record_prints(&mut history, &published.step.transition)?;
            folded += 1;
        }
    }
    let next = publisher.taken();
    if history.next() != next {
        history.reset(next)?;
    }
    let chain = publisher.chain();
    let replica = Replica::at(publisher.into_folded(), Some(blobs), next, chain);
    let restart = Restart {
        store,
        checkpoint,
        applied,
        folded_from,
        folded,
        next,
    };
    Ok((replica, history, restart))
}

/// Stateful bus follower owning [`Follower`] + [`History`] with explicit gap/resync fences.
pub(super) struct BusTracker {
    tape: PathBuf,
    follower: Follower,
    history: History,
    learned: Learned,
    prior: Option<Arc<Prior>>,
    pub gaps: u64,
    pub resyncs: u64,
    /// Each rebuild: the store it restarted from, and how far the store and the tape took it.
    pub restarts: Vec<Restart>,
}

impl BusTracker {
    pub(super) fn attach(
        tape: PathBuf,
        ring: &Path,
        learned: Learned,
        prior: Option<Arc<Prior>>,
    ) -> Result<Self, String> {
        let reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
        let blobs = reader.blob_store();
        let loader_blobs = blobs.clone();
        let history = History::with_blobs(
            learned.clone(),
            move |digest| loader_blobs.get_verified(digest).map_err(|e| e.to_string()),
            prior.clone(),
        )?;
        let mut follower =
            Follower::attach(ring, Replica::new(Some(blobs))).map_err(|e| format!("ring: {e}"))?;
        if !follower.full_observations() {
            return Err(format!("{} omits market observations required by Z* history", ring.display()));
        }
        let mut resyncs = 0u64;
        let mut restarts = Vec::new();
        let start = follower.resumes_at();
        let history = if start > 0 {
            let (replica, rebuilt, restart) = rebuild(&tape, start, learned.clone(), prior.clone())?;
            follower.resume(replica);
            resyncs += 1;
            restarts.push(restart);
            rebuilt
        } else {
            history
        };
        Ok(Self {
            tape,
            follower,
            history,
            learned,
            prior,
            gaps: 0,
            resyncs,
            restarts,
        })
    }

    pub(super) fn view(&self) -> &View {
        self.follower.view()
    }

    pub(super) fn writer(&self) -> u64 {
        self.follower.writer()
    }

    #[cfg(test)]
    pub(super) fn history_next(&self) -> u64 {
        self.history.next()
    }

    /// Take the next verified step from the ring, sleeping until one is published when `wait`.
    /// On [`Followed::Gap`] the [`Replica`] and [`History`] are rebuilt through at least
    /// `resumes_at()` ([`rebuild`]) and `Ok(None)` is returned: no read is issued from a state
    /// that missed steps.
    pub(super) fn next_step(&mut self, wait: bool) -> Result<Option<Applied>, String> {
        let found = if wait {
            self.follower.wait()
        } else {
            self.follower.poll()
        }
        .map_err(|stopped| format!("bus follower stopped: {stopped:?}"))?;
        match found {
            Followed::Step(applied) => {
                let cut = applied.outcome.transition.cut;
                if matches!(
                    applied.receipt,
                    Receipt::Began { .. } | Receipt::Stopped { .. }
                ) || cut > self.history.next()
                {
                    self.history.reset(cut)?;
                }
                self.history
                    .advance(self.follower.folded(), &applied.outcome.transition)?;
                record_prints(&mut self.history, &applied.outcome.transition)?;
                Ok(Some(*applied))
            }
            Followed::Gap { .. } => {
                self.gaps += 1;
                let target = self.follower.resumes_at();
                let (replica, rebuilt, restart) =
                    rebuild(&self.tape, target, self.learned.clone(), self.prior.clone())?;
                self.follower.resume(replica);
                self.history = rebuilt;
                self.resyncs += 1;
                self.restarts.push(restart);
                Ok(None)
            }
            Followed::Level => Ok(None),
        }
    }
}

struct FollowState {
    tracker: BusTracker,
    trainer: Trainer,
    processor: Processor,
    compiler: Compiler,
    writer: BufWriter<File>,
    report: FollowReport,
    listing_seen: BTreeSet<Key>,
    fixing_seen: BTreeSet<Key>,
    exchanges: BTreeSet<Key>,
    snapshots: BTreeMap<(String, Key, Option<u64>), Arc<Observation>>,
    /// Each listing's grid and last print, which a read of a price is stated from.
    grids: super::frame::Grids,
}

impl FollowState {
    fn observe(
        &mut self,
        stamp: Stamp,
        origin: &str,
        listing: &Agreement,
        book_seq: Option<u64>,
    ) -> Result<Arc<Observation>, String> {
        let key = (origin.to_owned(), scoped_key(listing.id()), book_seq);
        if let Some(existing) = self.snapshots.get(&key) {
            return Ok(Arc::clone(existing));
        }
        let folded = self.tracker.follower.folded();
        let mut obs = self.tracker.history.observe(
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

    fn handle_step(&mut self, applied: Applied) -> Result<u64, String> {
        let t = &applied.outcome.transition;
        let cut = t.cut;
        self.report.steps += 1;
        self.report.first_seq.get_or_insert(cut);
        self.report.last_seq = Some(cut);
        self.report.last_chain = Some(applied.chain);
        self.report.route_observations +=
            u64::try_from(applied.outcome.routes.len()).map_err(|_| "route count")?;
        if let Some(error) = &applied.outcome.decode_error {
            self.report.decode_errors += 1;
            super::replay::unreadable_declaration(cut, &error.channel, error)?;
        }
        self.grids.note(t);
        if cut <= self.report.trained_through {
            return Ok(cut);
        }
        self.snapshots.clear();
        let (frame_origin, frame_stream) = match &applied.receipt {
            Receipt::Frame {
                origin, stream_id, ..
            } => (Some(origin.as_str()), Some(*stream_id)),
            Receipt::GrantActivation { .. } => (Some(intake::execution::VERIFIER_ORIGIN), Some(0)),
            Receipt::Began { .. }
            | Receipt::OrderIntent
            | Receipt::OrderOutcome
            | Receipt::Forecast
            | Receipt::EconomicDecision
            | Receipt::StagedDecision { .. }
            | Receipt::RejectedDecision { .. }
            | Receipt::RetainedDecision
            | Receipt::Word
            | Receipt::Stopped { .. } => (None, None),
        };
        let mut declared = BTreeMap::<Key, &Agreement>::new();
        let mut books = BTreeMap::<(String, Key, u64), &Agreement>::new();
        let mut prints = BTreeMap::<(String, Key, u64), (&Agreement, f32)>::new();
        for ev in t.events() {
            match ev {
                Event::ListingDeclared { listing, .. } => {
                    declared.insert(scoped_key(listing.id()), listing);
                }
                Event::BookSnapshot {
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
                } => {
                    books.insert(
                        (origin.clone(), scoped_key(listing.id()), *stream_id),
                        listing,
                    );
                }
                Event::TradePrint {
                    origin,
                    listing,
                    price,
                    ..
                } => {
                    if let Some(stream) = frame_stream {
                        prints.insert(
                            (origin.clone(), scoped_key(listing.id()), stream),
                            (listing, value(price)?),
                        );
                    }
                }
                Event::AgreementTerms { .. }
                | Event::VenueTermDeclared(_)
                | Event::RfqSignal { .. }
                | Event::Determination { .. }
                | Event::SettlementFinalized { .. }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::LifecycleSignal { .. }
                | Event::ClockReading { .. }
                | Event::BalanceAttested { .. }
                | Event::CashPosting { .. }
                | Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::AccountSourceServed { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::PositionAttested { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::ForecastIssued { .. }
                | Event::Fill { .. }
                | Event::OrderState { .. }
                | Event::SourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::Maintenance { .. } => {}
            }
        }
        let mut queries = Vec::<Query>::new();
        for (key, listing) in declared {
            if !self.listing_seen.contains(&key)
                && self.tracker.view().payout_fix(listing).is_none()
            {
                let origin = frame_origin.ok_or("declaration without publisher")?;
                let obs = self.observe(t.stamp, origin, listing, None)?;
                if obs.payout_limit.is_some() || obs.settlement_scale.is_some() {
                    queries.push(Query {
                        observation: obs,
                        measure: Measure::Settlement,
                        horizon_ns: 0,
                        action: None,
                    });
                    self.listing_seen.insert(key);
                }
            }
        }
        for ((origin, id, stream), listing) in books {
            let live = self
                .tracker
                .follower.folded().market
                .book(&origin, listing)
                .is_some_and(|b| b.cut == cut && b.stream_id == stream)
                || self
                    .tracker
                    .follower.folded().market
                    .top(&origin, listing)
                    .is_some_and(|b| b.cut == cut && b.stream_id == stream);
            if !live {
                self.report.stale_book_updates += 1;
                continue;
            }
            let obs = self.observe(t.stamp, &origin, listing, Some(cut))?;
            if !self.fixing_seen.contains(&id)
                && self.tracker.view().payout_fix(listing).is_none()
                && (obs.payout_limit.is_some() || obs.settlement_scale.is_some())
            {
                queries.push(Query {
                    observation: Arc::clone(&obs),
                    measure: Measure::Settlement,
                    horizon_ns: 0,
                    action: None,
                });
                self.fixing_seen.insert(id.clone());
            }
            if obs.scale().is_some() {
                queries.push(Query {
                    observation: Arc::clone(&obs),
                    measure: Measure::Bid,
                    horizon_ns: 0,
                    action: None,
                });
                queries.push(Query {
                    observation: obs,
                    measure: Measure::Ask,
                    horizon_ns: 0,
                    action: None,
                });
            } else if self.exchanges.contains(&id) {
                *self
                    .report
                    .support_errors
                    .entry("exchange book empty before first observed quote".into())
                    .or_default() += 1;
            }
        }
        for ((origin, _, _), (listing, price)) in prints {
            let seq = self.tracker.follower.folded().market.book(&origin, listing).map(|b| b.cut);
            let mut obs = self.observe(t.stamp, &origin, listing, seq)?;
            Arc::make_mut(&mut obs).last_print = Some(price);
            if obs.scale().is_some() {
                queries.push(Query {
                    observation: obs,
                    measure: Measure::Print,
                    horizon_ns: 0,
                    action: None,
                });
            } else {
                *self
                    .report
                    .support_errors
                    .entry("zero-priced print without compiled or observed scale".into())
                    .or_default() += 1;
            }
        }
        if !queries.is_empty() {
            let estimates = self.trainer.predict(&queries)?;
            for (q, p) in queries.iter().zip(estimates) {
                self.report.predictions += 1;
                let o = &q.observation;
                let lineage: Vec<_> = o
                    .sources
                    .iter()
                    .map(|s| json!([scoped_key(s.version.source.id()), s.version.digest.bytes()]))
                    .collect();
                let body = json!({
                    "mean": p.mean,
                    "deviation": p.deviation,
                    "df": p.df,
                    "fill": p.fill,
                    "market": q.anchors(),
                    "horizon_ns": q.horizon_ns,
                });
                let row = json!({
                    "scope": [o.listing],
                    "kind": label(q),
                    "evidence": o.cut,
                    "book": o.book_seq,
                    "chain": applied.chain,
                    "writer": self.report.writer,
                    "trained_through": self.report.trained_through,
                    "weights_sha256": self.report.checkpoint_sha256,
                    "prior_sha256": self.report.prior_sha256,
                    "lineage": lineage,
                    "missing_sources": o.missing_sources,
                    "body": body,
                });
                let data = serde_json::to_vec(&row).map_err(|e| e.to_string())?;
                let len = u64::try_from(data.len()).map_err(|_| "oversized read")?;
                self.writer
                    .write_all(&len.to_le_bytes())
                    .and_then(|_| self.writer.write_all(&data))
                    .map_err(|e| e.to_string())?;
                self.report.issued_to_file += 1;
            }
            self.writer.flush().map_err(|e| e.to_string())?;
        }
        Ok(cut)
    }
}

pub(super) fn run(options: FollowOptions) -> Result<(), String> {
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
    let (trainer, checkpoint_sha256) =
        Trainer::resume(&options.reader, device, &options.checkpoint)?;
    let trained_through = trainer
        .lineage()
        .through
        .ok_or("checkpoint without training cut")?;
    if trainer.lineage().prior != prior_digest {
        return Err("checkpoint prior archive differs from requested --prior".into());
    }
    let learned = trainer.learned()?;
    let dfs = trainer.tail_df_base()?;
    let processor = Processor::load(&options.reader).map_err(|e| e.to_string())?;
    // The governing bodies the view retains by digest are read from the followed tape's blob store.
    let bodies = desk::tape_bodies(
        TapeReader::open(&options.tape)
            .map_err(|e| format!("open tape: {e}"))?
            .blob_store(),
    );
    let compiler = match &prior {
        Some(p) => Compiler::historical(Arc::clone(p)),
        None => Compiler::default(),
    }
    .with_bodies(Some(bodies));
    let tracker = BusTracker::attach(options.tape.clone(), &options.ring, learned.clone(), prior)?;
    let writer = BufWriter::new(create_file(&options.reads)?);
    let report = FollowReport {
        writer: tracker.writer(),
        trained_through,
        checkpoint_sha256,
        prior_sha256: prior_digest,
        learned_timescales_s: learned.rates.iter().map(|r| 1.0 / *r).collect(),
        learned_tail_df: dfs,
        ..FollowReport::default()
    };
    let mut state = FollowState {
        tracker,
        trainer,
        processor,
        compiler,
        writer,
        report,
        listing_seen: BTreeSet::new(),
        fixing_seen: BTreeSet::new(),
        exchanges: BTreeSet::new(),
        snapshots: BTreeMap::new(),
        grids: super::frame::Grids::default(),
    };

    // The follower sleeps on the ring's own wake word and is woken by each published step. It
    // ends where the run it follows ends, at the publisher's `Stopped` step, or at `--until`.
    loop {
        let Some(applied) = state.tracker.next_step(true)? else {
            continue;
        };
        let ended = matches!(applied.receipt, Receipt::Stopped { .. });
        let cut = state.handle_step(applied)?;
        if ended || options.until == Some(cut) {
            break;
        }
    }

    state.report.gaps = state.tracker.gaps;
    state.report.resyncs = state.tracker.resyncs;
    state.report.restarts = state.tracker.restarts.clone();
    state.writer.flush().map_err(|e| e.to_string())?;
    let file = create_file(&options.report)?;
    serde_json::to_writer_pretty(file, &state.report).map_err(|e| e.to_string())?;
    println!(
        "{}",
        serde_json::to_string(&state.report).map_err(|e| e.to_string())?
    );
    Ok(())
}
