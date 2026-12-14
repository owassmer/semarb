//! Live single-decode bus follower for $Z^*$.
//!
//! Follows `capture`'s shared-memory ring through [`intake::bus::Follower`], maintains exact
//! causal [`History`] parity with offline replay, recovers deterministically from ring gaps by
//! rebuilding [`Replica`] and [`History`] from the underlying tape before resuming, and emits
//! sequenced typed reads bound to the publisher's chain digest. Holds zero credentials, zero
//! order channels, and zero private account predictors.

use super::{score::label, PriorOptions};
use exact::name::Agreement;
use intake::{
    bus::{Applied, Followed, Follower, Receipt, Replica},
    Fold as Intake,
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
use tape::{record::Record, store::TapeReader};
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

/// Deterministically rebuild a [`Replica`] and causal [`History`] from `tape` strictly before
/// `target_cut`. Never bridges path-dependent filters across session boundaries or pruned holes.
pub(super) fn rebuild_through(
    tape: &Path,
    target_cut: u64,
    learned: Learned,
    prior: Option<Arc<Prior>>,
) -> Result<(Replica, History), String> {
    let mut reader = TapeReader::open(tape).map_err(|e| format!("open tape: {e}"))?;
    let blobs = reader.blob_store();
    let loader_blobs = blobs.clone();
    let mut history = History::with_blobs(
        learned,
        move |digest| loader_blobs.get_verified(digest).map_err(|e| e.to_string()),
        prior,
    )?;
    if target_cut == 0 {
        return Ok((Replica::new(Some(blobs)), history));
    }
    let mut fold = Intake::with_blob_store(blobs.clone());
    let mut reached_target = false;
    while let Some(env) = reader.read_next().map_err(|e| format!("read tape: {e}"))? {
        let seq = env.seq.0;
        if seq >= target_cut {
            reached_target = true;
            break;
        }
        if matches!(env.record, Record::Began { .. } | Record::Stopped { .. })
            || seq > history.next()
        {
            history.reset(seq)?;
        }
        let outcome = fold.take(&env);
        history.advance(fold.folded(), &outcome.transition)?;
        record_prints(&mut history, &outcome.transition)?;
    }
    if !reached_target && fold.view().cut_u64() < target_cut {
        return Err(format!(
            "tape cut {} precedes bus resume cut {target_cut}",
            fold.view().cut_u64()
        ));
    }
    if history.next() != target_cut {
        history.reset(target_cut)?;
    }
    let folded = std::mem::take(fold.folded_mut());
    Ok((Replica::of(folded, Some(blobs), target_cut), history))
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
        let mut resyncs = 0u64;
        let start = follower.resumes_at();
        let history = if start > 0 {
            let (replica, rebuilt) = rebuild_through(&tape, start, learned.clone(), prior.clone())?;
            follower.resume(replica);
            resyncs += 1;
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
    /// On [`Followed::Gap`] the [`Replica`] and [`History`] are rebuilt up to `resumes_at()` and
    /// `Ok(None)` is returned: no read is issued from a state that missed steps.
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
                let (replica, rebuilt) = rebuild_through(
                    &self.tape,
                    target,
                    self.learned.clone(),
                    self.prior.clone(),
                )?;
                self.follower.resume(replica);
                self.history = rebuilt;
                self.resyncs += 1;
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
            Receipt::Began { .. }
            | Receipt::OrderIntent
            | Receipt::OrderOutcome
            | Receipt::Forecast
            | Receipt::EconomicDecision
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
    let compiler = match &prior {
        Some(p) => Compiler::historical(Arc::clone(p)),
        None => Compiler::default(),
    };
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
    state.writer.flush().map_err(|e| e.to_string())?;
    let file = create_file(&options.report)?;
    serde_json::to_writer_pretty(file, &state.report).map_err(|e| e.to_string())?;
    println!(
        "{}",
        serde_json::to_string(&state.report).map_err(|e| e.to_string())?
    );
    Ok(())
}
