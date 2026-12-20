//! Live Z* reads from the authenticated catalog and custody join.
//! Advance the market decoder in tape order through the proved frontier.
//! The same causal history consumes live and repaired receipts exactly once.

use super::{
    joint,
    observed::{self, Emitted},
    sample::Sampler,
    score::label,
    PriorOptions, SampleOptions,
};
use desk::outcome::forecast::{self, Model, Publication};
use exact::name::Scoped;
use exact::name::Agreement;
use intake::{
    bus::{join::{Follower, Replica, Rows}, Applied, Followed, Receipt},
    Fold as Intake, Plane,
};
use latent::world::{
    device, value, History, Learned, Measure, Observation, OrderBookSnapshot, OrderContext,
    Processor, Query, Trainer,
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
    record::{Envelope, Record},
    store::TapeReader,
};
use view::{encoding::Encoded, scoped_key, Event, Key, Stamp, View};
use sha2::{Digest, Sha256};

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
    pub horizons: Vec<u64>,
    /// Persistent Format-2 text-reading cache directory (avoids redundant CPU DeBERTa passes across restarts).
    pub readings: Option<PathBuf>,
    /// Optional governing-text blob store override (defaults to `<tape>/blobs`).
    pub blobs: Option<PathBuf>,
    /// Whether to emit scalar `Bid`/`Ask`/`Print`/`Settlement` rows alongside `whole_paid` joint laws.
    pub scalars: bool,
    /// When true, wait until split-bus catch-up (`repair`) completes before issuing live forecasts.
    pub live_only: bool,
    /// Optional hourly counterfactual sampling budget (`--budget` / `--windows` / `--declared-one-in`).
    /// When set, `follow` switches `observed::Fold` to `Fold::on_request` + `Sampler` so live
    /// counterfactual issuance stays bounded on batch CPU cores at 29k+ receipts/s.
    pub sample: Option<SampleOptions>,
}

fn parse_bool_flag(raw: Option<String>, default: bool, name: &str) -> Result<bool, String> {
    match raw.as_deref() {
        None => Ok(default),
        Some("true") => Ok(true),
        Some("false") => Ok(false),
        Some(_) => Err(format!("invalid {name} (expected true or false)")),
    }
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
        let horizons = super::horizons(&mut fields)?;
        let device = match fields.remove("--device") {
            Some(x) => x,
            None => "flex".into(),
        };
        let until = fields
            .remove("--until")
            .map(|s| s.parse::<u64>().map_err(|_| "invalid --until"))
            .transpose()?;
        let readings = fields.remove("--readings").map(PathBuf::from);
        let blobs = fields.remove("--blobs").map(PathBuf::from);
        let scalars = parse_bool_flag(fields.remove("--scalars"), true, "--scalars")?;
        let live_only = parse_bool_flag(fields.remove("--live-only"), false, "--live-only")?;
        let optional = |m: &mut BTreeMap<String, String>, key: &str, default: &str| match m.remove(key) {
            Some(x) => x,
            None => default.into(),
        };
        let sample = match fields.remove("--budget") {
            Some(budget) => Some(SampleOptions {
                budget: budget.parse().map_err(|_| "invalid --budget")?,
                windows: optional(&mut fields, "--windows", "8")
                    .parse()
                    .map_err(|_| "invalid --windows")?,
                declared_one_in: optional(&mut fields, "--declared-one-in", "64")
                    .parse()
                    .map_err(|_| "invalid --declared-one-in")?,
            }),
            None => None,
        };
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
            horizons,
            readings,
            blobs,
            scalars,
            live_only,
            sample,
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
    pub model_invalidated_at: Option<u64>,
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
    pub joint_orders: joint::Scores,
    pub horizons: Vec<u64>,
    pub support_errors: BTreeMap<String, u64>,
    pub learned_timescales_s: Vec<f32>,
    pub learned_tail_df: Vec<f32>,
    /// Each split journal repair with its two exclusive predecessors.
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

/// An interval repaired from the same two linked histories as decide.
/// Every receipt in the interval is still observed and scored in order.
#[derive(Clone, Debug, Serialize)]
pub(super) struct Restart {
    pub from: u64,
    pub through: u64,
    pub catalog: u64,
    pub custody: u64,
}

struct Repair {
    replica: Replica,
    source: desk::history::Joined,
    pending: Option<Rows>,
    through: u64,
    _anchors: Vec<intake::ops::ReadAnchor>,
}

/// Only a receipt's original market frame can supply the event-level
/// deltas that trained History. A newer cell (even a complete ladder)
/// cannot stand in for that frame. Keep one undecided tape receipt while
/// either ring catches up. The decoder keeps no second copy of the books.
pub(super) struct BusTracker {
    tape: PathBuf,
    reader: TapeReader,
    pending: Option<Envelope>,
    decoder: Intake,
    follower: Follower,
    repair: Option<Box<Repair>>,
    history: History,
    pub(super) market_chain: [u8; 32],
    current: bool,
    pub gaps: u64,
    pub resyncs: u64,
    pub restarts: Vec<Restart>,
}

impl BusTracker {
    #[cfg(test)]
    pub(super) fn attach(
        tape: PathBuf,
        ring: &Path,
        learned: Learned,
        prior: Option<Arc<Prior>>,
    ) -> Result<Self, String> {
        Self::attach_with_blobs(tape, ring, learned, prior, None)
    }

    pub(super) fn attach_with_blobs(
        tape: PathBuf,
        ring: &Path,
        learned: Learned,
        prior: Option<Arc<Prior>>,
        blobs_override: Option<&Path>,
    ) -> Result<Self, String> {
        let reader = TapeReader::open(&tape).map_err(|e| format!("open tape: {e}"))?;
        let blobs = match blobs_override {
            Some(dir) => tape::blob::BlobStore::new(dir.to_path_buf()),
            None => reader.blob_store(),
        };
        let loader = blobs.clone();
        let mut history = History::with_blobs(
            learned,
            move |digest| loader.get_verified(digest).map_err(|e| e.to_string()),
            prior,
        )?;
        history.set_tape(desk::source_epoch(&tape)?);
        history.register_series_descriptors(super::series_descriptors());
        let mut decoder = Intake::with_blob_store(blobs.clone()).for_plane(Plane::Market);
        decoder.folded_mut().market = view::Market::apart();
        let follower = Follower::attach(ring, Replica::new(blobs))
            .map_err(|e| format!("split ring: {e}"))?;
        let mut tracker = Self {
            tape, reader, pending: None, decoder, follower, repair: None, history,
            market_chain: [0; 32], current: true, gaps: 0, resyncs: 0, restarts: Vec::new(),
        };
        if tracker.follower.resumes_at() != 0 {
            tracker.recover()?;
        }
        Ok(tracker)
    }

    fn recover(&mut self) -> Result<(), String> {
        let through = self.follower.resumes_at();
        let from = self.history.next();
        if through <= from {
            return Err(format!("nonadvancing split repair {from}..{through}"));
        }
        let heads = self.follower.heads();
        let anchors = desk::history::hold(&self.tape, &heads).map_err(|e| e.to_string())?;
        self.repair = Some(Box::new(Repair {
            replica: self.follower.take_replica(),
            source: desk::history::Joined::new(&self.tape, heads, through),
            pending: None,
            through,
            _anchors: anchors,
        }));
        self.restarts.push(Restart {
            from, through, catalog: heads.catalog.next, custody: heads.custody.next,
        });
        Ok(())
    }

    pub(super) fn folded(&self) -> &view::Folded {
        match &self.repair {
            Some(repair) => repair.replica.folded(),
            None => self.follower.folded(),
        }
    }

    pub(super) fn view(&self) -> &View {
        &self.folded().view
    }

    pub(super) fn writer(&self) -> u64 {
        self.follower.writer()
    }

    #[cfg(test)]
    pub(super) fn history_next(&self) -> u64 {
        self.history.next()
    }

    /// Poll only through the single receipt History is ready to see.
    /// Level proves a market-only receipt only with both coverage fences.
    fn publication(&mut self, cut: u64) -> Result<Followed, String> {
        loop {
            if let Some(repair) = &mut self.repair {
                if repair.pending.is_none() {
                    repair.pending = repair.source.next_rows(|| Ok(()))?;
                }
                if let Some(rows) = &repair.pending {
                    let at = rows.at().map_err(|e| e.to_string())?;
                    if at < cut {
                        return Err(format!("late publication at {at} before {cut}"));
                    }
                    if at == cut {
                        let applied = repair.replica.apply(rows).map_err(|e| e.to_string())?;
                        repair.pending = None;
                        return Ok(Followed::Step(Box::new(applied)));
                    }
                }
                return Ok(Followed::Level);
            }
            match self.follower.poll_through(cut + 1).map_err(|e| format!("split ring: {e:?}"))? {
                Followed::Gap { .. } => {
                    self.gaps += 1;
                    self.recover()?;
                }
                other @ (Followed::Step(_) | Followed::Level) => return Ok(other),
            }
        }
    }

    fn poll(&mut self) -> Result<Option<Applied>, String> {
        let cut = self.history.next();
        if self.pending.is_none() {
            self.pending = self.reader.read_next().map_err(|e| format!("tape at {cut}: {e}"))?;
            let Some(env) = &self.pending else { return Ok(None) };
            if env.seq.0 != cut {
                return Err(format!("missing market receipt {cut}, tape resumed at {}", env.seq.0));
            }
        }
        let exact = match self.publication(cut)? {
            Followed::Step(applied) => Some(*applied),
            Followed::Level if self.repair.is_some() || self.follower.covered() > cut => None,
            Followed::Level => return Ok(None),
            Followed::Gap { .. } => return Err("unrepaired split gap".into()),
        };
        let env = self.pending.take().ok_or("missing market frame")?;
        let receipt = Receipt::of(&env.record);
        let stamp = Stamp { monotonic_ns: env.stamp.monotonic_ns, wall_ns: env.stamp.wall_ns };
        if exact.as_ref().is_some_and(|a| a.outcome.cut != cut || a.outcome.stamp != stamp || a.receipt != receipt) {
            return Err(format!("publication disagrees with receipt {cut}"));
        }
        // The market session also sees shared declarations, stream controls
        // and writer boundaries. Private order records belong to custody alone.
        let sparse = exact.is_none();
        let market_frame = if sparse {
            let Record::Frame { origin, channel, payload, direction, .. } = &env.record else {
                return Err(format!("missing exact control at {cut}"));
            };
            let bindings = self.decoder.codecs();
            let place = match direction {
                tape::record::Direction::In => bindings.plane(origin, channel, payload),
                tape::record::Direction::Out => bindings.sent_plane(origin, channel, payload),
            }.map_err(|e| format!("unplaced sparse receipt {cut}: {e:?}"))?;
            if !place.has(Plane::Market) || place.has(Plane::Custody) || place.has(Plane::Catalog) {
                return Err(format!("missing exact publication at {cut}"));
            }
            true
        } else {
            matches!(env.record, Record::Frame { .. } | Record::Began { .. } | Record::Stopped { .. })
                && self.decoder.reads(&env)
        };
        let decoded = if market_frame {
            Some(self.decoder.take(&env))
        } else {
            None
        };
        let (mut applied, supplement) = project(exact, decoded, receipt, cut, stamp)?;
        if let Some(repair) = &mut self.repair {
            repair.replica.apply_market(&supplement, repair.through).map_err(|e| e.to_string())?;
            applied.chain = repair.replica.heads().chain();
            if cut + 1 == repair.through {
                let repair = self.repair.take().ok_or("missing split repair")?;
                self.follower.resume(repair.replica, repair.through)
                    .map_err(|e| format!("split rejoin: {e:?}"))?;
                self.resyncs += 1;
            }
        } else {
            self.follower.apply_market(&supplement).map_err(|e| e.to_string())?;
            applied.chain = self.follower.heads().chain();
        }
        let mut bytes = Vec::new();
        if sparse {
            applied.outcome.transition.encode(&mut bytes);
        } else {
            supplement.encode(&mut bytes);
        }
        self.market_chain = Sha256::new().chain_update(self.market_chain)
            .chain_update(applied.chain).chain_update(bytes).finalize().into();
        if let Receipt::Began { run_id, .. } = applied.receipt {
            self.current = run_id == self.writer();
        }
        if matches!(applied.receipt, Receipt::Began { .. } | Receipt::Stopped { .. }) {
            self.history.reset(cut)?;
        }
        let folded = match &self.repair {
            Some(repair) => repair.replica.folded(),
            None => self.follower.folded(),
        };
        self.history.advance(folded, &applied.outcome.transition)?;
        record_prints(&mut self.history, &applied.outcome.transition)?;
        Ok(Some(applied))
    }

    pub(super) fn next_step(&mut self, wait: bool) -> Result<Option<Applied>, String> {
        loop {
            match self.poll()? {
                None if wait => std::thread::yield_now(),
                step => return Ok(step),
            }
        }
    }
}

/// Restore just the events omitted by the exact publication. Shared
/// events retain their position relative to books on mixed frames.
fn project(
    exact: Option<Applied>,
    decoded: Option<intake::FoldOutcome>,
    receipt: Receipt,
    cut: u64,
    stamp: Stamp,
) -> Result<(Applied, view::Transition), String> {
    let mut supplement = view::Transition { cut, stamp, ops: Vec::new() };
    let Some(mut applied) = exact else {
        let outcome = decoded.ok_or_else(|| format!("receipt {cut} absent from every plane"))?;
        // The model learned from every raw market event, including each
        // restatement of a listing's lifecycle. Only the separately
        // sequenced catalog receipt may change the authoritative terms.
        supplement.ops.extend(outcome.transition.ops.iter().filter(|op| op.is_market() || matches!(op,
            view::Op::Advance | view::Op::Apply { event: Event::StreamTick { .. }, .. })).cloned());
        return Ok((Applied { receipt, outcome, chain: [0; 32] }, supplement));
    };
    if let Some(decoded) = decoded {
        if decoded.decode_error != applied.outcome.decode_error {
            return Err(format!("inconsistent market decode at {cut}"));
        }
        let exact_ops = &mut applied.outcome.transition.ops;
        let mut cursor = 0;
        for op in decoded.transition.ops {
            if op.is_market() {
                supplement.ops.push(op.clone());
                exact_ops.insert(cursor, op);
                cursor += 1;
            } else if let Some(i) = exact_ops[cursor..].iter().position(|other| *other == op) {
                cursor += i + 1;
            }
        }
    }
    Ok((applied, supplement))
}

struct FollowState {
    finals: forecast::Finals,
    live_tape: [u8; 32],
    tracker: BusTracker,
    trainer: Trainer,
    model: Model,
    panel: observed::Fold,
    sampler: Option<Sampler>,
    table: observed::Table,
    joint: joint::Panel,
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
    scalars: bool,
    live_only: bool,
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
        let folded = match &self.tracker.repair {
            Some(repair) => repair.replica.folded(),
            None => self.tracker.follower.folded(),
        };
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

    fn absorb_items(
        &mut self,
        items: Vec<Emitted>,
        t: &view::Transition,
        serving: bool,
    ) -> Result<(), String> {
        let publish = |writer: &mut BufWriter<File>, report: &mut FollowReport, row: &Publication| {
            forecast::append(writer, row)?;
            report.issued_to_file += 1;
            report.predictions += u64::from(matches!(row, Publication::Issue(_)));
            Ok(())
        };
        for item in items {
            self.table.observe(&item);
            match item {
                Emitted::Action(action, baseline) => {
                    if !serving {
                        continue;
                    }
                    if !self.scalars && self.exchanges.contains(&action.listing) {
                        continue;
                    }
                    let listing = Agreement::of(Scoped::of(&action.listing.0, &action.listing.1));
                    if self.tracker.view().payout_fix(&listing).is_some() {
                        continue;
                    }
                    let observation =
                        self.observe(t.stamp, &action.origin, &listing, Some(action.book_seq))?;
                    if baseline.bid.as_ref().map(value).transpose()? != observation.bid
                        || baseline.ask.as_ref().map(value).transpose()? != observation.ask
                    {
                        return Err("action baseline changed".into());
                    }
                    let folded_now = self.tracker.folded();
                    let (bids, asks, is_full) = if let Some(b) = folded_now
                        .market
                        .book(&action.origin, &listing)
                        .filter(|b| b.cut == action.book_seq)
                    {
                        (Some(&b.bids), Some(&b.asks), true)
                    } else if let Some(top) = folded_now
                        .market
                        .top(&action.origin, &listing)
                        .filter(|t| t.cut == action.book_seq)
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
                            tick_step: self.tracker.history.tick_step_f64(&listing),
                            recent_flow_rate: self.tracker.history.recent_flow_rate(&listing),
                        },
                    );
                    self.joint.register(
                        joint::AtIssue {
                            action: &action,
                            observation: &observation,
                            baseline: &baseline,
                            table: &self.table,
                            model: Some((&self.trainer, self.model.clone())),
                            // The split heads alone do not identify intervening market frames.
                            chain: self.tracker.market_chain,
                            training: false,
                            context: Some(order_ctx),
                            ex_ante_tte_ns: self
                                .tracker
                                .history
                                .ex_ante_tte_ns(&listing, t.stamp.wall_ns),
                        },
                        |row| publish(&mut self.writer, &mut self.report, row),
                    )?;
                }
                Emitted::Label(label) => {
                    if !label.change {
                        let examples = self.joint.observe(&label, |row| {
                            publish(&mut self.writer, &mut self.report, row)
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

    // Use the same order interventions, execution evidence and settlement
    // notices as training. Past observations update the panel and counts
    // without issuing a prediction for a receipt the weights already saw.
    fn orders(&mut self, t: &view::Transition, serving: bool) -> Result<(), String> {
        let before = self.report.issued_to_file;
        let stepped = self.panel.step(self.tracker.folded(), t)?;
        self.absorb_items(stepped, t, serving)?;
        if let Some(sampler) = &mut self.sampler {
            if !serving {
                sampler.observe_books(t);
            } else {
                let folded = self.tracker.folded();
                let panel = &mut self.panel;
                let mut resolver = folded.view.listing_resolver();
                let draws = sampler.step(t, &mut |origin, listing| {
                    panel.labelable_with(folded, &mut resolver, origin, listing)
                })?;
                for draw in draws {
                    let issued = self.panel.request(
                        self.tracker.folded(),
                        t,
                        &draw.origin,
                        &draw.listing,
                        &[draw.horizon],
                        draw.one_in,
                    );
                    match issued {
                        Ok(rows) => self.absorb_items(rows, t, serving)?,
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
        if self.report.issued_to_file != before {
            self.writer.flush().map_err(|e| e.to_string())?;
        }
        Ok(())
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
            .is_none_or(|trained| trained == self.live_tape);
        for (claim, first) in self.finals.advance(self.tracker.view(), t) {
            if same_tape
                && self.report.model_invalidated_at.is_none()
                && first <= self.model.trained_through
                && self.model.trained_through < cut
            {
                forecast::append(
                    &mut self.writer,
                    &Publication::Invalidate {
                        evidence: cut,
                        model: self.model.clone(),
                        claim,
                        first,
                    },
                )?;
                self.writer.flush().map_err(|e| e.to_string())?;
                self.report.issued_to_file += 1;
                self.report.model_invalidated_at = Some(cut);
            }
        }
        let prospective = if same_tape {
            cut > self.report.trained_through
        } else {
            self.model
                .max_maturity_wall_ns
                .is_some_and(|max_wall| t.stamp.wall_ns > max_wall)
        };
        let caught_up = !self.live_only || self.tracker.repair.is_none();
        let serving = self.tracker.current
            && prospective
            && caught_up
            && self.report.model_invalidated_at.is_none();
        self.panel.routes_mut().observe(&applied.receipt, &applied.outcome)?;
        if matches!(applied.receipt, Receipt::Began { .. } | Receipt::Stopped { .. }) {
            let interrupted = self.panel.interrupt(cut);
            if !interrupted.is_empty() {
                let before = self.report.issued_to_file;
                self.absorb_items(interrupted, t, false)?;
                if self.report.issued_to_file != before {
                    self.writer.flush().map_err(|e| e.to_string())?;
                }
            }
            if let Some(sampler) = &mut self.sampler {
                sampler.interrupt(cut);
            }
        }
        self.orders(t, serving)?;
        if !serving || !self.scalars {
            return Ok(cut);
        }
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
                .folded().market
                .book(&origin, listing)
                .is_some_and(|b| b.cut == cut && b.stream_id == stream)
                || self
                    .tracker
                    .folded().market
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
            let seq = self.tracker.folded().market.book(&origin, listing).map(|b| b.cut);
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
                    "market_chain": self.tracker.market_chain,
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
    let (mut trainer, checkpoint_sha256) =
        Trainer::resume(&options.reader, device, &options.checkpoint)?;
    if let Some(dir) = &options.readings {
        trainer.keep_readings(dir);
    }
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
    let blobs = match &options.blobs {
        Some(dir) => tape::blob::BlobStore::new(dir.clone()),
        None => TapeReader::open(&options.tape)
            .map_err(|e| format!("open tape: {e}"))?
            .blob_store(),
    };
    let bodies = desk::tape_bodies(blobs);
    let mut panel = match options.sample {
        Some(_) => observed::Fold::on_request(
            options.horizons.clone(),
            observed::latency::Routes::default(),
        )?,
        None => observed::Fold::new(
            options.horizons.clone(),
            observed::latency::Routes::default(),
        )?,
    }
    .fills_alone()
    .with_bodies(Arc::clone(&bodies));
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
    if let Some(prior) = &prior {
        panel.use_prior(Arc::clone(prior));
    }
    let live_tape = desk::source_epoch(&options.tape)?;
    let model = Model {
        tape: match trainer.lineage().trained_tape {
            Some(t) => t,
            None => live_tape,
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
    let tracker = BusTracker::attach_with_blobs(
        options.tape.clone(),
        &options.ring,
        learned.clone(),
        prior,
        options.blobs.as_deref(),
    )?;
    let writer = BufWriter::new(create_file(&options.reads)?);
    let report = FollowReport {
        writer: tracker.writer(),
        horizons: options.horizons,
        trained_through,
        checkpoint_sha256,
        prior_sha256: prior_digest,
        learned_timescales_s: learned.rates.iter().map(|r| 1.0 / *r).collect(),
        learned_tail_df: dfs,
        ..FollowReport::default()
    };
    let mut state = FollowState {
        finals: forecast::Finals::default(),
        live_tape,
        tracker,
        trainer,
        model,
        panel,
        sampler,
        table: observed::Table::default(),
        joint: joint::Panel::default(),
        processor,
        compiler,
        writer,
        report,
        listing_seen: BTreeSet::new(),
        fixing_seen: BTreeSet::new(),
        exchanges: BTreeSet::new(),
        snapshots: BTreeMap::new(),
        grids: super::frame::Grids::default(),
        scalars: options.scalars,
        live_only: options.live_only,
    };

    // A previous run on the same recording cannot stop this writer.
    loop {
        let Some(applied) = state.tracker.next_step(true)? else {
            continue;
        };
        let ended = state.tracker.current && matches!(applied.receipt, Receipt::Stopped { .. });
        let cut = state.handle_step(applied)?;
        if ended || options.until == Some(cut) {
            break;
        }
    }

    state.report.joint_orders = state.joint.scores;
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
