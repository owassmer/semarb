//! Single canonical `View` fold (`applier`) for ONE-`View` live capture and in-process execution.
//!
//! Replaces the retired dual-plane `Plane::Catalog` + `Plane::Custody` + `/dev/shm` ring + `ops/`
//! split-plane pipeline with **ONE** [`intake::Fold`] holding **ONE** canonical [`view::Folded`]
//! (`View` + `Market` together in memory). Feeds `GuardBook`, `ContingentBook`, `PoolWatch`,
//! `DemandFeed`, `Ledger` order-admission closures, and an in-process [`StepConsumer`] (used by
//! `rust/runtime` to run `DirectSystemOne`, `Z*`, and `desk::Engine` directly on the exact same
//! `Folded` with `withheld == 0` and zero duplicate `View` copies).

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc;
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::{self, JoinHandle};

use intake::guards::{GuardBook, GuardBreach};
use intake::{Fold, FoldOutcome};
use tape::clock;
use tape::live::{Nudge, Taken, Tap};
use tape::record::{encode_envelope, Direction, Envelope, Record, Seq};
use tape::sha256::Sha256;
use tape::store::{TapeReader, TapeWriter};

use crate::latency::{LatencyRegistry, LatencySeries};
use crate::orders::LocalOrderSender;
use crate::StopSignal;

/// The series this fold measures on every live receipt: from the stamp its reader put on it to
/// the moment the one state held it.
pub const STAMP_TO_VIEW: &str = "stamp_to_view";

// classified(measured_machine): bounded in-memory live tap window before spilling to sequential disk read
pub const TAP_WINDOW: usize = 65_536;

// classified(measured_machine): maximum trailing receipts folded on stop before exiting cleanly
const STOP_DRAIN_LIMIT: u64 = 65_536;

struct Lag {
    metric: &'static str,
    registry: Arc<LatencyRegistry>,
    series: BTreeMap<String, Arc<LatencySeries>>,
}

impl Lag {
    fn record(&mut self, env: &Envelope) {
        let origin = match &env.record {
            Record::Frame { origin, .. }
            | Record::OrderIntent { origin, .. }
            | Record::OrderOutcome { origin, .. } => origin.as_str(),
            Record::Began { .. }
            | Record::Forecast { .. }
            | Record::EconomicDecision { .. }
            | Record::Word { .. }
            | Record::Stopped { .. } => "capture",
        };
        let Some(ns) = clock::now()
            .monotonic_ns
            .checked_sub(env.stamp.monotonic_ns)
        else {
            return;
        };
        if !self.series.contains_key(origin) {
            self.series.insert(
                origin.to_owned(),
                self.registry.series(origin, self.metric),
            );
        }
        if let Some(series) = self.series.get(origin) {
            series.record_ns(ns);
        }
    }
}

/// The fold ended before reaching the requested cut.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ended;

impl std::fmt::Display for Ended {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("the world-state fold ended")
    }
}

impl std::error::Error for Ended {}

/// Terminal parent IOC notification delivered from the canonical fold to the order boundary
/// so pre-authorized contingent child hedges can scale and dispatch in microseconds.
#[derive(Clone)]
pub struct ParentNotification {
    pub origin: String,
    pub client_order_id: String,
    pub outcome: view::ParentFillOutcome,
    pub cut: u64,
}

struct ContingentState {
    watched: BTreeMap<(String, String), Option<String>>,
    tx: mpsc::Sender<ParentNotification>,
    wake: Option<Box<dyn Fn() + Send>>,
}

/// Lock-free-fast-path watcher for parent IOC orders that have contingent child hedges
/// parked in `capture::orders`. Costs one `Acquire` load when no sequential basket is live.
pub struct ContingentBook {
    active: AtomicBool,
    dirty: AtomicBool,
    inner: Mutex<ContingentState>,
}

impl ContingentBook {
    pub fn new() -> (Arc<Self>, mpsc::Receiver<ParentNotification>) {
        let (tx, rx) = mpsc::channel();
        (
            Arc::new(Self {
                active: AtomicBool::new(false),
                dirty: AtomicBool::new(false),
                inner: Mutex::new(ContingentState {
                    watched: BTreeMap::new(),
                    tx,
                    wake: None,
                }),
            }),
            rx,
        )
    }

    pub fn set_wake(&self, wake: Box<dyn Fn() + Send>) {
        self.inner.lock().expect("contingent book poisoned").wake = Some(wake);
    }

    pub fn watch(&self, origin: String, account: Option<String>, client_order_id: String) {
        let mut state = self.inner.lock().expect("contingent book poisoned");
        state.watched.insert((origin, client_order_id), account);
        self.active.store(true, Ordering::Release);
    }

    pub fn unwatch(&self, origin: &str, client_order_id: &str) {
        let mut state = self.inner.lock().expect("contingent book poisoned");
        state
            .watched
            .remove(&(origin.to_owned(), client_order_id.to_owned()));
        self.active
            .store(!state.watched.is_empty(), Ordering::Release);
    }

    /// Mark watched parents for evaluation after custody slot reconciliation finishes.
    pub fn note_delta(&self, delta: &view::Transition) {
        if !self.active.load(Ordering::Acquire) {
            return;
        }
        let touches_order = delta.ops.iter().any(|op| {
            matches!(
                op,
                view::Op::Apply {
                    event: view::Event::Fill { .. }
                        | view::Event::OrderState { .. }
                        | view::Event::OrderDispatched { .. },
                    ..
                }
            )
        });
        if touches_order {
            self.dirty.store(true, Ordering::Release);
        }
    }

    /// Evaluate watched parents once slot reconciliation finishes, then wake the order boundary.
    pub fn flush(&self, view: &view::View) {
        if !self.dirty.swap(false, Ordering::AcqRel) {
            return;
        }
        if !self.active.load(Ordering::Acquire) {
            return;
        }
        let mut state = self.inner.lock().expect("contingent book poisoned");
        if state.watched.is_empty() {
            self.active.store(false, Ordering::Release);
            return;
        }
        let mut resolved = Vec::new();
        for ((origin, client_order_id), account) in &state.watched {
            if let Some(outcome) =
                view.confirmed_parent_outcome(origin, account.as_deref(), client_order_id)
            {
                resolved.push(((origin.clone(), client_order_id.clone()), outcome));
            }
        }
        if resolved.is_empty() {
            return;
        }
        let cut = view.cut_u64();
        for ((origin, client_order_id), outcome) in resolved {
            state
                .watched
                .remove(&(origin.clone(), client_order_id.clone()));
            let _ = state.tx.send(ParentNotification {
                origin,
                client_order_id,
                outcome,
                cut,
            });
        }
        self.active
            .store(!state.watched.is_empty(), Ordering::Release);
        if let Some(wake) = state.wake.as_ref() {
            wake();
        }
    }
}

/// The receipts of the current run that a decoder refused: for each origin, the first one.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Undecoded(BTreeMap<String, Refused>);

/// One refused receipt: where it is on the tape, its channel, and the decoder's reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Refused {
    pub seq: Seq,
    pub channel: String,
    pub reason: String,
}

impl Undecoded {
    /// Take one receipt and what the fold's decoder said of it.
    pub fn note(&mut self, env: &Envelope, refused: Option<&codec::DecodeError>) {
        if matches!(env.record, Record::Began { .. }) {
            self.0.clear();
        }
        if let Some(refused) = refused {
            let origin = match &env.record {
                Record::Frame { origin, .. } => origin,
                Record::Began { .. }
                | Record::Stopped { .. }
                | Record::OrderIntent { .. }
                | Record::OrderOutcome { .. }
                | Record::Word { .. }
                | Record::Forecast { .. }
                | Record::EconomicDecision { .. } => &refused.origin,
            };
            self.0.entry(origin.clone()).or_insert_with(|| Refused {
                seq: env.seq,
                channel: refused.channel.clone(),
                reason: refused.detail.clone(),
            });
        }
    }

    /// The first receipt of `origin` refused in the current run, if there has been one.
    pub fn of(&self, origin: &str) -> Option<&Refused> {
        self.0.get(origin)
    }
}

enum Run {
    View(Box<dyn FnOnce(&view::View) + Send>),
    Folded(Box<dyn FnOnce(&view::Folded) + Send>),
}

struct Read {
    through: u64,
    run: Run,
}

/// A read that has been asked for and not yet waited on.
pub struct Asked<R> {
    answer: mpsc::Receiver<R>,
}

impl<R> Asked<R> {
    /// What the read returned, waiting until the fold has reached its cut and run it.
    pub fn wait(self) -> Result<R, Ended> {
        self.answer.recv().map_err(|mpsc::RecvError| Ended)
    }
}

/// Handle to the ONE canonical `View` fold, for the order boundary and in-process readers.
#[derive(Clone)]
pub struct Ledger {
    pub(crate) demand: Arc<OnceLock<crate::feeds::DemandFeed>>,
    reads: mpsc::Sender<Read>,
    nudge: Nudge,
    writer: Arc<TapeWriter>,
    undecoded: Arc<Mutex<Undecoded>>,
    guards: Arc<GuardBook>,
    breaches: Arc<Mutex<Option<mpsc::Receiver<GuardBreach>>>>,
    contingent: Arc<ContingentBook>,
    parent_outcomes: Arc<Mutex<Option<mpsc::Receiver<ParentNotification>>>>,
    branches: Arc<crate::grants::BranchReactor>,
    pub(crate) local_orders: Arc<OnceLock<LocalOrderSender>>,
}

impl Ledger {
    pub fn guards(&self) -> &Arc<GuardBook> {
        &self.guards
    }

    pub fn branches(&self) -> &Arc<crate::grants::BranchReactor> {
        &self.branches
    }

    pub fn attach_local_orders(&self, sender: LocalOrderSender) {
        let _ = self.local_orders.set(sender);
    }

    pub fn take_guard_breaches(&self) -> Option<mpsc::Receiver<GuardBreach>> {
        self.breaches.lock().expect("guard breaches poisoned").take()
    }

    pub fn contingent(&self) -> &Arc<ContingentBook> {
        &self.contingent
    }

    pub fn take_parent_outcomes(&self) -> Option<mpsc::Receiver<ParentNotification>> {
        self.parent_outcomes
            .lock()
            .expect("parent outcomes poisoned")
            .take()
    }

    pub fn ask<R: Send + 'static>(
        &self,
        through: Seq,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<Asked<R>, Ended> {
        let (reply, answer) = mpsc::sync_channel(1);
        let run = Run::Folded(Box::new(move |folded: &view::Folded| {
            let _ = reply.send(read(folded));
        }));
        self.send(through, run)?;
        Ok(Asked { answer })
    }

    pub fn ask_view<R: Send + 'static>(
        &self,
        through: Seq,
        read: impl FnOnce(&view::View) -> R + Send + 'static,
    ) -> Result<Asked<R>, Ended> {
        let (reply, answer) = mpsc::sync_channel(1);
        let run = Run::View(Box::new(move |view: &view::View| {
            let _ = reply.send(read(view));
        }));
        self.send(through, run)?;
        Ok(Asked { answer })
    }

    fn send(&self, through: Seq, run: Run) -> Result<(), Ended> {
        self.reads
            .send(Read {
                through: through.0,
                run,
            })
            .map_err(|mpsc::SendError(_)| Ended)?;
        self.nudge.nudge();
        Ok(())
    }

    pub fn view_at<R: Send + 'static>(
        &self,
        through: Seq,
        read: impl FnOnce(&view::View) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.ask_view(through, read)?.wait()
    }

    pub fn view_as_folded<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::View) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.view_at(Seq(0), read)
    }

    pub fn view_now<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::View) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.view_at(self.writer.next_seq(), read)
    }

    pub fn at<R: Send + 'static>(
        &self,
        through: Seq,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.ask(through, read)?.wait()
    }

    pub fn as_folded<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.at(Seq(0), read)
    }

    pub fn as_custody<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.as_folded(read)
    }

    pub fn now<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.at(self.writer.next_seq(), read)
    }

    pub fn committed<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.at(self.writer.committed_next(), read)
    }

    pub fn refuse(&self, receipt: &Envelope, why: &codec::DecodeError) {
        self.undecoded
            .lock()
            .expect("undecoded poisoned")
            .note(receipt, Some(why));
    }

    pub fn undecoded(&self, origin: &str) -> Option<Refused> {
        let noted = self.undecoded.lock().expect("undecoded poisoned");
        noted.of(origin).cloned()
    }
}

/// Background decision-publishing context handed to a dedicated worker thread OFF the `"one-view"`
/// fold thread so slow pricing/search and durable decision WAL (`F_FULLFSYNC`) NEVER head-of-line
/// block `GuardBook` cancels or `Ledger` order admission (`ACCEPTANCE.md` B3).
#[derive(Clone)]
pub struct OneViewContext {
    pub writer: Arc<TapeWriter>,
    pub ledger: Ledger,
    pub guards: Arc<GuardBook>,
    pub branches: Arc<crate::grants::BranchReactor>,
    pub local_orders: Option<LocalOrderSender>,
    pub decisions: Arc<Mutex<crate::grants::DecisionBook>>,
    pub(crate) warmup: Arc<crate::orders::Warmup>,
    pub stop: StopSignal,
}

impl OneViewContext {
    /// Publish a certified decision through `DecisionBook` (ONE durable `Record::EconomicDecision`
    /// carrying the fold's authoritative permanent `chain` + direct in-process typed one-shot
    /// grants — zero disk chain re-read, zero JSON re-parse, zero `prepare_grant` RPC, zero SHM
    /// `Cells`), arm `conditional_branches` inside the in-memory `BranchReactor` watching ONE
    /// canonical `Market`, and dispatch immediate `active_requests` directly into `capture::orders`
    /// via `LocalOrderSender`.
    ///
    /// Both `active_requests` and all `conditional_branches` orders are authorized inside
    /// `DecisionBook::publish` (so `Auditor` sees every authorized order); ONLY `active_requests`
    /// are dispatched immediately onto the wire, while conditional branch orders remain armed
    /// inside `BranchReactor` until their live market/stream trigger enters its validity band.
    ///
    /// Runs on a background strategy thread — NEVER inside [`StepConsumer::on_step`].
    #[allow(clippy::too_many_arguments)]
    pub fn publish_decision(
        &self,
        cut: u64,
        chain: [u8; 32],
        scope_key: &str,
        scope_origins: &BTreeSet<String>,
        record: &serde_json::Value,
        active_requests: &[view::OrderRequest],
        conditional_branches: &[crate::grants::ArmedBranch],
    ) -> Result<Seq, String> {
        let branch_req_count: usize = conditional_branches.iter().map(|b| b.requests.len()).sum();
        let mut all_requests = Vec::with_capacity(active_requests.len() + branch_req_count);
        all_requests.extend(active_requests.iter().cloned());
        for branch in conditional_branches {
            all_requests.extend(branch.requests.iter().cloned());
        }
        let mut origins = scope_origins.clone();
        for req in &all_requests {
            origins.insert(req.origin.clone());
        }
        let seq = {
            let mut book = self
                .decisions
                .lock()
                .map_err(|_| "decision_book_poisoned".to_owned())?;
            book.publish(
                &self.writer,
                cut,
                chain,
                scope_key,
                &origins,
                record,
                &all_requests,
            )?
        };
        let _ = self.warmup.request(&all_requests);
        self.branches.replace_scope(
            scope_key.to_owned(),
            origins,
            conditional_branches.to_vec(),
        );
        if let Some(sender) = self.local_orders.as_ref() {
            for request in active_requests {
                sender.send_order_request(request.clone())?;
            }
        }
        Ok(seq)
    }
}

/// Strictly microsecond-fast in-process consumer invoked on the ONE canonical `View` thread
/// (`DirectSystemOne::apply_step`, `desk::Engine::observe_step`, and lightweight dirty signaling).
/// Must NEVER run solver search or durable disk `F_FULLFSYNC` inside `on_step`; dispatch slow work
/// on a separate thread holding [`OneViewContext`].
pub trait StepConsumer: Send + 'static {
    fn on_step(
        &mut self,
        env: &Envelope,
        folded: &mut view::Folded,
        outcome: &FoldOutcome,
        chain: [u8; 32],
        live: bool,
        at_head: bool,
    ) -> Result<(), String>;
}

/// Zero-cost no-op consumer used when `capture` runs standalone without a strategy consumer.
pub struct NoopConsumer;

impl StepConsumer for NoopConsumer {
    fn on_step(
        &mut self,
        _env: &Envelope,
        _folded: &mut view::Folded,
        _outcome: &FoldOutcome,
        _chain: [u8; 32],
        _live: bool,
        _at_head: bool,
    ) -> Result<(), String> {
        Ok(())
    }
}

/// Whether `env` belongs to the permanent custody/ledger tape (surviving rolling `seg_*.zst`
/// pruning). Permanent records alone advance [`step_chain`] so live ONE-`View`, `Publication`,
/// and cold `Auditor` reproduce the exact same 32-byte chain digest even after rolling segments
/// are pruned.
pub fn is_permanent_record(codecs: &codec::Codecs, env: &Envelope) -> bool {
    match &env.record {
        Record::Frame {
            origin,
            channel,
            account,
            direction,
            kind,
            payload,
            ..
        } => !matches!(
            codec::frame_storage_class(
                codecs,
                origin,
                channel,
                matches!(direction, Direction::In),
                *kind,
                payload,
                account.is_empty(),
            ),
            codec::FrameStorage::Rolling
        ),
        Record::Began { .. }
        | Record::Stopped { .. }
        | Record::Word { .. }
        | Record::OrderIntent { .. }
        | Record::OrderOutcome { .. }
        | Record::EconomicDecision { .. }
        | Record::Forecast { .. } => true,
    }
}

/// Build-independent canonical tape chain digest over raw permanent envelopes.
pub fn step_chain(prev: &[u8; 32], env: &Envelope) -> Result<[u8; 32], String> {
    let encoded = encode_envelope(env).map_err(|err| format!("encode envelope for chain: {err}"))?;
    let mut hash = Sha256::new();
    hash.update(prev);
    hash.update(&encoded);
    Ok(hash.finalize())
}

/// Spawn the ONE canonical `View` fold thread with [`NoopConsumer`].
pub fn spawn(
    writer: Arc<TapeWriter>,
    tap: Tap,
    latency: Arc<LatencyRegistry>,
    stop: StopSignal,
) -> Result<(JoinHandle<()>, Ledger), String> {
    let codecs = codec::declared().map_err(|err| format!("declared codecs: {err}"))?;
    spawn_with_consumer(writer, tap, latency, codecs, stop, NoopConsumer)
}

/// Spawn the ONE canonical `View` fold thread driving `consumer` directly on `&mut view::Folded`.
pub fn spawn_with_consumer(
    writer: Arc<TapeWriter>,
    tap: Tap,
    latency: Arc<LatencyRegistry>,
    codecs: Arc<codec::Codecs>,
    stop: StopSignal,
    consumer: impl StepConsumer,
) -> Result<(JoinHandle<()>, Ledger), String> {
    let (reads, asked) = mpsc::channel();
    let (guards, breaches) = GuardBook::new();
    let (contingent, parent_outcomes) = ContingentBook::new();
    let ledger = Ledger {
        demand: Arc::new(OnceLock::new()),
        reads,
        nudge: tap.nudger(),
        writer: Arc::clone(&writer),
        undecoded: Arc::new(Mutex::new(Undecoded::default())),
        guards,
        breaches: Arc::new(Mutex::new(Some(breaches))),
        contingent,
        parent_outcomes: Arc::new(Mutex::new(Some(parent_outcomes))),
        branches: crate::grants::BranchReactor::new(),
        local_orders: Arc::new(OnceLock::new()),
    };
    let running = ledger.clone();
    let handle = thread::Builder::new()
        .name("one-view".to_owned())
        .spawn(move || {
            if let Err(reason) =
                run_one_view(running, tap, asked, latency, codecs, consumer, &stop)
            {
                eprintln!("capture: one-view: {reason}");
                stop.trigger("applier_failed");
            }
        })
        .map_err(|err| format!("spawn one-view: {err}"))?;
    Ok((handle, ledger))
}

fn run_one_view(
    ledger: Ledger,
    mut tap: Tap,
    asked: mpsc::Receiver<Read>,
    latency: Arc<LatencyRegistry>,
    codecs: Arc<codec::Codecs>,
    mut consumer: impl StepConsumer,
    stop: &StopSignal,
) -> Result<(), String> {
    let writer = &ledger.writer;
    let blobs = writer.blob_store();
    let mut fold = Fold::with_blob_store(blobs);
    let mut taken: u64 = 0;
    let mut chain = [0u8; 32];
    let mut waiting: Vec<Read> = Vec::new();
    let mut pools = crate::pools::PoolWatch::default();
    let mut lag = Lag {
        metric: STAMP_TO_VIEW,
        registry: latency,
        series: BTreeMap::new(),
    };
    ledger.guards.use_authoritative_declarations();
    let first = tap.first().0;

    let answer_reads = |waiting: &mut Vec<Read>, fold: &Fold, taken: u64| {
        ledger.contingent.flush(fold.view());
        if waiting.iter().all(|read| read.through > taken) {
            return;
        }
        let folded = fold.folded();
        for read in std::mem::take(waiting) {
            if read.through <= taken {
                match read.run {
                    Run::View(run) => run(&folded.view),
                    Run::Folded(run) => run(folded),
                }
            } else {
                waiting.push(read);
            }
        }
    };

    let far_behind = |at: Seq| -> Result<bool, String> {
        let behind = writer
            .next_seq()
            .0
            .checked_sub(at.0)
            .ok_or_else(|| "one-view reader is ahead of the sequencer".to_owned())?;
        Ok(stop.is_stopped() && behind > STOP_DRAIN_LIMIT)
    };

    let mut apply_one = |env: &Envelope,
                         live: bool,
                         at_head: bool,
                         fold: &mut Fold,
                         taken: &mut u64,
                         chain: &mut [u8; 32]|
     -> Result<(), String> {
        let outcome = fold.take(env);
        *taken = env.seq.0.checked_add(1).ok_or("tape sequence overflow")?;
        if is_permanent_record(&codecs, env) {
            *chain = step_chain(chain, env)?;
        }
        if live {
            lag.record(env);
        }
        let check_live_decl = outcome.transition.cut >= first;
        if check_live_decl {
            let mut decl_updates = Vec::new();
            let view = fold.view();
            for op in &outcome.transition.ops {
                if let view::Op::Apply { event, .. } = op {
                    if let view::Event::ListingDeclared { listing, .. } = event {
                        let decl_key = view::declaration_key(b'L', listing.id());
                        if let Some(digest) = view.semantic_declared(&decl_key) {
                            decl_updates.push((decl_key, digest));
                        }
                    } else if let view::Event::AgreementTerms { agreement, .. } = event {
                        let decl_key = view::declaration_key(b'A', agreement.id());
                        if let Some(digest) = view.semantic_declared(&decl_key) {
                            decl_updates.push((decl_key, digest));
                        }
                    }
                }
            }
            if !decl_updates.is_empty() {
                ledger
                    .guards
                    .observe_declarations(&decl_updates, outcome.transition.cut);
            }
            ledger
                .guards
                .check(&fold.folded().market, &outcome.transition);
            if live {
                let triggered = ledger.branches.check(
                    &fold.folded().market,
                    &outcome.transition,
                    clock::now().monotonic_ns,
                );
                if !triggered.is_empty() {
                    if let Some(sender) = ledger.local_orders.get() {
                        for request in triggered {
                            let _ = sender.send_order_request(request);
                        }
                    }
                }
            }
        }
        ledger.contingent.note_delta(&outcome.transition);
        if live {
            if let Some(feed) = ledger.demand.get() {
                if let Err(reason) = feed.publish(fold.view(), &outcome.transition) {
                    if !stop.is_stopped() {
                        return Err(reason.to_owned());
                    }
                }
            }
        }
        for line in pools.after(fold.view(), &outcome.transition, live) {
            eprintln!("capture: pool {line}");
        }
        if outcome.decode_error.is_some() || matches!(env.record, Record::Began { .. }) {
            ledger
                .undecoded
                .lock()
                .expect("undecoded poisoned")
                .note(env, outcome.decode_error.as_ref());
        }
        consumer.on_step(env, fold.folded_mut(), &outcome, *chain, live, at_head)?;
        Ok(())
    };

    // 1. Fold any pre-run tape prefix `[0, first)` into the ONE canonical `Fold`.
    let mut abandoned = false;
    if taken < first {
        let mut reader = TapeReader::open(&writer.dir())
            .map_err(|err| format!("open tape for one-view startup replay: {err}"))?;
        while taken < first {
            if far_behind(reader.next_seq())? {
                abandoned = true;
                break;
            }
            let Some(env) = reader
                .read_next()
                .map_err(|err| format!("read one-view startup replay: {err}"))?
            else {
                break;
            };
            if env.seq.0 >= first {
                break;
            }
            apply_one(&env, false, false, &mut fold, &mut taken, &mut chain)?;
            waiting.extend(asked.try_iter());
            answer_reads(&mut waiting, &fold, taken);
        }
    }
    waiting.extend(asked.try_iter());
    answer_reads(&mut waiting, &fold, taken);

    // 2. Follow live receipts from `tap` (catching up cleanly from disk on `Taken::Spilled`).
    'follow: loop {
        if abandoned || far_behind(Seq(taken))? {
            break;
        }
        match tap.take() {
            Taken::Receipt(env) => {
                let at_head = env.seq.0 + 1 >= writer.next_seq().0;
                apply_one(&env, true, at_head, &mut fold, &mut taken, &mut chain)?;
                waiting.extend(asked.try_iter());
                answer_reads(&mut waiting, &fold, taken);
            }
            Taken::Nudged => {
                waiting.extend(asked.try_iter());
                answer_reads(&mut waiting, &fold, taken);
            }
            Taken::Spilled(at) => {
                tap.wait_archived(at)
                    .map_err(|err| format!("one-view spill at {at:?}: {err}"))?;
                let mut reader = TapeReader::open_at(&writer.dir(), at)
                    .map_err(|err| format!("reopen tape after spill at {at:?}: {err}"))?;
                let mut rejoin: Option<Seq> = None;
                loop {
                    if far_behind(reader.next_seq())? {
                        break 'follow;
                    }
                    if let Some(until) = rejoin {
                        if reader.next_seq() >= until {
                            break;
                        }
                    }
                    match reader.read_next().map_err(|err| {
                        format!("read one-view spill at {:?}: {err}", reader.next_seq())
                    })? {
                        Some(env) => {
                            if let Some(until) = rejoin {
                                if env.seq >= until {
                                    break;
                                }
                            }
                            let at_head = env.seq.0 + 1 >= writer.next_seq().0;
                            apply_one(&env, true, at_head, &mut fold, &mut taken, &mut chain)?;
                            waiting.extend(asked.try_iter());
                            answer_reads(&mut waiting, &fold, taken);
                        }
                        None if rejoin.is_none() => {
                            let until = tap.rejoin();
                            rejoin = Some(until);
                            if until.0 > 0 {
                                tap.wait_archived(Seq(until.0 - 1)).map_err(|err| {
                                    format!("one-view spill rejoin at {}: {err}", until.0 - 1)
                                })?;
                            }
                        }
                        None => break,
                    }
                }
            }
            Taken::Ended => break,
        }
    }
    waiting.extend(asked.try_iter());
    answer_reads(&mut waiting, &fold, taken);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::AtomicU64;
    use tape::store::TapeConfig;

    #[test]
    fn one_view_fold_delivers_live_steps_and_merged_declarations_to_consumer_and_guards() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-one-view-applier-{}",
            clock::now().wall_ns
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let writer =
            Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open tape"));
        let stop = StopSignal::new();
        let seen_steps = Arc::new(AtomicU64::new(0));
        let seen_clone = Arc::clone(&seen_steps);

        struct Counter(Arc<AtomicU64>);
        impl StepConsumer for Counter {
            fn on_step(
                &mut self,
                _env: &Envelope,
                folded: &mut view::Folded,
                _outcome: &FoldOutcome,
                _chain: [u8; 32],
                _live: bool,
                _at_head: bool,
            ) -> Result<(), String> {
                self.0.store(folded.view.cut_u64(), Ordering::Release);
                Ok(())
            }
        }

        let (handle, ledger) = spawn_with_consumer(
            Arc::clone(&writer),
            writer.tap(TAP_WINDOW).expect("tap"),
            Arc::new(LatencyRegistry::new()),
            Arc::new(codec::Codecs::default()),
            stop.clone(),
            Counter(seen_clone),
        )
        .expect("spawn one-view");

        writer
            .append_durable(Record::Began {
                run_id: 1,
                monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
        intake::declarations::declare(&writer, &["kalshi"]);
        let cut = ledger.now(|f| f.view.cut_u64()).expect("synced");
        assert!(cut >= 2);
        assert_eq!(seen_steps.load(Ordering::Acquire), cut);

        stop.trigger("test_done");
        writer.close("test_done").expect("close");
        handle.join().expect("join");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
