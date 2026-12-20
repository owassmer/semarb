//! Capture installs each reader's bounded tap before the run begins. The exact
//! fold publishes the ring. A run accepting orders also has a custody fold,
//! which owns maintenance epochs and answers the order boundary independently.
//! Each reader restores its own checkpoint on its thread and follows the tape
//! wherever the sequencer has outrun its tap. Reads wait for their requested cut.
//!
//! A stop behind the writer carries the last staged step. Receipts beyond it
//! remain on tape for the next start. The external checkpointer builds full
//! checkpoints from the stored steps and these session bytes.

use std::collections::{BTreeMap, VecDeque};
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc;
use std::sync::{Arc, Mutex, OnceLock};
use std::thread::{self, JoinHandle};

use intake::bus::{Publication, Published, Publisher, Receipt};
use intake::guards::{GuardBook, GuardBreach};
use intake::lane::{CellMarks, MarketLane};
use tape::shm::cells::Cells;
use intake::ops::{self, Counted, Store};
use intake::predecode::{Pending, Pool};
use intake::{Fold, Session, Sessioned};
use tape::blob::BlobStore;
use tape::clock;
use tape::live::{Nudge, Taken, Tap};
use tape::record::{Envelope, Record, Seq};
use tape::store::{TapeReader, TapeWriter};
use view::encoding::Encoded;

use crate::latency::{LatencyRegistry, LatencySeries};
use crate::StopSignal;

/// The series this fold measures on every live receipt: from the stamp its reader put on it to
/// the moment the one state held it and its step was published. It is reported per origin in
/// capture's latency report beside the series the readers measure.
pub const STAMP_TO_VIEW: &str = "stamp_to_view";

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
        // Both stamps are this host's one monotonic clock, read in this process.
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

/// Where the fold's steps go for other processes. Both are facts of the machine capture runs
/// on, stated by whoever deploys it: the ring is memory, so its file belongs on a memory
/// filesystem, and its size is how much of that memory followers may lag by before they are
/// told of a gap.
#[derive(Clone, Debug)]
pub struct Bus {
    /// The ring's file.
    pub ring: PathBuf,
    /// The ring's size in bytes.
    pub bytes: u64,
}

/// The ops store this capture keeps beside its tape ([`intake::ops`]).
#[derive(Clone, Debug)]
pub struct Ops {
    /// The store's name beside the tape: the SHA-256 of the forms of everything it holds
    /// ([`intake::ops::identity`]). A release whose forms are the ones the store states restarts
    /// from it, whichever binary wrote it; each run's `Began` says which binary folded that run.
    pub forms: [u8; 32],
    /// A carried checkpoint is taken at the first receipt after this many since the last one,
    /// and at the run's `Stopped`, as whoever deploys capture states it. A restart after a crash
    /// decodes again at most this many receipts, and a full checkpoint is built at one of them.
    pub carry_every: NonZeroU64,
}

/// What the fold's thread hands the store's thread, in the fold's order.
enum ToStore {
    /// A published step and the fold's count after it.
    Step(Arc<Published>, Counted),
    /// A published step the store resumes at after a gap: it stored nothing from the receipt after
    /// its end to the one before this step's ([`intake::ops::Store::resume_after_gap`]).
    Resumed(Arc<Published>, Counted),
    /// A carried checkpoint at the receipt of the step handed over last, with the fold's carried
    /// state there.
    Carried { cut: u64, through: u64, carried: Vec<u8> },
}

/// One step the fold made, for the publication thread to publish in the fold's order, with what
/// the store takes beside it: the fold's count after it, and a carried checkpoint asked for there.
struct ToPublish {
    receipt: Receipt,
    outcome: intake::FoldOutcome,
    counted: Option<Counted>,
    handed: Option<ToStore>,
}

/// The fold has ended: its state will not advance and cannot be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ended;

struct Read {
    through: u64,
    run: Run,
}

/// What a read reads. The whole state's market is the market lane's while the fold runs, so a
/// read of it is lent the lane's market once the lane holds every step the fold took, and the
/// lane applies nothing while it runs. A read of the view alone needs none of that: it runs on
/// the fold as it stands, and neither the fold nor the lane waits for the other.
enum Run {
    Folded(Box<dyn FnOnce(&view::Folded) + Send>),
    View(Box<dyn FnOnce(&view::View) + Send>),
    Pin {
        requests: Vec<(String, exact::name::Agreement)>,
        reply: mpsc::SyncSender<PinExtraction>,
    },
}

type PinExtraction = Result<
    (
        u64,
        Vec<Result<view::custody::PinListing, String>>,
        mpsc::Receiver<[u8; 32]>,
    ),
    String,
>;

/// Messages handed from the catalog applier thread to its publication thread in strict FIFO order.
enum PublishMsg {
    Step(Box<ToPublish>),
    Pass { through: u64 },
    Chain(mpsc::SyncSender<[u8; 32]>),
}

/// Where a fold restarted from its ops store stood when it started.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Restart {
    /// The receipt of the checkpoint it started from.
    pub checkpoint: u64,
    /// How many stored receipts after the checkpoint it applied.
    pub applied: u64,
    /// The first receipt it folded from the tape.
    pub next: u64,
    /// The carried checkpoint it took the fold's carried state from, if it did: the last
    /// stored receipt it applied.
    pub carried: Option<u64>,
}

/// How far the ops store has got behind the fold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stored {
    /// One past the last receipt the store is current through: it holds every step the fold
    /// published before this receipt, and the fold passed over the receipts it has no step for.
    pub next: u64,
}

/// What the fold's thread and the store's thread share: how far the store has got (`stored`,
/// including proven passes), one past the last step the fold handed it
/// (`handed`), and one past the last receipt the fold passed over (`passed`), the fold's. The
/// fold writes `handed` before it passes a later receipt, so a reader that loads `passed`, then
/// `handed`, then `stored` sees every step handed before the receipts it sees passed.
#[derive(Clone)]
struct Progress {
    stored: Arc<AtomicU64>,
    handed: Arc<AtomicU64>,
    passed: Arc<AtomicU64>,
}

impl Progress {
    /// A store and a fold that both stand at `taken`.
    fn at(taken: u64) -> Progress {
        Progress {
            stored: Arc::new(AtomicU64::new(taken)),
            handed: Arc::new(AtomicU64::new(taken)),
            passed: Arc::new(AtomicU64::new(taken)),
        }
    }

    /// One past the last receipt the store is current through: past the receipts the fold passed
    /// over once it holds every step handed before them, else one past its last step.
    fn through(&self) -> u64 {
        let passed = self.passed.load(Ordering::Acquire);
        let handed = self.handed.load(Ordering::Acquire);
        let stored = self.stored.load(Ordering::Acquire);
        if passed > stored && stored >= handed {
            // This prefix is proved even if a later step is enqueued before the next
            // read. Never regress to the preceding step or overwrite a newer append.
            self.stored.fetch_max(passed, Ordering::AcqRel).max(passed)
        } else {
            stored
        }
    }
}

// classified(estimated_band): about 7 KB a queued step (0536Z), so some 1.8 GB; ten times the 25,000 steps the store was seen behind at its worst, and about 10 s of a live tape's 27,000 receipts a second
/// How many published steps may wait for the ops store's thread. A store that falls this far
/// behind the fold takes no step until it has stored the ones it took, then resumes past a gap
/// the tape holds ([`StoreFeed::hand`]): the store is a cache of what the tape holds, so the fold
/// neither waits for it nor holds its backlog, and a restart and the checkpointer fold the tape
/// across the gap.
const STORE_QUEUE: usize = 262_144;
// classified(measured_machine): receipt weight the fold may leave untaken before it reads the tape instead; 2320Z held about 65 MB a second of lag, so this is about a minute of it, inside capture's 100 GiB beside its state
/// How much receipt weight the sequencer's tap holds for the fold ([`Tap::behind_bytes`]). A
/// fold that falls this far behind reads the tape from there ([`Taken::Spilled`]) and rejoins
/// the tap once level with the archive: its lag shows as time, never as memory.
pub const TAP_WINDOW: usize = 4 << 30;
// classified(estimated_band): about two seconds of steps at 2320Z's 30,000 a second, which carries a stage's jitter; past it the stage before waits, and the tap's window turns the wait into a read of the tape
/// How many steps may wait for the publication thread, and how many published steps for the
/// market lane. A stage this far behind makes the one before it wait, and the fold that waits
/// leaves its receipts on the tape ([`TAP_WINDOW`]), so no queue between them grows past this.
const STEP_QUEUE: usize = 65_536;

/// How the ops store takes the steps the fold hands it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum StoreHand {
    /// Taking each step; the last receipt whose step it took.
    Taking { last: Option<u64> },
    /// Behind: it took nothing since the step of `since`, and takes nothing until its thread has
    /// stored that one.
    Behind { since: Option<u64> },
}

/// What handing a published step to the ops store came to.
#[derive(Debug, PartialEq, Eq)]
enum Handed {
    Taken,
    /// Behind, the store took nothing of this step.
    Skipped,
    /// The store fell [`STORE_QUEUE`] steps behind at this step: it took nothing since `since`.
    Stopped { since: Option<u64> },
    /// The store goes on at this step, `at`, the receipts after `after` up to it left to the tape.
    Resumed { at: u64, after: Option<u64> },
    /// The store's thread has stopped, having said why.
    Ended,
}

/// The fold's end of an ops store: its queue, how far its thread has stored, and the carried
/// checkpoint the fold is asked for when the store resumes after a gap.
struct StoreFeed {
    sender: mpsc::SyncSender<ToStore>,
    progress: Progress,
    carry_now: Arc<AtomicBool>,
    hand: StoreHand,
    /// The step the last carried checkpoint was handed at.
    carried_at: Option<u64>,
}

impl StoreFeed {
    fn new(sender: mpsc::SyncSender<ToStore>, progress: Progress, carry_now: Arc<AtomicBool>) -> StoreFeed {
        StoreFeed { sender, progress, carry_now, hand: StoreHand::Taking { last: None }, carried_at: None }
    }

    /// A carried checkpoint that came due at a receipt the fold passed over, handed at the last
    /// step the store took: the fold's state there is its state now, since a receipt passed over
    /// changes nothing. A step is carried once; a store behind, or with no step yet, takes none.
    fn carry_at_last(&mut self, carried: Vec<u8>, through: u64) -> Handed {
        let StoreHand::Taking { last: Some(last) } = self.hand else {
            return Handed::Skipped;
        };
        if self.carried_at == Some(last) {
            return Handed::Skipped;
        }
        match self.sender.try_send(ToStore::Carried { cut: last, through, carried }) {
            Ok(()) => {
                self.carried_at = Some(last);
                // The skipped prefix is stored only once its scheduled carry is visible.
                self.progress.handed.store(through, Ordering::Release);
                Handed::Taken
            }
            Err(mpsc::TrySendError::Full(_)) => {
                self.hand = StoreHand::Behind { since: Some(last) };
                Handed::Stopped { since: Some(last) }
            }
            Err(mpsc::TrySendError::Disconnected(_)) => Handed::Ended,
        }
    }

    /// The fold passed over receipts up to `through` (exclusive): it has no step for it, so the store is current
    /// through it once it holds every step handed before it ([`Progress::through`]).
    fn pass(&self, through: u64) {
        if matches!(self.hand, StoreHand::Taking { .. }) {
            self.progress.passed.store(through, Ordering::Release);
        }
    }

    /// Hand the store what one published step at `cut` gives it, in order and without waiting:
    /// the step with the fold's count after it, then the carried state taken there, if any. A
    /// store [`STORE_QUEUE`] steps behind takes nothing more until its thread has stored every
    /// step it took. Then it resumes at the step in hand, the receipts between left to the tape
    /// as a gap ([`ToStore::Resumed`], one message with the step, so the gap is never marked
    /// without the step that ends it), and the fold is asked for a carried checkpoint at once,
    /// so a restart and the checkpointer go on past the gap from there.
    fn hand(&mut self, step: Option<(Arc<Published>, Counted)>, carried: Option<Vec<u8>>, cut: u64) -> Handed {
        let (behind, before) = match self.hand {
            StoreHand::Taking { last } => (false, last),
            StoreHand::Behind { since } => {
                let stored = self.progress.stored.load(Ordering::Acquire);
                if since.is_some_and(|since| stored <= since) || step.is_none() {
                    return Handed::Skipped;
                }
                (true, since)
            }
        };
        // A store that caught up goes on here, across a gap unless it skipped no step.
        let gap = behind && before.is_some_and(|before| cut > before + 1);
        let mut last = before;
        if let Some((published, count)) = step {
            let message = if gap { ToStore::Resumed(published, count) } else { ToStore::Step(published, count) };
            match self.sender.try_send(message) {
                Ok(()) => {
                    last = Some(cut);
                    self.progress.handed.store(cut + 1, Ordering::Release);
                }
                Err(mpsc::TrySendError::Full(_)) if behind => return Handed::Skipped,
                Err(mpsc::TrySendError::Full(_)) => {
                    self.hand = StoreHand::Behind { since: before };
                    return Handed::Stopped { since: before };
                }
                Err(mpsc::TrySendError::Disconnected(_)) => return Handed::Ended,
            }
        }
        self.hand = StoreHand::Taking { last };
        if gap {
            self.carry_now.store(true, Ordering::Release);
        }
        if let Some(carried) = carried {
            match self.sender.try_send(ToStore::Carried { cut, through: cut + 1, carried }) {
                Ok(()) => self.carried_at = Some(cut),
                Err(mpsc::TrySendError::Full(_)) => {
                    self.hand = StoreHand::Behind { since: last };
                    return Handed::Stopped { since: last };
                }
                Err(mpsc::TrySendError::Disconnected(_)) => return Handed::Ended,
            }
        }
        if gap {
            Handed::Resumed { at: cut, after: before }
        } else {
            Handed::Taken
        }
    }
}

struct Started {
    restart: Option<Restart>,
    progress: Option<Progress>,
}

/// Terminal parent IOC notification delivered from the custody fold to the order boundary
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
        state.watched.remove(&(origin.to_owned(), client_order_id.to_owned()));
        self.active.store(!state.watched.is_empty(), Ordering::Release);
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

    /// Evaluate watched parents once `prepare::reconcile` has refreshed any affected
    /// same-account grant slots, then wake the order boundary for immediate dispatch.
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
            state.watched.remove(&(origin.clone(), client_order_id.clone()));
            let _ = state.tx.send(ParentNotification {
                origin,
                client_order_id,
                outcome,
                cut,
            });
        }
        self.active.store(!state.watched.is_empty(), Ordering::Release);
        if let Some(wake) = state.wake.as_ref() {
            wake();
        }
    }
}

/// The world state the fold holds, for a reader on another thread of this process.
#[derive(Clone)]
pub struct Ledger {
    pub(crate) reservations: Arc<OnceLock<crate::decisions::grants::Shared>>,
    pub(crate) changes: Arc<crate::orders::prepare::Changes>,
    pub(crate) demand: Arc<OnceLock<crate::feeds::DemandFeed>>,
    reads: mpsc::Sender<Read>,
    nudge: Nudge,
    writer: Arc<TapeWriter>,
    undecoded: Arc<Mutex<Undecoded>>,
    started: Arc<OnceLock<Started>>,
    /// The resting orders' guards, which the market lane checks after each step it applies.
    guards: Arc<GuardBook>,
    /// The guards' breaches, for the one boundary that cancels from them; taken once.
    breaches: Arc<Mutex<Option<mpsc::Receiver<GuardBreach>>>>,
    /// Watched parent IOC orders for contingent sequential child execution.
    contingent: Arc<ContingentBook>,
    /// Terminal parent outcomes emitted by custody fold; taken once by the order boundary.
    parent_outcomes: Arc<Mutex<Option<mpsc::Receiver<ParentNotification>>>>,
    /// Monotonic count of listing/agreement/source declarations applied by this fold.
    /// Used by `pins::Lane` so local adoption retries only when a new declaration arrives.
    declarations: Arc<AtomicU64>,
    /// The books' cells in shared memory, which each socket that holds a book writes; none
    /// where the fold publishes no ring.
    cells: Option<Arc<Cells>>,
}

/// The receipts of the current run that a decoder refused: for each origin, the first one.
/// The world state lacks whatever such a receipt said, and what it lacks is about that origin,
/// so it is that origin's orders the gap bears on and no other's. A new run starts every feed
/// afresh, so the record starts empty at each run boundary.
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
            // The origin is the frame's own; a record that is not a frame is this process's.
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

/// A read that has been asked for and not yet waited on.
pub struct Asked<R> {
    answer: mpsc::Receiver<R>,
}

impl<R> Asked<R> {
    /// What the read returned, waiting until the fold has reached its cut and run it.
    /// [`Ended`] when the fold ended first.
    pub fn wait(self) -> Result<R, Ended> {
        self.answer.recv().map_err(|mpsc::RecvError| Ended)
    }
}

impl Ledger {
    /// The resting orders' guards: the boundary registers each resting order's guards here when
    /// it admits the order, and releases them when the order no longer rests.
    /// The books' cells, for the sockets that hold the books.
    pub fn cells(&self) -> Option<&Arc<Cells>> {
        self.cells.as_ref()
    }

    /// Monotonic declaration epoch incremented whenever this fold applies a listing,
    /// agreement-term, or source declaration.
    pub fn declaration_epoch(&self) -> u64 {
        self.declarations.load(Ordering::Acquire)
    }

    pub fn guards(&self) -> &Arc<GuardBook> {
        &self.guards
    }

    /// The guards' breaches, each an order to cancel with no read of the fold: given once, to
    /// the boundary.
    pub fn take_guard_breaches(&self) -> Option<mpsc::Receiver<GuardBreach>> {
        self.breaches.lock().expect("guard breaches poisoned").take()
    }

    pub fn contingent(&self) -> &Arc<ContingentBook> {
        &self.contingent
    }

    pub fn take_parent_outcomes(&self) -> Option<mpsc::Receiver<ParentNotification>> {
        self.parent_outcomes.lock().expect("parent outcomes poisoned").take()
    }

    /// Ask for `read` to be run against the world state once it holds every receipt before
    /// `through`. The state may hold later receipts too: `View::cut_u64` inside `read` says how
    /// far it is. Reads are run as soon as their cut is reached, in the order they were asked
    /// among reads of the same kind; a read of the view alone ([`Ledger::ask_view`]) runs before
    /// the reads of the whole state that fall due with it, on the same state.
    ///
    /// The whole state's market is the market lane's, so the fold lends it to the read once the
    /// lane has applied every step the fold took, and the fold waits for that: a read that does
    /// not read the market asks [`Ledger::ask_view`] instead.
    ///
    /// `read` runs on the fold's thread, between two receipts, and the fold takes nothing while
    /// it runs. It reads and computes; anything that waits (a disk, a socket) is done by the
    /// caller with what `read` returned.
    pub fn ask<R: Send + 'static>(
        &self,
        through: Seq,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<Asked<R>, Ended> {
        let (reply, answer) = mpsc::sync_channel(1);
        let run = Run::Folded(Box::new(move |folded: &view::Folded| {
            // A caller that stopped waiting is not an error of the fold's.
            let _ = reply.send(read(folded));
        }));
        self.send(through, run)?;
        Ok(Asked { answer })
    }

    /// [`Ledger::ask`] a read of the view alone: run on the fold's view as it stands once it holds
    /// every receipt before `through`, without the market and without waiting for the market
    /// lane. A dedupe of a crawl's pages, or the word's endpoints, read only the view.
    pub fn ask_view<R: Send + 'static>(
        &self,
        through: Seq,
        read: impl FnOnce(&view::View) -> R + Send + 'static,
    ) -> Result<Asked<R>, Ended> {
        let (reply, answer) = mpsc::sync_channel(1);
        let run = Run::View(Box::new(move |view: &view::View| {
            // A caller that stopped waiting is not an error of the fold's.
            let _ = reply.send(read(view));
        }));
        self.send(through, run)?;
        Ok(Asked { answer })
    }

    /// Hand the fold a read due once it holds every receipt before `through`.
    fn send(&self, through: Seq, run: Run) -> Result<(), Ended> {
        self.reads
            .send(Read { through: through.0, run })
            .map_err(|mpsc::SendError(_)| Ended)?;
        self.nudge.nudge();
        Ok(())
    }

    /// [`Ledger::ask_view`], and wait for the answer.
    pub fn view_at<R: Send + 'static>(
        &self,
        through: Seq,
        read: impl FnOnce(&view::View) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.ask_view(through, read)?.wait()
    }

    /// Extract validated, chain-linked [`view::custody::PinListing`] snapshots directly from this
    /// in-process catalog fold once it holds every receipt before `through`, with zero external
    /// `semarb-catalog` RPC and exact parity with the `catalog` ring chain.
    pub fn extract_pins(
        &self,
        requests: Vec<(String, exact::name::Agreement)>,
        through: Seq,
    ) -> Result<Vec<Result<view::custody::PinListing, String>>, String> {
        if requests.is_empty() {
            return Ok(Vec::new());
        }
        let (reply, rx) = mpsc::sync_channel(1);
        self.send(through, Run::Pin { requests, reply })
            .map_err(|_| "catalog_ledger_ended".to_owned())?;
        let (cut, raw_pins, chain_rx) = rx
            .recv()
            .map_err(|_| "catalog_ledger_ended".to_owned())??;
        let chain = chain_rx
            .recv()
            .map_err(|_| "catalog_publication_stopped".to_owned())?;
        let mut out = Vec::with_capacity(raw_pins.len());
        for entry in raw_pins {
            out.push(entry.and_then(|mut pin| {
                pin.catalog_cut = cut;
                pin.catalog_chain = chain;
                pin.validate().map_err(str::to_owned)?;
                Ok(pin)
            }));
        }
        Ok(out)
    }

    /// Extract one validated, chain-linked [`view::custody::PinListing`] directly from this
    /// in-process catalog fold once it holds every receipt before `through`.
    pub fn extract_pin(
        &self,
        origin: &str,
        listing: &exact::name::Agreement,
        through: Seq,
    ) -> Result<view::custody::PinListing, String> {
        let mut results = self.extract_pins(vec![(origin.to_owned(), listing.clone())], through)?;
        results
            .pop()
            .ok_or_else(|| "catalog_pin_missing_reply".to_owned())?
    }

    /// The view the fold holds when the read reaches it ([`Ledger::as_folded`]), read alone.
    pub fn view_as_folded<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::View) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.view_at(Seq(0), read)
    }

    /// [`Ledger::view_at`] everything sequenced before this call ([`Ledger::now`]).
    pub fn view_now<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::View) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.view_at(self.writer.next_seq(), read)
    }

    /// [`Ledger::ask`], and wait for the answer.
    pub fn at<R: Send + 'static>(
        &self,
        through: Seq,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.ask(through, read)?.wait()
    }

    /// The state the fold holds when the read reaches it, without waiting for anything still to
    /// be folded: for a read no later receipt can make unsafe, such as a cancel's.
    pub fn as_folded<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.at(Seq(0), read)
    }

    /// Read Plane 1 Custody state directly without waiting on universe catalog or market folds.
    pub fn as_custody<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.as_folded(read)
    }

    /// [`Ledger::at`] everything sequenced before this call.
    pub fn now<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.at(self.writer.next_seq(), read)
    }

    /// [`Ledger::at`] every record this process itself has made durable before this call: its
    /// intents, outcomes, the word, its recorded decisions. That is everything the desk has
    /// committed to, so a read here holds every reserve the desk has made. Receipts the venues
    /// sent since, still on their way through the fold, are not waited for: a reserve is held
    /// at its worst debit, so a fill not yet folded cannot leave the desk's cash below what
    /// this read sees, and how far the state is (`View::cut_u64` inside `read`) is the caller's
    /// to record with what it decides. An order therefore never waits behind market data.
    pub fn committed<R: Send + 'static>(
        &self,
        read: impl FnOnce(&view::Folded) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.at(self.writer.committed_next(), read)
    }

    /// Where the fold started from its ops store, when it did: `None` for a fold that read the
    /// tape from its first record or while the store is still opening.
    pub fn restart(&self) -> Option<Restart> {
        self.started.get()?.restart
    }

    /// How far the ops store has got, where the fold keeps one. It stores each step after the
    /// fold publishes it, so it trails the fold by the steps still on their way to it.
    pub fn stored(&self) -> Option<Stored> {
        self.started.get()?.progress.as_ref().map(|progress| Stored { next: progress.through() })
    }

    /// The order boundary could not read `receipt`, a reply of its origin's: the origin is
    /// closed to new orders for the run from now, as when the fold refuses a receipt, without
    /// waiting for the fold to reach it. The fold's own note of the same receipt changes nothing,
    /// since an origin keeps its first refused receipt of the run.
    pub fn refuse(&self, receipt: &Envelope, why: &codec::DecodeError) {
        self.undecoded.lock().expect("undecoded poisoned").note(receipt, Some(why));
    }

    /// The first receipt of `origin` that the fold's decoder refused in the current run, if
    /// there has been one. It is noted before any read at a later cut is run, so a caller that
    /// asks after its read returns has the answer for that read's state.
    pub fn undecoded(&self, origin: &str) -> Option<Refused> {
        let noted = self.undecoded.lock().expect("undecoded poisoned");
        noted.of(origin).cloned()
    }
}

/// The fold this run starts from, and the store that continues from it: the store's newest
/// checkpoint and what it holds after it, or an empty fold where the store has no checkpoint or
/// cannot restart one. The store is cut where the fold stands, so it stores the fold's next step.
fn restored(
    dir: &Path,
    ops: &Ops,
    blobs: &BlobStore,
    first: u64,
    plane: &Applier,
) -> Result<(Publisher, Store, Option<Restart>), String> {
    let fresh = || plane.fresh(blobs.clone());
    let path = match plane.reads() {
        Some(one) => ops::plane_dir(dir, &ops.forms, one),
        None => ops::store_dir(dir, &ops.forms),
    };
    println!(
        "capture: ops store {} in forms {}",
        path.display(),
        ops::identity().iter().map(|b| format!("{b:02x}")).collect::<String>()
    );
    let started = std::time::Instant::now();
    let restarted = ops::restore_dir(&path, Some(blobs.clone()), first, |cut| {
        ops::begins_run(dir, cut)
    });
    let (publisher, restart) = match restarted {
        Ok(Some(restored)) => {
            let carried = match restored.carried {
                Some(cut) => format!(" through its carried checkpoint at {cut}"),
                None => String::new(),
            };
            println!(
                "capture: the fold restarts from the ops store's checkpoint at {} with {} stored receipts after it{carried} in {} ms, and folds the tape from {}",
                restored.checkpoint,
                restored.applied,
                started.elapsed().as_millis(),
                restored.next
            );
            let restart = Restart {
                checkpoint: restored.checkpoint,
                applied: restored.applied,
                next: restored.next,
                carried: restored.carried,
            };
            (restored.publisher, Some(restart))
        }
        Ok(None) => (fresh(), None),
        Err(why) => {
            // The tape is the record; the store is a fold of it. One that cannot restart this
            // fold is moved aside whole and the tape is folded from its first record.
            eprintln!(
                "capture: the ops store {} cannot restart the fold ({why}); it is moved aside and the tape is folded from its first record",
                path.display()
            );
            (fresh(), None)
        }
    };
    if publisher.fold().view().is_custody_only() != matches!(plane, Applier::Custody { .. })
        || publisher.fold().plane() != plane.reads()
    {
        return Err(format!("{} holds another plane's ledger", path.display()));
    }
    let store = Store::open_dir(&path, publisher.taken())
        .map_err(|err| format!("open the ops store: {err}"))?;
    if store.next() != publisher.taken() {
        return Err(format!(
            "the ops store ends at {} and the fold at {}",
            store.next(),
            publisher.taken()
        ));
    }
    Ok((publisher, store, restart))
}

/// The store's thread: store every step in order, and write each carried checkpoint asked for. A
/// store that cannot go on says why and stops; the fold goes on without it.
fn keep(mut store: Store, steps: mpsc::Receiver<ToStore>, progress: Progress) {
    let mut chain = None;
    for message in steps {
        let kept = match message {
            ToStore::Step(published, count) => {
                let stored = store
                    .append(&published, count)
                    .map_err(|err| format!("store step {}: {err}", published.step.cut()));
                if stored.is_ok() {
                    progress.stored.store(store.next(), Ordering::Release);
                    chain = Some(published.chain);
                }
                stored
            }
            ToStore::Resumed(published, count) => {
                let cut = published.step.cut();
                let stored = store
                    .resume_after_gap(cut)
                    .and_then(|()| store.append(&published, count))
                    .map_err(|err| format!("resume at step {cut}: {err}"));
                if stored.is_ok() {
                    progress.stored.store(store.next(), Ordering::Release);
                    chain = Some(published.chain);
                }
                stored
            }
            ToStore::Carried { cut, through, carried } => match chain {
                Some(chain) if store.next() == cut + 1 => store
                    .carry_through(&chain, &carried, through)
                    .map(|()| {
                        progress.stored.fetch_max(through, Ordering::Release);
                    })
                    .map_err(|err| format!("write a carried checkpoint at {cut}: {err}")),
                Some(_) => Err(format!("a carried checkpoint asked at {cut} with the store at {}", store.next())),
                None => Err(format!("a carried checkpoint asked at {cut} before any step was stored")),
            },
        };
        if let Err(why) = kept {
            eprintln!("capture: the ops store {} stops here: {why}", store.dir().display());
            return;
        }
    }
    if let Err(err) = store.flush() {
        eprintln!("capture: the ops store {} did not flush: {err}", store.dir().display());
    }
}

/// Say what handing a step to the store named `store` came to, where it changes how the store
/// takes steps; `true` when its thread has stopped, having said why, so the fold lets it go.
fn report_hand(handed: Handed, store: &str) -> bool {
    match handed {
        Handed::Taken | Handed::Skipped => false,
        Handed::Stopped { since } => {
            let after = match since {
                Some(since) => format!("after receipt {since}"),
                None => "before taking any receipt".to_owned(),
            };
            eprintln!(
                "capture: {store} fell {STORE_QUEUE} steps behind the fold {after}: it takes no step until it has stored the ones it took, then resumes past a gap the tape holds"
            );
            false
        }
        Handed::Resumed { at, after } => {
            match after {
                Some(after) => eprintln!("capture: {store} resumes at receipt {at}: receipts {} to {} are on the tape alone", after + 1, at - 1),
                None => eprintln!("capture: {store} resumes at receipt {at}"),
            }
            false
        }
        Handed::Ended => true,
    }
}

/// Order admission always reads the current run's books. A standalone capture
/// has no ring, so it publishes them beside its tape.
pub(crate) fn cells_path(dir: &Path, bus: Option<&Bus>) -> PathBuf {
    match bus {
        Some(bus) => bus.ring.with_extension("cells"),
        None => dir.join("market.cells"),
    }
}

/// Start the fold. `tap` must have been made before this run's first record, so that the tape
/// holds everything before `tap.first()` and the tap delivers everything from it.
pub fn spawn(
    writer: Arc<TapeWriter>,
    tap: Tap,
    bus: Option<&Bus>,
    ops: Option<&Ops>,
    run_id: u64,
    latency: Arc<LatencyRegistry>,
    stop: StopSignal,
) -> Result<(JoinHandle<()>, Ledger), String> {
    let shared = Shared::create(&writer.dir(), bus, run_id)?;
    spawn_exact(writer, tap, bus, ops, run_id, latency, stop, &shared, false)
}

/// Install every tap before Began. The order boundary has its own reader and
/// progress, and shares the sockets' guard book and breach receiver.
pub(crate) struct Running {
    /// The catalog plane's fold: listings, their terms, texts and lives, and the documents that
    /// govern them, on its own ring and store.
    pub catalog: (JoinHandle<()>, Ledger),
    /// The custody plane's fold: the word, accounts, orders, pools, RFQs and the terms of what
    /// is held, on its own ring and store.
    pub custody: (JoinHandle<()>, Ledger),
}

pub(crate) fn spawn_run(
    writer: &Arc<TapeWriter>,
    bus: Option<&Bus>,
    ops: Option<&Ops>,
    run_id: u64,
    latency: &Arc<LatencyRegistry>,
    stop: &StopSignal,
) -> Result<Running, String> {
    let tap = || writer.tap(TAP_WINDOW).map_err(|err| format!("tap the sequencer: {err}"));
    // The market's cells and the resting orders' guards belong to the run, not to a fold: the
    // sockets write and check them, custody's fold marks origins in them and the boundary takes
    // the guards' breaches.
    // Each plane of the exact state is folded on its own, each publishing its own steps on its
    // own ring and storing them in its own store ([`ops::plane_ring`], [`ops::plane_dir`]): no
    // fold of the two together runs, so neither waits on the other's receipts.
    let shared = Shared::create(&writer.dir(), bus, run_id)?;
    let recording = stop.clone();
    let cells = shared.cells.clone().ok_or_else(|| "capture requires market cells".to_owned())?;
    cells.changes().record(&writer.dir(), move |failure| recording.trigger(&failure))
        .map_err(|err| format!("record market publications: {err}"))?;
    let catalog = Applier::Exact {
        bus: bus.cloned(),
        run_id,
        separate_custody: true,
        cells,
        plane: Some(codec::Plane::Catalog),
    };
    let catalog = launch(Arc::clone(writer), tap()?, ops, Arc::clone(latency), stop.clone(), catalog, &shared)?;
    let custody = Applier::Custody { bus: bus.cloned(), run_id };
    let custody = launch(Arc::clone(writer), tap()?, ops, Arc::clone(latency), stop.clone(), custody, &shared)?;
    Ok(Running { catalog, custody })
}

/// What a run's folds share without either owning it.
pub(crate) struct Shared {
    cells: Option<Arc<Cells>>,
    guards: Arc<GuardBook>,
    breaches: Arc<Mutex<Option<mpsc::Receiver<GuardBreach>>>>,
    contingent: Arc<ContingentBook>,
    parent_outcomes: Arc<Mutex<Option<mpsc::Receiver<ParentNotification>>>>,
}

/// Select live change-feed `(entries, image_pages)` from the operator-declared memory-ring
/// budget (`bus.bytes`). Full L2 books average ~15 × 256-byte image pages per entry on live
/// venues, so deployments with a `>= 1 GiB` bus allocate an image arena sized to `2 * bus.bytes`
/// (clamped to `[2 GiB, 16 GiB]`, giving `8 GiB` / ~63 s on a 4 GiB bus) while compact test
/// rings keep `Cells::create`'s small default geometry.
fn change_geometry_for_bus(bus: Option<&Bus>) -> Option<(usize, usize)> {
    // classified(measured_machine): 1 GiB threshold separating production SHM buses from small test rings
    const PRODUCTION_BUS_MIN_BYTES: u64 = 1 << 30;
    // classified(wire_fact): each depth-image arena page is 256 bytes (tape::shm::changes::images::PAGE)
    const IMAGE_PAGE_BYTES: u64 = 256;
    // classified(measured_machine): 2 GiB floor (8M pages) for >=1 GiB buses
    const MIN_LIVE_IMAGE_PAGES: usize = 1 << 23;
    // classified(measured_machine): 16 GiB ceiling (64M pages) so one arena stays bounded on tmpfs
    const MAX_LIVE_IMAGE_PAGES: usize = 1 << 26;
    let bus = bus.filter(|b| b.bytes >= PRODUCTION_BUS_MIN_BYTES)?;
    let raw_pages = match bus.bytes.checked_mul(2) {
        Some(bytes) => match usize::try_from(bytes / IMAGE_PAGE_BYTES) {
            Ok(pages) => pages,
            Err(_) => MAX_LIVE_IMAGE_PAGES,
        },
        None => MAX_LIVE_IMAGE_PAGES,
    };
    let target_pages = match raw_pages.checked_next_power_of_two() {
        Some(pages) => pages.clamp(MIN_LIVE_IMAGE_PAGES, MAX_LIVE_IMAGE_PAGES),
        None => MAX_LIVE_IMAGE_PAGES,
    };
    Some((tape::shm::cells::LIVE_CHANGES, target_pages))
}

impl Shared {
    /// A run's: its market cells where `bus` puts them, and one guard book.
    pub(crate) fn create(dir: &Path, bus: Option<&Bus>, run_id: u64) -> Result<Shared, String> {
        let path = cells_path(dir, bus);
        let cells = match change_geometry_for_bus(bus) {
            Some((entries, image_pages)) => Cells::with_change_geometry(&path, run_id, entries, image_pages),
            None => Cells::create(&path, run_id),
        }
        .map_err(|err| format!("create cells {}: {err}", path.display()))?;
        let (guards, breaches) = GuardBook::new();
        let (contingent, parent_outcomes) = ContingentBook::new();
        Ok(Shared {
            cells: Some(Arc::new(cells)),
            guards,
            breaches: Arc::new(Mutex::new(Some(breaches))),
            contingent,
            parent_outcomes: Arc::new(Mutex::new(Some(parent_outcomes))),
        })
    }

    /// For a custody fold run alone, with no market cells.
    #[cfg(test)]
    pub(crate) fn detached() -> Shared {
        let (guards, breaches) = GuardBook::new();
        let (contingent, parent_outcomes) = ContingentBook::new();
        Shared {
            cells: None,
            guards,
            breaches: Arc::new(Mutex::new(Some(breaches))),
            contingent,
            parent_outcomes: Arc::new(Mutex::new(Some(parent_outcomes))),
        }
    }
}

enum Applier {
    /// The exact state's fold through the session stage, the decoders and the market lane: its two
    /// planes together, or with `plane` the one.
    Exact { bus: Option<Bus>, run_id: u64, separate_custody: bool, cells: Arc<Cells>, plane: Option<codec::Plane> },
    /// The custody plane's fold, on the order boundary's thread of its own.
    Custody { bus: Option<Bus>, run_id: u64 },
}

impl Applier {
    fn fresh(&self, blobs: BlobStore) -> Publisher {
        Publisher::new(match self {
            Self::Exact { plane: None, .. } => Fold::exact_with_blob_store(blobs),
            Self::Exact { plane: Some(plane), .. } => Fold::exact_with_blob_store(blobs).for_plane(*plane),
            Self::Custody { .. } => Fold::custody_with_blob_store(blobs).for_plane(codec::Plane::Custody),
        })
    }

    /// The one plane this fold reads, where it reads one.
    fn reads(&self) -> Option<codec::Plane> {
        match self {
            Self::Exact { plane, .. } => *plane,
            Self::Custody { .. } => Some(codec::Plane::Custody),
        }
    }

    /// The ring this fold publishes its steps on, where the run has a bus: the bus ring itself for
    /// the fold of both planes, and each plane's own ring beside it ([`ops::plane_ring`]).
    fn ring(&self) -> Option<(PathBuf, u64, u64)> {
        let (bus, run_id) = match self {
            Self::Exact { bus: Some(bus), run_id, .. } | Self::Custody { bus: Some(bus), run_id } => (bus, *run_id),
            Self::Exact { bus: None, .. } | Self::Custody { bus: None, .. } => return None,
        };
        let path = match self.reads() {
            Some(plane) => ops::plane_ring(&bus.ring, plane),
            None => bus.ring.clone(),
        };
        Some((path, bus.bytes, run_id))
    }
}

#[allow(clippy::too_many_arguments)]
fn spawn_exact(
    writer: Arc<TapeWriter>,
    tap: Tap,
    bus: Option<&Bus>,
    ops: Option<&Ops>,
    run_id: u64,
    latency: Arc<LatencyRegistry>,
    stop: StopSignal,
    shared: &Shared,
    separate_custody: bool,
) -> Result<(JoinHandle<()>, Ledger), String> {
    let cells = shared.cells.clone().ok_or_else(|| "the exact fold writes the run's market cells".to_owned())?;
    let exact = Applier::Exact { bus: bus.cloned(), run_id, separate_custody, cells, plane: None };
    launch(writer, tap, ops, latency, stop, exact, shared)
}

/// Custody takes only its declared receipts and writes its own build-scoped store, with no ring:
/// a custody fold run alone, as the drills run one ([`spawn_run`] gives the run's its ring).
#[cfg(test)]
pub(crate) fn spawn_custody(
    writer: Arc<TapeWriter>,
    tap: Tap,
    ops: Option<&Ops>,
    shared: &Shared,
    latency: Arc<LatencyRegistry>,
    stop: StopSignal,
) -> Result<(JoinHandle<()>, Ledger), String> {
    launch(writer, tap, ops, latency, stop, Applier::Custody { bus: None, run_id: 0 }, shared)
}

fn launch(
    writer: Arc<TapeWriter>,
    tap: Tap,
    ops: Option<&Ops>,
    latency: Arc<LatencyRegistry>,
    stop: StopSignal,
    plane: Applier,
    shared: &Shared,
) -> Result<(JoinHandle<()>, Ledger), String> {
    let (reads, asked) = mpsc::channel();
    let (guards, breaches) = (Arc::clone(&shared.guards), Arc::clone(&shared.breaches));
    let (contingent, parent_outcomes) = (
        Arc::clone(&shared.contingent),
        Arc::clone(&shared.parent_outcomes),
    );
    let cells = shared.cells.clone();
    let name = match &plane {
        Applier::Exact { .. } => "applier",
        Applier::Custody { .. } => "custody-applier",
    };
    let ledger = Ledger {
        reservations: Arc::default(),
        changes: Arc::default(),
        demand: Arc::new(OnceLock::new()),
        reads,
        nudge: tap.nudger(),
        writer: Arc::clone(&writer),
        undecoded: Arc::new(Mutex::new(Undecoded::default())),
        started: Arc::new(OnceLock::new()),
        guards,
        breaches,
        contingent,
        parent_outcomes,
        declarations: Arc::new(AtomicU64::new(0)),
        cells,
    };
    let ops = ops.cloned();
    let running = ledger.clone();
    let handle = thread::Builder::new().name(name.to_owned()).spawn(move || {
        if let Err(reason) = apply(plane, running, tap, asked, ops, latency, &stop) {
            eprintln!("capture: {name}: {reason}");
            stop.trigger("applier_failed");
        }
    }).map_err(|err| format!("spawn {name}: {err}"))?;
    Ok((handle, ledger))
}

/// Restore on the reader thread. The tap is bounded and spills to the tape while
/// this runs. A read queued during restore is answered only at its requested cut.
fn apply(
    plane: Applier,
    ledger: Ledger,
    tap: Tap,
    asked: mpsc::Receiver<Read>,
    ops: Option<Ops>,
    latency: Arc<LatencyRegistry>,
    stop: &StopSignal,
) -> Result<(), String> {
    let writer = &ledger.writer;
    let blobs = writer.blob_store();
    let (mut publisher, store, restart) = match ops {
        Some(ops) => {
            let (publisher, store, restart) = restored(&writer.dir(), &ops, &blobs, tap.first().0, &plane)?;
            (publisher, Some((store, ops.carry_every)), restart)
        }
        None => (plane.fresh(blobs), None, None),
    };
    if let Some((ring, bytes, run_id)) = plane.ring() {
        publisher.ring(&ring, bytes, run_id, tap.first().0)
            .map_err(|err| format!("create bus ring {}: {err}", ring.display()))?;
    }
    // A standalone fold has no separate custody owner. Split capture
    // seeds its cells only at the complete pre-run custody prefix below.
    if matches!(plane, Applier::Exact { separate_custody: false, .. }) {
        if let Some(cells) = ledger.cells() {
            for (origin, state) in publisher.folded().view.origin_states() {
                cells.origin(&origin, state.epoch, state.in_maintenance)
                    .map_err(|error| format!("restore {origin} in market cells: {error}"))?;
            }
        }
    }
    let (steps, marks, keeping, progress) = match store {
        Some((store, every)) => {
            let (steps, taken) = mpsc::sync_channel(STORE_QUEUE);
            let progress = Progress::at(publisher.taken());
            let shared = progress.clone();
            let keeping = thread::Builder::new().name("ops".to_owned())
                .spawn(move || keep(store, taken, shared))
                .map_err(|err| format!("spawn the ops store: {err}"))?;
            let marks = Marks::new(every.get());
            let feed = StoreFeed::new(steps, progress.clone(), Arc::clone(&marks.carry_now));
            (Some(feed), Some(marks), Some(keeping), Some(progress))
        }
        None => (None, None, None, None),
    };
    let _ = ledger.started.set(Started { restart, progress });
    let metric = match plane {
        Applier::Exact { .. } => STAMP_TO_VIEW,
        Applier::Custody { .. } => "stamp_to_custody",
    };
    let lag = Lag { metric, registry: latency, series: BTreeMap::new() };
    let outcome = match plane {
        Applier::Exact { separate_custody, cells, .. } => follow(
            &mut publisher, writer, tap, &asked, lag, &ledger.undecoded, steps, marks,
            ledger.guards, cells, !separate_custody, &ledger.declarations, stop,
        ),
        Applier::Custody { .. } => follow_custody(
            &mut publisher, writer, tap, &asked, lag, &ledger.undecoded, steps, marks,
            ledger.cells.clone().map(CellMarks::custody), &ledger, stop,
        ),
    };
    drop(asked);
    if let Some(thread) = keeping {
        thread.join().map_err(|_| "the ops store thread panicked".to_owned())?;
    }
    outcome
}

/// Publish a projection only for a walk the custody publisher just certified.
/// Issuance is part of the chained step. No private account row enters the catalog.
fn project_history(writer: &TapeWriter, publisher: &Publisher, row: &Published) -> Result<(), String> {
    for op in &row.step.transition.ops {
        if let view::Op::HistoryCoverage { origin, through, .. } = op {
            let proof = view::custody::CatalogRetention {
                origin: origin.clone(),
                through: *through,
                custody_cut: row.step.cut() + 1,
                custody_chain: row.chain,
                pins: publisher.view().retention_pins(origin),
            };
            writer.ingest(clock::now(), intake::pin::retention(&proof), tape::retention::StorageClass::Custody)
                .map_err(|e| format!("record custody history prefix for {origin}: {e}"))?;
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn follow_custody(
    publisher: &mut Publisher,
    writer: &TapeWriter,
    mut tap: Tap,
    asked: &mpsc::Receiver<Read>,
    mut lag: Lag,
    undecoded: &Mutex<Undecoded>,
    mut store: Option<StoreFeed>,
    mut marks: Option<Marks>,
    mut origins: Option<CellMarks>,
    ledger: &Ledger,
    stop: &StopSignal,
) -> Result<(), String> {
    let mut waiting: Vec<Read> = Vec::new();
    let retry = std::cell::Cell::new(false);
    // Custody's view holds every RFQ and every pool as they arrive, so what they ask of the
    // sockets (an RFQ's leg books) and what is told of the pools follows the tape as custody does,
    // never behind the exact fold.
    let mut pools = crate::pools::PoolWatch::default();
    let answer_custody = |waiting: &mut Vec<Read>, publisher: &Publisher| {
        retry.set(false);
        // Only a dependency change schedules a proof refresh.
        if let Some(grants) = ledger.reservations.get() {
            retry.set(!crate::orders::prepare::reconcile(publisher.folded(), grants, &ledger.changes));
        }
        if !retry.get() {
            ledger.contingent.flush(publisher.view());
        }
        let taken = publisher.taken();
        if waiting.iter().all(|read| read.through > taken) {
            return;
        }
        let folded = publisher.folded();
        for read in std::mem::take(waiting) {
            if read.through <= taken {
                match read.run {
                    Run::View(run) => run(&folded.view),
                    Run::Folded(run) => run(folded),
                    Run::Pin { reply, .. } => {
                        let _ = reply.send(Err("extract_pin requires catalog ledger".to_owned()));
                    }
                }
            } else {
                waiting.push(read);
            }
        }
    };
    let mut apply_one = |env: &Envelope, live: bool, publisher: &mut Publisher, store: &mut Option<StoreFeed>| -> Result<(), String> {
        let step = publisher
            .take(env)
            .map_err(|err| format!("custody fold {:?}: {err}", env.seq))?;
        if live {
            lag.record(env);
        }
        // A receipt custody's plane does not read has no step: nothing to note, and the store is
        // current through it once it holds the steps before it.
        let Some(published) = step else {
            if let Some(feed) = store.as_mut() {
                // A carried checkpoint due here goes in at the store's last step.
                if let Some(ref mut m) = marks {
                    if m.due(env) {
                        let mut buf = Vec::new();
                        if publisher.fold().carried(&mut buf).is_ok()
                            && report_hand(feed.carry_at_last(buf, publisher.taken()), "custody's ops store")
                        {
                            *store = None;
                            return Ok(());
                        }
                    }
                }
                feed.pass(publisher.taken());
            }
            return Ok(());
        };
        if live {
            if let Some(origins) = &mut origins {
                origins.apply_custody(publisher.view(), &published.step.transition);
            }
        }
        ledger.changes.advance(publisher.view(), &published.step.transition);
        ledger.contingent.note_delta(&published.step.transition);
        if live && !stop.is_stopped() {
            project_history(writer, publisher, &published)?;
        }
        if live {
            if let Some(feed) = ledger.demand.get() {
                if let Err(reason) = feed.publish(publisher.view(), &published.step.transition) {
                    if !stop.is_stopped() {
                        return Err(reason.to_owned());
                    }
                }
            }
        }
        for line in pools.after(publisher.view(), &published.step.transition, live) {
            eprintln!("capture: pool {line}");
        }
        undecoded
            .lock()
            .expect("undecoded poisoned")
            .note(env, published.step.decode_error.as_ref());
        if let Some(feed) = store.as_mut() {
            let count = Counted::of(publisher.fold().count(), &published.step.receipt);
            let mut carried = None;
            if let Some(ref mut m) = marks {
                if m.due(env) {
                    let mut buf = Vec::new();
                    if publisher.fold().carried(&mut buf).is_ok() {
                        carried = Some(buf);
                    }
                }
            }
            let cut = env.seq.0;
            if report_hand(feed.hand(Some((Arc::clone(&published), count)), carried, cut), "custody's ops store") {
                *store = None;
            }
        }
        Ok(())
    };

    // At a stop the fold folds on through the sequencer's end, as the exact fold's stage does, so
    // its ring and store hold every receipt the run took. Only a fold more than a publication
    // queue ([`STEP_QUEUE`]) behind the sequencer stops short, and then it takes nothing more:
    // what it leaves is on the tape, for the next run to catch up from, and no step it publishes
    // ever follows a receipt it has not folded.
    let drain = u64::try_from(STEP_QUEUE).expect("queue length fits u64");
    let far_behind = |at: Seq| -> Result<bool, String> {
        let behind = writer.next_seq().0.checked_sub(at.0)
            .ok_or_else(|| "custody's reader is ahead of the sequencer".to_owned())?;
        Ok(stop.is_stopped() && behind > drain)
    };

    // 1. Catch up through all custody-plane receipts already on disk before `tap.first()`,
    //    skipping rolling `seg_*` market-data segments (and post-activation catalog `ledger_*`
    //    segments) via `TapeReader::open_at_custody`.
    let first = tap.first().0;
    let mut abandoned = false;
    if publisher.taken() < first {
        let mut reader = TapeReader::open_at_custody(&writer.dir(), Seq(publisher.taken()))
            .map_err(|err| format!("open tape for custody catch-up: {err}"))?;
        while publisher.taken() < first {
            if far_behind(reader.next_seq())? {
                abandoned = true;
                break;
            }
            let Some(env) = reader
                .read_next()
                .map_err(|err| format!("read custody catch-up: {err}"))?
            else {
                break;
            };
            if env.seq.0 >= first {
                break;
            }
            apply_one(&env, false, publisher, &mut store)?;
            waiting.extend(asked.try_iter());
            answer_custody(&mut waiting, publisher);
        }
        if !abandoned && publisher.taken() < first {
            // Every remaining receipt in `[publisher.taken(), first)` was skipped by
            // `open_at_custody` because it lives in rolling `seg_*` or non-custody `ledger_*`.
            publisher.pass(first);
            if let Some(feed) = &mut store {
                feed.pass(first);
            }
        }
    }
    // The tap starts at this writer's Began. The checkpoint can be
    // earlier by arbitrarily many maintenance changes. Install the final
    // ordered prefix once, before any live receipt, without publishing a
    // historical change or allocating slots in historical encounter order.
    if !abandoned {
        if let Some(cells) = ledger.cells() {
            for (name, state) in publisher.view().origin_states() {
                cells
                    .origin(&name, state.epoch, state.in_maintenance)
                    .map_err(|e| format!("seed custody origins: {e}"))?;
            }
        }
    }
    waiting.extend(asked.try_iter());
    answer_custody(&mut waiting, publisher);

    // 2. Follow live receipts from `tap` (reading from disk on `Taken::Spilled` and rejoining).
    'follow: loop {
        if abandoned {
            break;
        }
        if far_behind(Seq(publisher.taken()))? {
            break;
        }
        // Real nudges precede receipts. A self-nudge on every failed lock
        // would starve the very WAL entries a waiting reader needs.
        let taken = if retry.get() {
            let Some(taken) = tap.try_take() else {
                thread::yield_now();
                waiting.extend(asked.try_iter());
                answer_custody(&mut waiting, publisher);
                continue;
            };
            taken
        } else {
            tap.take()
        };
        match taken {
            Taken::Receipt(env) => {
                apply_one(&env, true, publisher, &mut store)?;
                waiting.extend(asked.try_iter());
                answer_custody(&mut waiting, publisher);
            }
            Taken::Nudged => {
                waiting.extend(asked.try_iter());
                answer_custody(&mut waiting, publisher);
            }
            Taken::Spilled(at) => {
                tap.wait_archived(at).map_err(|err| format!("custody spill at {at:?}: {err}"))?;
                let mut reader = TapeReader::open_at_custody(&writer.dir(), at)
                    .map_err(|err| format!("reopen custody tape after spill at {at:?}: {err}"))?;
                let mut rejoin: Option<Seq> = None;
                loop {
                    if far_behind(reader.next_seq())? {
                        break 'follow;
                    }
                    if let Some(until) = rejoin {
                        if reader.next_seq() >= until {
                            publisher.pass(until.0);
                            if let Some(feed) = &mut store {
                                feed.pass(until.0);
                            }
                            break;
                        }
                    }
                    match reader
                        .read_next()
                        .map_err(|err| format!("read custody spill at {:?}: {err}", reader.next_seq()))?
                    {
                        Some(env) => {
                            if let Some(until) = rejoin {
                                if env.seq >= until {
                                    publisher.pass(until.0);
                                    if let Some(feed) = &mut store {
                                        feed.pass(until.0);
                                    }
                                    break;
                                }
                            }
                            apply_one(&env, true, publisher, &mut store)?;
                            waiting.extend(asked.try_iter());
                            answer_custody(&mut waiting, publisher);
                        }
                        None if rejoin.is_none() => {
                            let until = tap.rejoin();
                            rejoin = Some(until);
                            if until.0 > 0 {
                                tap.wait_archived(Seq(until.0 - 1))
                                    .map_err(|err| format!("custody spill rejoin archive at {}: {err}", until.0 - 1))?;
                            }
                            continue;
                        }
                        None => {
                            if let Some(until) = rejoin {
                                publisher.pass(until.0);
                                if let Some(feed) = &mut store {
                                    feed.pass(until.0);
                                }
                            }
                            break;
                        }
                    }
                }
            }
            Taken::Ended => break,
        }
    }
    waiting.extend(asked.try_iter());
    answer_custody(&mut waiting, publisher);
    if let Some(mut feed) = store {
        let mut bytes = Vec::new();
        publisher.fold().carried(&mut bytes).map_err(|err| err.to_string())?;
        report_hand(feed.carry_at_last(bytes, publisher.taken()), "custody's ops store");
    }
    Ok(())
}

/// Run every waiting read whose cut the fold has reached: each read of the view alone on the
/// fold's view as it stands, then the reads of the whole state, in the order they were asked, with
/// the lane's market lent to them once the lane holds every step the fold took.
fn answer(
    waiting: &mut Vec<Read>,
    publisher: &mut Publisher,
    lane: &MarketLane,
    to_publish: &mpsc::SyncSender<PublishMsg>,
    blobs: &BlobStore,
) {
    let taken = publisher.taken();
    if waiting.iter().all(|read| read.through > taken) {
        return;
    }
    // A read of the view alone runs on the fold's view as it stands; only reads of the whole
    // state wait for the lane, and are lent its market together.
    let mut lent = Vec::new();
    for read in std::mem::take(waiting) {
        if read.through > taken {
            waiting.push(read);
            continue;
        }
        match read.run {
            Run::View(run) => run(&publisher.fold().folded().view),
            Run::Folded(run) => lent.push(run),
            Run::Pin { requests, reply } => {
                let view = &publisher.fold().folded().view;
                let read_blob = |digest: &[u8; 32]| {
                    blobs.get_verified(digest).map_err(|err| format!("blob read: {err}"))
                };
                let mut pins = Vec::with_capacity(requests.len());
                for (origin, listing) in &requests {
                    let extracted = match view.extract_pin_listing(
                        origin,
                        listing,
                        [0u8; 32],
                        Some(&read_blob),
                    ) {
                        Ok(Some(pin)) => Ok(pin),
                        Ok(None) => Err(format!(
                            "catalog_unknown@{taken}:the catalog holds no declaration of this listing at its cut"
                        )),
                        Err(why) => Err(format!("catalog_unknown@{taken}:its pin cannot be read whole: {why}")),
                    };
                    pins.push(extracted);
                }
                let (chain_tx, chain_rx) = mpsc::sync_channel(1);
                let result = if to_publish.send(PublishMsg::Chain(chain_tx)).is_ok() {
                    Ok((taken, pins, chain_rx))
                } else {
                    Err("catalog_publication_stopped".to_owned())
                };
                let _ = reply.send(result);
            }
        }
    }
    if lent.is_empty() {
        return;
    }
    publisher.read_with_market(lane, |folded| {
        for run in lent {
            run(folded);
        }
    });
}

// classified(measured_machine): checkpoint timer fires every 30 s; emitting a 75 KiB carried mark every 20 s keeps catalog checkpoints within one timer tick
const CARRY_MAX_AGE: std::time::Duration = std::time::Duration::from_secs(20);

/// When the session stage hands over its session for a carried checkpoint: at the first receipt
/// after `every` since the last one, after `CARRY_MAX_AGE`, and at every `Stopped`. A carried
/// checkpoint is small and written by the store's thread in order.
struct Marks {
    every: u64,
    since: u64,
    last: std::time::Instant,
    /// Set when the store resumes after a gap ([`StoreFeed::hand`]): a carried checkpoint is taken
    /// at the next receipt, so a restart and the checkpointer go on past the gap from there.
    carry_now: Arc<AtomicBool>,
}

impl Marks {
    fn new(every: u64) -> Marks {
        Marks { every, since: 0, last: std::time::Instant::now(), carry_now: Arc::new(AtomicBool::new(false)) }
    }

    /// Whether a carried checkpoint is to be taken at the receipt just read: every `every`
    /// receipts, after `CARRY_MAX_AGE`, at every `Stopped`, and at once when the store asks after
    /// a gap.
    fn due(&mut self, env: &Envelope) -> bool {
        self.since += 1;
        let stopped = matches!(env.record, Record::Stopped { .. });
        let asked = self.carry_now.swap(false, Ordering::AcqRel);
        let aged = self.last.elapsed() >= CARRY_MAX_AGE;
        if !stopped && !asked && !aged && self.since < self.every {
            return false;
        }
        self.since = 0;
        self.last = std::time::Instant::now();
        true
    }

    /// The session encoded after it read `env`, when a carried checkpoint is to be taken there.
    fn at(&mut self, env: &Envelope, session: &Session) -> Option<Vec<u8>> {
        if !self.due(env) {
            return None;
        }
        let mut bytes = Vec::new();
        session.encode(&mut bytes);
        Some(bytes)
    }
}

/// What the session stage hands the fold, in the sequencer's order.
enum Staged {
    /// A receipt, with the session's reading of it; `live` when the sequencer published it in
    /// this run rather than the tape holding it from before. `session` is the session after it
    /// read the receipt, where a carried checkpoint is to be taken there.
    Receipt {
        env: Arc<Envelope>,
        sessioned: Box<Sessioned>,
        live: bool,
        session: Option<Vec<u8>>,
    },
    /// A read was asked: the fold collects it.
    Nudged,
    /// Every receipt before this one has been read, and none since the last receipt handed on is
    /// the fold's: each was a frame of the market alone ([`intake::split`]). Sent once the stage
    /// has handed on everything it read before them, so the fold holds every receipt before it.
    Passed(u64),
    /// The session after the last receipt handed on, to carry at a partial stop.
    Ended(Option<Vec<u8>>),
    /// The stage could not go on.
    Failed(String),
}

#[allow(clippy::too_many_arguments)]
fn follow(
    publisher: &mut Publisher,
    writer: &TapeWriter,
    tap: Tap,
    asked: &mpsc::Receiver<Read>,
    mut lag: Lag,
    undecoded: &Mutex<Undecoded>,
    store: Option<StoreFeed>,
    marks: Option<Marks>,
    guards: Arc<GuardBook>,
    cells: Arc<Cells>,
    origins: bool,
    declarations: &AtomicU64,
    stop: &StopSignal,
) -> Result<(), String> {
    let note = |env: &Envelope, refused: Option<&codec::DecodeError>| {
        if refused.is_some() || matches!(env.record, Record::Began { .. }) {
            let mut noted = undecoded.lock().expect("undecoded poisoned");
            noted.note(env, refused);
        }
    };
    // Five stages, each in the sequencer's order where order matters: a pool decodes the frames
    // that read alone, as many at once as the machine runs (`intake::predecode`); one thread
    // reads every receipt through the session decoder in sequence (`intake::Session`); this
    // thread applies each reading's ledger halves to the one state and hands its step on; one
    // thread links each step into the chain, writes it to the ring and gives it to the store
    // (`intake::bus::Publication`); and one applies each published step's market halves to the
    // one market (`intake::lane`). No book frame is applied on this thread, and no step is
    // encoded or hashed here. Readings of the state run here, between two receipts, with the
    // lane's market lent to the state once the lane holds every step this thread took.
    let session = publisher.take_session();
    let pool = Pool::new().map_err(|err| format!("start the decoders: {err}"))?;
    let (staged, readings) = mpsc::sync_channel::<Staged>(pool.width());
    let dir = writer.dir();
    // The fold reads the tape from where it stands: its first record, or where the store left it.
    let from = Seq(publisher.taken());
    let lane = publisher.hand_market_to_lane();
    let first = tap.first().0;
    let mut publication = publisher.publication();
    let to_lane = publication.local(STEP_QUEUE);
    let storing = store.is_some();
    let blobs = writer.blob_store();
    let (to_publish, publishing) = mpsc::sync_channel::<PublishMsg>(STEP_QUEUE);
    thread::scope(|scope| {
        let stage = thread::Builder::new()
            .name("session".to_owned())
            .spawn_scoped(scope, move || {
                if let Err(reason) = read_ahead(session, &pool, writer, &dir, from, tap, &staged, marks, stop) {
                    // The fold is told why; if it is gone there is no one to tell.
                    let _ = staged.send(Staged::Failed(reason));
                }
            })
            .map_err(|err| format!("start the session stage: {err}"))?;
        let applying = &lane;
        let cells_seed = Arc::clone(&cells);
        guards.use_authoritative_declarations();
        let guards_fold = Arc::clone(&guards);
        let laning = thread::Builder::new()
            .name("market-lane".to_owned())
            .spawn_scoped(scope, move || {
                let mut guard = Some(guards);
                let mut marks = Some(cells);
                while let Ok(published) = to_lane.recv() {
                    let step = &published.step.transition;
                    // Historical steps still build the market used by the
                    // exact fold. Only current deliveries reach the new cells.
                    if step.cut >= first {
                        if let Some(book) = guard.take() {
                            applying.guard_with(book);
                        }
                        if let Some(c) = marks.take() {
                            applying.publish_market_marks(c, origins);
                        }
                    }
                    applying.apply(step);
                }
                applying.end();
            })
            .map_err(|err| format!("start the market lane: {err}"))?;
        let publish = thread::Builder::new()
            .name("publish".to_owned())
            .spawn_scoped(scope, move || -> Result<(Publication, Option<StoreFeed>), String> {
                let mut store = store;
                for msg in publishing {
                    let step = match msg {
                        PublishMsg::Pass { through } => {
                            publication.pass(through);
                            if let Some(feed) = &store {
                                feed.pass(through);
                            }
                            continue;
                        }
                        PublishMsg::Chain(reply) => {
                            let _ = reply.send(publication.chain());
                            continue;
                        }
                        PublishMsg::Step(step) => step,
                    };
                    let ToPublish { receipt, outcome, counted, handed } = *step;
                    let cut = outcome.transition.cut;
                    let published = publication
                        .publish(receipt, outcome)
                        .map_err(|err| format!("publish {cut}: {err}"))?;
                    // The store never holds publication back: one that has fallen too far behind
                    // takes nothing until it has caught up and then resumes past a gap, and one
                    // whose thread has stopped takes nothing more. Publication goes on.
                    if let Some(feed) = &mut store {
                        let step = counted.map(|count| (Arc::clone(&published), count));
                        let carried = match handed {
                            Some(ToStore::Carried { carried, .. }) => Some(carried),
                            Some(ToStore::Step(..) | ToStore::Resumed(..)) | None => None,
                        };
                        if report_hand(feed.hand(step, carried, cut), "the ops store") {
                            store = None;
                        }
                    }
                }
                publication.end_locals();
                Ok((publication, store))
            })
            .map_err(|err| format!("start the publication: {err}"))?;
        let mut waiting = Vec::new();
        let ended = loop {
            match readings.recv() {
                Ok(Staged::Receipt {
                    env,
                    sessioned,
                    live,
                    session,
                }) => {
                    if live && env.seq.0 == first {
                        for (registry, code) in publisher.view().ended_listings() {
                            cells_seed.end_listing(registry, code);
                        }
                    }
                    let (receipt, outcome) = match publisher.take_sessioned_unpublished(&env, *sessioned) {
                        Ok(taken) => taken,
                        Err(err) => break Err(format!("fold {:?}: {err}", env.seq)),
                    };
                    let mut saw_declaration = false;
                    let mut decl_updates = Vec::new();
                    let check_live_decl = outcome.transition.cut >= first;
                    let view = publisher.view();
                    for op in &outcome.transition.ops {
                        if let view::Op::Apply { event, .. } = op {
                            if let view::Event::ListingDeclared { listing, .. } = event {
                                saw_declaration = true;
                                if check_live_decl {
                                    let decl_key = view::declaration_key(b'L', listing.id());
                                    if let Some(digest) = view.semantic_declared(&decl_key) {
                                        decl_updates.push((decl_key, digest));
                                    }
                                }
                            } else if let view::Event::AgreementTerms { agreement, .. } = event {
                                saw_declaration = true;
                                if check_live_decl {
                                    let decl_key = view::declaration_key(b'A', agreement.id());
                                    if let Some(digest) = view.semantic_declared(&decl_key) {
                                        decl_updates.push((decl_key, digest));
                                    }
                                }
                            } else if matches!(event, view::Event::SourceServed { .. }) {
                                saw_declaration = true;
                            }
                        }
                    }
                    if saw_declaration {
                        declarations.fetch_add(1, Ordering::Release);
                    }
                    if !decl_updates.is_empty() {
                        guards_fold.observe_declarations(&decl_updates, outcome.transition.cut);
                    }
                    let counted = storing.then(|| Counted::of(publisher.fold().count(), &receipt));
                    let handed = match session {
                        Some(session) if storing => {
                            let mut carried = Vec::new();
                            match publisher.fold().carried_with(&session, &mut carried) {
                                Ok(()) => Some(ToStore::Carried {
                                    cut: outcome.transition.cut,
                                    through: env.seq.0 + 1,
                                    carried,
                                }),
                                Err(elsewhere) => {
                                    eprintln!("capture: no checkpoint at {:?}: {elsewhere}", env.seq);
                                    None
                                }
                            }
                        }
                        Some(_) | None => None,
                    };
                    if live {
                        lag.record(&env);
                    }
                    note(&env, outcome.decode_error.as_ref());
                    if to_publish
                        .send(PublishMsg::Step(Box::new(ToPublish { receipt, outcome, counted, handed })))
                        .is_err()
                    {
                        break Err("the publication thread stopped".to_owned());
                    }
                    // Every read whose cut the fold has reached is answered before anything
                    // waits: a read collected earlier may need no receipt not yet folded. Reads
                    // asked since the last receipt are collected here too, so one is answered
                    // within a receipt of being asked however long the fold has been without
                    // a nudge (a restart's catch-up, a stream that never pauses).
                    waiting.extend(asked.try_iter());
                    answer(&mut waiting, publisher, &lane, &to_publish, &blobs);
                }
                Ok(Staged::Nudged) => {
                    waiting.extend(asked.try_iter());
                    answer(&mut waiting, publisher, &lane, &to_publish, &blobs);
                }
                Ok(Staged::Passed(through)) => {
                    publisher.pass(through);
                    // A pass must follow the steps it covers on the publication queue.
                    if to_publish.send(PublishMsg::Pass { through }).is_err() {
                        break Err("the publication thread stopped".to_owned());
                    }
                    waiting.extend(asked.try_iter());
                    answer(&mut waiting, publisher, &lane, &to_publish, &blobs);
                }
                Ok(Staged::Ended(session)) => break Ok(session),
                Ok(Staged::Failed(reason)) => break Err(reason),
                Err(mpsc::RecvError) => break Err("the session stage ended unannounced".to_owned()),
            }
        };
        // The stage ends once it has nothing to hand on or no one to hand it to; publication
        // once it has published every step it was handed, and the lane once it has applied them.
        drop(readings);
        drop(to_publish);
        let staged_end = stage.join().map_err(|_| "the session stage panicked".to_owned());
        let published = match publish.join() {
            Ok(published) => published,
            Err(_) => Err("the publication thread panicked".to_owned()),
        };
        let laned = laning.join().map_err(|_| "the market lane panicked".to_owned());
        publisher.take_market_back();
        let (publication, store) = published?;
        publisher.rejoin(publication);
        laned?;
        staged_end?;
        if let (Some(mut feed), Some(session)) = (store, ended?) {
            let mut bytes = Vec::new();
            publisher.fold().carried_with(&session, &mut bytes).map_err(|err| err.to_string())?;
            report_hand(feed.carry_at_last(bytes, publisher.taken()), "the ops store");
        }
        Ok(())
    })
}

/// Where the session stage reads its next receipts.
enum Source {
    /// The tape on disk: what it held when this run began, or what the tap stopped holding when
    /// the fold fell its window behind. `until` is where the tap takes over again: the run's first
    /// record, or the receipt the tap rejoined at, `None` until the reader is level with the disk.
    Tape { reader: Box<TapeReader>, until: Option<Seq> },
    /// The sequencer's tap.
    Tap,
}

/// The session stage: read the tape this run found from `from`, then the sequencer's receipts,
/// each in order through `session`, with the pool decoding ahead the frames that read alone.
/// Because `read_ahead` serves only `SessionPlane::Exact` / `SessionPlane::Catalog` (and
/// `codec::frame_storage_class` places only `Plane::Market`-only inbound frames into rolling
/// `seg_*` segments), tape catch-up and spill recovery open `TapeReader::open_at_permanent`
/// directly — skipping tens of gigabytes of rolling L2 `seg_*.zst` files while advancing
/// `Staged::Passed` identically past trailing rolling intervals.
#[allow(clippy::too_many_arguments)]
fn read_ahead(
    mut session: Session,
    pool: &Pool,
    writer: &TapeWriter,
    dir: &std::path::Path,
    from: Seq,
    mut tap: Tap,
    staged: &mpsc::SyncSender<Staged>,
    mut marks: Option<Marks>,
    stop: &StopSignal,
) -> Result<(), String> {
    let mut window: VecDeque<(Arc<Envelope>, Pending, bool)> = VecDeque::new();
    let first = tap.first();
    let open = |at: Seq| {
        TapeReader::open_at_permanent(dir, at)
            .map(Box::new)
            .map_err(|err| format!("open the tape at {at:?}: {err}"))
    };
    // Open only once the archive has flushed the first receipt missing from the tap.
    let reopen = |tap: &Tap, at: Seq| {
        tap.wait_archived(at).map_err(|err| format!("catalog spill at {at:?}: {err}"))?;
        eprintln!("capture: the fold is a window behind the sequencer at {at:?}: it reads the tape from there");
        open(at)
    };
    // A run without a checkpoint store publishes its close fence when the
    // remaining steps fit the bounded publication queue. With a store the
    // decoder window suffices, since the next run can resume a partial cut.
    let drain = if marks.is_some() { pool.width() } else { STEP_QUEUE };
    let mut hand = |env: Arc<Envelope>, sessioned: Sessioned, live: bool, session: &Session| {
        let at = match &mut marks {
            Some(marks) => marks.at(&env, session),
            None => None,
        };
        staged.send(Staged::Receipt {
            env,
            sessioned: Box::new(sessioned),
            live,
            session: at,
        })
    };
    // What was on the tape when this run began, up to the run's first record; then the
    // sequencer's receipts, and the tape again wherever the tap stopped holding them.
    let mut source = Source::Tape {
        reader: open(from)?,
        until: Some(first),
    };
    let mut ended = false;
    // One past the last receipt read and passed (a frame of the market alone) since the last
    // receipt handed on: the fold is told once the stage has nothing left to hand it.
    let mut passed: Option<u64> = None;
    loop {
        if stop.is_stopped() {
            let behind = match &source {
                Source::Tape { reader, .. } => writer.next_seq().0.checked_sub(reader.next_seq().0)
                    .ok_or_else(|| "tape reader is ahead of the sequencer".to_owned())?,
                Source::Tap => u64::try_from(tap.behind()).expect("tap length fits u64"),
            };
            ended |= behind > u64::try_from(drain).expect("queue length fits u64");
        }
        // Hand the decoders what the source has now, without waiting for more.
        let mut dry = false;
        // A continuous burst of market-only frames fills no decoder slots. Bound
        // each read-ahead turn by receipts too, so waiting reads see that progress.
        let mut remaining = pool.width();
        while window.len() < pool.width() && remaining > 0 && !ended && !dry {
            remaining -= 1;
            // Drain through each change of reader bindings before placing or predecoding
            // the next frame. A skipped frame cannot be recovered by the session decoder.
            if let Some((last, _, _)) = window.back() {
                if matches!(last.record, Record::Began { .. } | Record::Stopped { .. })
                    || matches!(&last.record, Record::Frame { channel, .. } if channel == codec::DECLARATIONS)
                {
                    break;
                }
            }
            match &mut source {
                Source::Tape { reader, until } => {
                    let at = reader.next_seq();
                    if let Some(bound) = *until {
                        if at >= bound {
                            if passed.is_none_or(|p| p < bound.0) {
                                passed = Some(bound.0);
                            }
                            source = Source::Tap;
                            continue;
                        }
                    }
                    let next = reader
                        .read_next()
                        .map_err(|err| format!("read the tape at {at:?}: {err}"))?;
                    match next {
                        Some(env) => {
                            if let Some(bound) = *until {
                                if env.seq >= bound {
                                    if passed.is_none_or(|p| p < bound.0) {
                                        passed = Some(bound.0);
                                    }
                                    source = Source::Tap;
                                    continue;
                                }
                            }
                            // A frame placed on the market alone is its socket's, never the fold's.
                            if !session.reads(&env) {
                                passed = Some(env.seq.0 + 1);
                                continue;
                            }
                            let live = env.seq >= first;
                            let env = Arc::new(env);
                            let pending = pool.submit(Arc::clone(&env), session.codecs());
                            window.push_back((env, pending, live));
                        }
                        // Level with what the archive has written: rejoin the tap and ensure all
                        // permanent records before `bound` are flushed before transitioning.
                        None if until.is_none() => {
                            let bound = tap.rejoin();
                            *until = Some(bound);
                            if bound.0 > 0 {
                                tap.wait_archived(Seq(bound.0 - 1)).map_err(|err| {
                                    format!("catalog spill rejoin archive at {}: {err}", bound.0 - 1)
                                })?;
                            }
                            continue;
                        }
                        // Every remaining receipt in `[at, bound)` was skipped by
                        // `open_at_permanent` because it lives in rolling `seg_*` segments.
                        None => {
                            if let Some(bound) = *until {
                                if passed.is_none_or(|p| p < bound.0) {
                                    passed = Some(bound.0);
                                }
                            }
                            source = Source::Tap;
                            continue;
                        }
                    }
                }
                Source::Tap => match tap.try_take() {
                    Some(Taken::Receipt(env)) => {
                        if session.reads(&env) {
                            let pending = pool.submit(Arc::clone(&env), session.codecs());
                            window.push_back((env, pending, true));
                        } else {
                            passed = Some(env.seq.0 + 1);
                        }
                    }
                    Some(Taken::Nudged) => {
                        if staged.send(Staged::Nudged).is_err() {
                            return Ok(());
                        }
                    }
                    Some(Taken::Spilled(at)) => {
                        source = Source::Tape {
                            reader: reopen(&tap, at)?,
                            until: None,
                        };
                    }
                    Some(Taken::Ended) => ended = true,
                    None => dry = true,
                },
            }
        }
        if let Some((env, pending, live)) = window.pop_front() {
            if passed.is_some_and(|through| through <= env.seq.0) {
                passed = None;
            }
            let sessioned = session.take(&env, false, pending.wait());
            if hand(env, sessioned, live, &session).is_err() {
                return Ok(());
            }
            continue;
        }
        // Everything read is handed on: the receipts passed since are none of the fold's.
        if let Some(through) = passed.take() {
            if staged.send(Staged::Passed(through)).is_err() {
                return Ok(());
            }
        }
        if ended {
            let carry = marks.map(|_| {
                let mut bytes = Vec::new();
                session.encode(&mut bytes);
                bytes
            });
            let _ = staged.send(Staged::Ended(carry));
            return Ok(());
        }
        // Nothing to hand on: wait for the source.
        match &mut source {
            Source::Tap => match tap.take() {
                Taken::Receipt(env) => {
                    if session.reads(&env) {
                        let pending = pool.submit(Arc::clone(&env), session.codecs());
                        window.push_back((env, pending, true));
                    } else {
                        passed = Some(env.seq.0 + 1);
                    }
                }
                Taken::Nudged => {
                    if staged.send(Staged::Nudged).is_err() {
                        return Ok(());
                    }
                }
                Taken::Spilled(at) => {
                    source = Source::Tape {
                        reader: reopen(&tap, at)?,
                        until: None,
                    };
                }
                Taken::Ended => ended = true,
            },
            Source::Tape { .. } => {}
        }
    }
}

#[cfg(test)]
mod seed;

#[cfg(test)]
mod tests {
    use super::*;
    use tape::clock::Stamp;
    use tape::record::Direction;

    fn frame(seq: u64, origin: &str) -> Envelope {
        Envelope {
            seq: Seq(seq),
            stamp: Stamp { wall_ns: 0, monotonic_ns: 0 },
            record: Record::Frame {
                stream_id: 1,
                origin: origin.to_owned(),
                channel: "ws".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 1,
                payload: b"{".to_vec(),
            },
        }
    }

    #[test]
    fn a_refused_receipt_is_its_own_origins_gap_until_the_next_run() {
        let refused = |origin: &str, detail: &str| codec::DecodeError::new(origin, "ws", detail);
        let mut noted = Undecoded::default();
        noted.note(&frame(4, "kalshi"), None);
        assert!(noted.of("kalshi").is_none());
        noted.note(&frame(5, "kalshi"), Some(&refused("kalshi", "first")));
        noted.note(&frame(6, "kalshi"), Some(&refused("kalshi", "second")));
        // The first refused receipt is the witness, and it is kalshi's alone.
        let gap = noted.of("kalshi").expect("kalshi's gap");
        assert_eq!((gap.seq, gap.reason.as_str()), (Seq(5), "first"));
        assert!(noted.of("coinbase").is_none());
        // A run boundary starts every feed afresh.
        let began = Envelope {
            seq: Seq(7),
            stamp: Stamp { wall_ns: 0, monotonic_ns: 0 },
            record: Record::Began {
                run_id: 1,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            },
        };
        noted.note(&began, None);
        assert_eq!(noted, Undecoded::default());
    }

    /// The ops store never holds the fold back. Handed more than its queue holds, it stops taking
    /// steps after the last it took; behind, it takes none until its thread has stored that one;
    /// then it resumes at the step in hand, in one message with the gap it leaves, and the fold is
    /// asked for a carried checkpoint there. A store that stopped on a carried checkpoint after
    /// taking its step resumes at the next step with no gap; one whose thread has gone ends. The
    /// queues here hold two and one; capture's holds [`STORE_QUEUE`].
    #[test]
    fn a_store_behind_takes_nothing_until_caught_up_then_resumes_past_a_gap() {
        let mut publisher = Publisher::new(intake::Fold::new());
        let steps: Vec<(Arc<Published>, Counted)> = (0..6u64)
            .map(|seq| {
                let env = Envelope {
                    seq: Seq(seq),
                    stamp: Stamp { wall_ns: seq, monotonic_ns: seq },
                    record: Record::Began {
                        run_id: seq,
                        monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                        binary_sha256: [0; 32],
                    },
                };
                let published = publisher.take(&env).expect("fold a run's start").expect("every fold reads a run's start");
                let count = Counted::of(publisher.fold().count(), &published.step.receipt);
                (published, count)
            })
            .collect();
        let read = |message: ToStore| match message {
            ToStore::Step(published, _) => ("step", published.step.cut()),
            ToStore::Resumed(published, _) => ("resumed", published.step.cut()),
            ToStore::Carried { cut, .. } => ("carried", cut),
        };

        let (sender, taken) = mpsc::sync_channel(2);
        let progress = Progress::at(0);
        let stored = Arc::clone(&progress.stored);
        let carry_now = Arc::new(AtomicBool::new(false));
        let mut feed = StoreFeed::new(sender, progress.clone(), Arc::clone(&carry_now));
        assert_eq!(feed.hand(Some(steps[0].clone()), None, 0), Handed::Taken);
        assert_eq!(feed.hand(Some(steps[1].clone()), None, 1), Handed::Taken);
        assert_eq!(feed.hand(Some(steps[2].clone()), None, 2), Handed::Stopped { since: Some(1) });
        assert_eq!(feed.hand(Some(steps[3].clone()), None, 3), Handed::Skipped, "behind, before its thread stored what it took");
        assert_eq!(taken.try_iter().map(read).collect::<Vec<_>>(), vec![("step", 0), ("step", 1)]);
        feed.pass(4);
        stored.store(2, Ordering::Release);
        assert_eq!(feed.progress.through(), 2, "passing a receipt cannot bridge a dropped step");
        assert_eq!(feed.hand(Some(steps[4].clone()), Some(Vec::new()), 4), Handed::Resumed { at: 4, after: Some(1) });
        assert!(carry_now.load(Ordering::Acquire), "the fold is asked for a carried checkpoint past the gap");
        assert_eq!(taken.try_iter().map(read).collect::<Vec<_>>(), vec![("resumed", 4), ("carried", 4)]);
        assert_eq!(feed.hand(Some(steps[5].clone()), None, 5), Handed::Taken);

        let (sender, taken) = mpsc::sync_channel(1);
        let progress = Progress::at(0);
        let stored = Arc::clone(&progress.stored);
        let mut feed = StoreFeed::new(sender, progress, Arc::new(AtomicBool::new(false)));
        assert_eq!(feed.hand(Some(steps[0].clone()), Some(Vec::new()), 0), Handed::Stopped { since: Some(0) });
        assert_eq!(taken.try_iter().map(read).collect::<Vec<_>>(), vec![("step", 0)]);
        stored.store(1, Ordering::Release);
        assert_eq!(feed.hand(Some(steps[1].clone()), None, 1), Handed::Taken, "no step was skipped, so no gap");
        drop(taken);
        assert_eq!(feed.hand(Some(steps[2].clone()), None, 2), Handed::Ended);
    }

    /// A store is current through the receipts its fold passed over only once it holds every
    /// step the fold handed it before them; a step handed and not yet stored holds it at its last.
    /// A carried checkpoint due at a passed receipt goes in at the last step taken, once.
    #[test]
    fn a_store_is_current_through_passed_receipts_once_it_holds_the_steps_before_them() {
        let progress = Progress::at(0);
        progress.handed.store(5, Ordering::Release);
        progress.passed.store(9, Ordering::Release);
        assert_eq!(progress.through(), 0, "the step at 4 is not stored yet");
        progress.stored.store(5, Ordering::Release);
        assert_eq!(progress.through(), 9, "holding the step at 4, it is current through the receipts passed after it");
        progress.handed.store(11, Ordering::Release);
        assert_eq!(progress.through(), 9, "a later pending step cannot revoke a proven prefix");

        let mut publisher = Publisher::new(intake::Fold::new());
        let began = Envelope {
            seq: Seq(0),
            stamp: Stamp { wall_ns: 0, monotonic_ns: 0 },
            record: Record::Began { run_id: 0, monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(), binary_sha256: [0; 32] },
        };
        let published = publisher.take(&began).expect("fold a run's start").expect("every fold reads a run's start");
        let count = Counted::of(publisher.fold().count(), &published.step.receipt);
        let (sender, taken) = mpsc::sync_channel(4);
        let mut feed = StoreFeed::new(sender, Progress::at(0), Arc::new(AtomicBool::new(false)));
        assert_eq!(feed.carry_at_last(Vec::new(), 9), Handed::Skipped, "no step yet, so nothing to carry at");
        assert_eq!(feed.hand(Some((published, count)), None, 0), Handed::Taken);
        assert_eq!(feed.carry_at_last(Vec::new(), 9), Handed::Taken);
        assert_eq!(feed.carry_at_last(Vec::new(), 9), Handed::Skipped, "a step is carried once");
        let kinds: Vec<&str> = taken
            .try_iter()
            .map(|message| match message {
                ToStore::Step(..) => "step",
                ToStore::Resumed(..) => "resumed",
                ToStore::Carried { cut: 0, .. } => "carried at 0",
                ToStore::Carried { .. } => "carried elsewhere",
            })
            .collect();
        assert_eq!(kinds, vec!["step", "carried at 0"]);
    }

    /// A read of the view alone is answered on the fold as it stands while the market lane has
    /// applied nothing the fold took; a read of the whole state does not run until the lane holds
    /// every step the fold took, and then reads the same state.
    #[test]
    fn a_read_of_the_view_alone_is_answered_while_the_lane_is_behind() {
        let mut publisher = Publisher::new(intake::Fold::new());
        let began = Envelope {
            seq: Seq(0),
            stamp: Stamp { wall_ns: 0, monotonic_ns: 0 },
            record: Record::Began {
                run_id: 1,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            },
        };
        let published = publisher.take(&began).expect("fold the run's start").expect("every fold reads a run's start");
        let lane = MarketLane::new(view::Market::apart(), &publisher.fold().folded().view, 0);

        let (viewed, view_answer) = mpsc::sync_channel(1);
        let mut waiting = vec![Read {
            through: 1,
            run: Run::View(Box::new(move |view: &view::View| {
                let _ = viewed.send(view.cut_u64());
            })),
        }];
        let (to_publish, _publishing) = mpsc::sync_channel(4);
        let blobs = BlobStore::new(std::env::temp_dir().join(format!("semarb-applier-blobs-{}", std::process::id())));
        answer(&mut waiting, &mut publisher, &lane, &to_publish, &blobs);
        assert!(waiting.is_empty(), "the view read is still waiting");
        let cut = view_answer.try_recv().expect("the view read was answered with the lane behind");

        // Nothing at the next receipt is for this plane. The lane will never see it.
        publisher.pass(2);
        let (whole, whole_answer) = mpsc::sync_channel(1);
        waiting.push(Read {
            through: 2,
            run: Run::Folded(Box::new(move |folded: &view::Folded| {
                let _ = whole.send(folded.view.cut_u64());
            })),
        });
        thread::scope(|scope| {
            let answering = scope.spawn(|| answer(&mut waiting, &mut publisher, &lane, &to_publish, &blobs));
            assert!(
                matches!(whole_answer.recv_timeout(std::time::Duration::from_millis(200)), Err(mpsc::RecvTimeoutError::Timeout)),
                "a read of the whole state ran before the lane held the fold's step"
            );
            lane.apply(&published.step.transition);
            let result = whole_answer.recv_timeout(std::time::Duration::from_secs(2));
            lane.end();
            answering.join().expect("the fold's answer");
            assert_eq!(result, Ok(cut), "the lane need only hold the last published step");
        });
    }

    #[test]
    fn change_geometry_scales_with_production_bus_budget_and_keeps_test_rings_compact() {
        let small = Bus { ring: PathBuf::from("/tmp/test.ring"), bytes: 16 << 20 };
        assert_eq!(change_geometry_for_bus(None), None);
        assert_eq!(change_geometry_for_bus(Some(&small)), None);
        let prod_4g = Bus { ring: PathBuf::from("/dev/shm/prod.ring"), bytes: 4 << 30 };
        assert_eq!(
            change_geometry_for_bus(Some(&prod_4g)),
            Some((tape::shm::cells::LIVE_CHANGES, tape::shm::cells::LIVE_IMAGE_PAGES))
        );
        let prod_1g = Bus { ring: PathBuf::from("/dev/shm/prod1g.ring"), bytes: 1 << 30 };
        assert_eq!(
            change_geometry_for_bus(Some(&prod_1g)),
            Some((tape::shm::cells::LIVE_CHANGES, 1 << 23))
        );
    }

    #[test]
    fn read_ahead_skips_rolling_segments_and_passes_trailing_rolling_gap_to_first() {
        let dir = std::env::temp_dir().join(format!(
            "semarb-applier-perm-catchup-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        // Write a pre-existing tape with 1 permanent Began, 50 rolling market frames, 1 permanent
        // Stopped, and 50 MORE trailing rolling market frames before reopening live so
        // `open_at_permanent` hits EOF before `tap.first()`.
        {
            let seed =
                TapeWriter::open(&dir, tape::store::TapeConfig::unbounded()).expect("open seed tape");
            seed.append(Record::Began {
                run_id: 1,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("began");
            for i in 0..50u64 {
                seed.append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 0,
                        payload: format!("{{\"type\":\"orderbook_delta\",\"seq\":{i}}}").into_bytes(),
                    },
                    tape::retention::StorageClass::Rolling,
                )
                .expect("rolling frame 1");
            }
            seed.append(Record::Stopped {
                reason: "gap".to_owned(),
            })
            .expect("stopped");
            for i in 50..100u64 {
                seed.append_with_class(
                    Record::Frame {
                        stream_id: 1,
                        origin: "kalshi".to_owned(),
                        channel: "ws/v2".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 0,
                        payload: format!("{{\"type\":\"orderbook_delta\",\"seq\":{i}}}").into_bytes(),
                    },
                    tape::retention::StorageClass::Rolling,
                )
                .expect("rolling frame 2");
            }
            assert_eq!(seed.next_seq(), Seq(102));
        }

        let writer =
            Arc::new(TapeWriter::open_live(&dir, tape::store::TapeConfig::unbounded()).expect("live"));
        let tap = writer.tap(usize::MAX).expect("tap");
        assert_eq!(tap.first(), Seq(102));
        let stop = StopSignal::new();
        let (tx, rx) = mpsc::sync_channel::<Staged>(64);
        let pool = Pool::new().expect("pool");
        let mut fold =
            Fold::exact_with_blob_store(writer.blob_store()).for_plane(codec::Plane::Catalog);
        let session = fold.take_session();
        let dir_clone = dir.clone();
        let stop_clone = stop.clone();
        let writer_clone = Arc::clone(&writer);
        let jh = thread::spawn(move || {
            read_ahead(
                session,
                &pool,
                &writer_clone,
                &dir_clone,
                Seq(0),
                tap,
                &tx,
                None,
                &stop_clone,
            )
        });
        let mut saw_seqs = Vec::new();
        let mut saw_passed_first = false;
        for msg in &rx {
            match msg {
                Staged::Receipt { env, .. } => saw_seqs.push(env.seq.0),
                Staged::Passed(102) => {
                    saw_passed_first = true;
                    break;
                }
                Staged::Passed(_) | Staged::Nudged => {}
                Staged::Ended(_) => panic!("read_ahead ended before close"),
                Staged::Failed(err) => panic!("read_ahead failed: {err}"),
            }
        }
        assert!(saw_passed_first, "must pass trailing rolling gap cleanly up to tap.first()");
        assert_eq!(
            saw_seqs,
            vec![0, 51],
            "must read permanent catch-up records only, skipping all rolling frames"
        );
        writer.close("done").expect("close live writer");
        for msg in rx {
            match msg {
                Staged::Receipt { env, .. } => saw_seqs.push(env.seq.0),
                Staged::Ended(_) => break,
                Staged::Failed(err) => panic!("read_ahead failed after close: {err}"),
                Staged::Passed(_) | Staged::Nudged => {}
            }
        }
        jh.join().expect("join read_ahead").expect("read_ahead ok");
        assert_eq!(
            saw_seqs,
            vec![0, 51, 102],
            "must seamlessly hand off to live tap after skipping trailing rolling gap"
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    /// On restart (`first > 0`), `GuardBook` starts empty and never reconstructs partial standing
    /// declarations from raw post-restart polls: `applier::follow` feeds authoritative merged
    /// digests from `View::semantic_declared`. A post-restart partial-subset `rest/markets` poll
    /// must neither breach resting orders nor poison `check_semantic_pre_send`, whereas a real
    /// governing rule edit must breach immediately and fail pre-send closed.
    #[test]
    fn restart_cold_guard_book_preserves_merged_digest_on_partial_poll_and_breaches_on_rule_edit() {
        use exact::name::{Agreement, Scoped};
        use std::time::Duration;
        use tape::record::Direction;
        use tape::retention::StorageClass;
        use tape::store::TapeConfig;
        use view::SemanticGuard;

        let dir = std::env::temp_dir().join(format!(
            "semarb-applier-restart-guard-{}-{}",
            std::process::id(),
            clock::now().monotonic_ns
        ));
        let _ = std::fs::remove_dir_all(&dir);
        let sources_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
        let bundle =
            codec::provenance::load_scoped_bundle(&sources_dir, |origin| origin == "kalshi")
                .expect("kalshi bundle");
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"KXRST"));
        let decl_key = view::declaration_key(b'L', listing.id());
        let lx_key = view::scoped_key(listing.id());

        // Run 1: seed full merged listing (including `rules_primary`, `can_close_early`, and
        // `fractional_trading_enabled`) and close cleanly.
        let full_digest = {
            let writer =
                Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("run1 writer"));
            let stop = StopSignal::new();
            let running = spawn_run(
                &writer,
                None,
                None,
                1,
                &Arc::new(LatencyRegistry::new()),
                &stop,
            )
            .expect("run1 spawn_run");
            writer
                .append_durable(Record::Began {
                    run_id: 1,
                    monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                    binary_sha256: [0; 32],
                })
                .expect("run1 began");
            for source in &bundle.frames {
                writer
                    .append_with_class(
                        Record::Frame {
                            stream_id: 99,
                            origin: source.origin.clone(),
                            channel: source.channel.clone(),
                            account: String::new(),
                            direction: Direction::In,
                            kind: 200,
                            payload: source.payload.clone(),
                        },
                        StorageClass::Permanent,
                    )
                    .expect("bundle frame");
            }
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: "kalshi".to_owned(),
                        channel: "rest/events".to_owned(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: serde_json::json!({
                            "events": [{
                                "event_ticker": "EVRST",
                                "series_ticker": "KXRST",
                                "title": "Restart test event",
                                "markets": [{
                                    "ticker": "KXRST",
                                    "event_ticker": "EVRST",
                                    "title": "Restart test market",
                                    "rules_primary": "Original governing settlement text v1",
                                    "status": "active",
                                    "can_close_early": false,
                                    "fractional_trading_enabled": true,
                                    "price_ranges": [{
                                        "start": "0.0000",
                                        "end": "1.0000",
                                        "step": "0.0100"
                                    }]
                                }]
                            }]
                        })
                        .to_string()
                        .into_bytes(),
                    },
                    StorageClass::Permanent,
                )
                .expect("run1 full listing");
            let dk = decl_key.clone();
            let digest = running
                .catalog
                .1
                .now(move |folded| folded.view.semantic_declared(&dk))
                .expect("run1 sync")
                .expect("run1 merged digest");
            stop.trigger("run1_done");
            writer.close("run1_done").expect("run1 close");
            running.catalog.0.join().expect("run1 catalog join");
            running.custody.0.join().expect("run1 custody join");
            digest
        };

        // Run 2: restart on the same tape (`first > 0`, brand-new empty `GuardBook`).
        let writer =
            Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("run2 writer"));
        let stop = StopSignal::new();
        let running = spawn_run(
            &writer,
            None,
            None,
            2,
            &Arc::new(LatencyRegistry::new()),
            &stop,
        )
        .expect("run2 spawn_run");
        let guards = Arc::clone(running.catalog.1.guards());
        let breaches = running
            .catalog
            .1
            .take_guard_breaches()
            .expect("guard breach receiver");
        writer
            .append_durable(Record::Began {
                run_id: 2,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
                binary_sha256: [0; 32],
            })
            .expect("run2 began");
        for source in &bundle.frames {
            writer
                .append_with_class(
                    Record::Frame {
                        stream_id: 99,
                        origin: source.origin.clone(),
                        channel: source.channel.clone(),
                        account: String::new(),
                        direction: Direction::In,
                        kind: 200,
                        payload: source.payload.clone(),
                    },
                    StorageClass::Permanent,
                )
                .expect("run2 bundle frame");
        }
        let dk = decl_key.clone();
        let (restored_cut, restored_digest) = running
            .catalog
            .1
            .now(move |folded| (folded.view.cut_u64(), folded.view.semantic_declared(&dk)))
            .expect("run2 initial sync");
        let restored_digest = restored_digest.expect("run2 restored digest");
        assert_eq!(restored_digest, full_digest);
        let decls_before_partial = running.catalog.1.declaration_epoch();

        let guard = SemanticGuard {
            declarations: vec![(decl_key.clone(), full_digest)],
            open_listings: vec![lx_key.clone()],
            sources: Vec::new(),
            valid_until_ns: None,
            sem_gens: Vec::new(),
        };
        guards.register_semantic(
            "ord-restart-survive".to_owned(),
            "kalshi".to_owned(),
            "acct-1".to_owned(),
            guard.clone(),
        );
        assert!(breaches.try_recv().is_err());

        // Step A: Post-restart pure partial-subset `rest/markets` poll omitting `rules_primary`,
        // `can_close_early`, and `fractional_trading_enabled` is elided cleanly by
        // `is_unchanged_declaration` and leaves the resting order alive.
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 99,
                    origin: "kalshi".to_owned(),
                    channel: "rest/markets".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: serde_json::json!({
                        "markets": [{
                            "ticker": "KXRST",
                            "event_ticker": "EVRST",
                            "title": "Restart test market",
                            "status": "active",
                            "price_ranges": [{
                                "start": "0.0000",
                                "end": "1.0000",
                                "step": "0.0100"
                            }]
                        }]
                    })
                    .to_string()
                    .into_bytes(),
                },
                StorageClass::Permanent,
            )
            .expect("run2 partial poll");
        // Sync both catalog fold and market-lane past the partial poll.
        let dk = decl_key.clone();
        let (after_partial_cut, after_partial) = running
            .catalog
            .1
            .now(move |folded| (folded.view.cut_u64(), folded.view.semantic_declared(&dk)))
            .expect("run2 sync after partial");
        let after_partial = after_partial.expect("digest after partial");
        assert!(after_partial_cut > restored_cut);
        assert_eq!(after_partial, full_digest);
        assert!(
            breaches.try_recv().is_err(),
            "partial-subset poll after restart must NOT breach resting order"
        );
        assert_eq!(
            guards.check_semantic_pre_send(&guard, 1_000),
            Ok(()),
            "partial-subset poll after restart must NOT poison check_semantic_pre_send"
        );

        // Step B: Post-restart additive partial `rest/markets` (adding `tick_size` while STILL
        // omitting `rules_primary`, `can_close_early`, and `fractional_trading_enabled`). Because
        // it adds a param, `ListingDeclared` is NOT elided (`declaration_epoch` increments).
        // `applier::follow` must push `View`'s full merged digest (`full_v1 ∪ {tick_size}`) into
        // `GuardBook` — NEVER a cold unmerged partial digest — so an order citing `View`'s merged
        // digest passes `check_semantic_pre_send` and rests cleanly.
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 99,
                    origin: "kalshi".to_owned(),
                    channel: "rest/markets".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: serde_json::json!({
                        "markets": [{
                            "ticker": "KXRST",
                            "event_ticker": "EVRST",
                            "title": "Restart test market",
                            "status": "active",
                            "tick_size": 1,
                            "price_ranges": [{
                                "start": "0.0000",
                                "end": "1.0000",
                                "step": "0.0100"
                            }]
                        }]
                    })
                    .to_string()
                    .into_bytes(),
                },
                StorageClass::Permanent,
            )
            .expect("run2 additive partial poll");
        let dk = decl_key.clone();
        let merged_v2 = running
            .catalog
            .1
            .now(move |folded| folded.view.semantic_declared(&dk))
            .expect("run2 sync after additive partial")
            .expect("digest after additive partial");
        assert!(
            running.catalog.1.declaration_epoch() > decls_before_partial,
            "additive partial rest/markets must emit a live ListingDeclared transition"
        );
        assert_ne!(merged_v2, full_digest);
        // Drain breach of the pre-additive v1 order.
        let b1 = breaches
            .recv_timeout(Duration::from_secs(5))
            .expect("pre-additive order breaches when tick_size is added");
        assert_eq!(b1.client_order_id, "ord-restart-survive");

        let guard_v2 = SemanticGuard {
            declarations: vec![(decl_key.clone(), merged_v2)],
            open_listings: vec![lx_key],
            sources: Vec::new(),
            valid_until_ns: None,
            sem_gens: Vec::new(),
        };
        assert_eq!(
            guards.check_semantic_pre_send(&guard_v2, 1_500),
            Ok(()),
            "GuardBook must hold authoritative merged View digest (including pre-restart rules_primary), not unmerged partial rest/markets digest"
        );
        guards.register_semantic(
            "ord-restart-v2".to_owned(),
            "kalshi".to_owned(),
            "acct-1".to_owned(),
            guard_v2.clone(),
        );
        assert!(breaches.try_recv().is_err());

        // Step C (Adversarial): genuine post-restart governing rule edit MUST breach immediately
        // and fail pre-send closed.
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 99,
                    origin: "kalshi".to_owned(),
                    channel: "rest/events".to_owned(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: serde_json::json!({
                        "events": [{
                            "event_ticker": "EVRST",
                            "series_ticker": "KXRST",
                            "title": "Restart test event",
                            "markets": [{
                                "ticker": "KXRST",
                                "event_ticker": "EVRST",
                                "title": "Restart test market",
                                "rules_primary": "Amended governing settlement text v2",
                                "status": "active",
                                "can_close_early": false,
                                "fractional_trading_enabled": true,
                                "price_ranges": [{
                                    "start": "0.0000",
                                    "end": "1.0000",
                                    "step": "0.0100"
                                }]
                            }]
                        }]
                    })
                    .to_string()
                    .into_bytes(),
                },
                StorageClass::Permanent,
            )
            .expect("run2 amended listing");
        let breach = breaches
            .recv_timeout(Duration::from_secs(5))
            .expect("genuine rule edit after restart must immediately breach resting order");
        assert_eq!(breach.client_order_id, "ord-restart-v2");
        assert_eq!(
            guards.check_semantic_pre_send(&guard_v2, 2_000),
            Err("semantic_guard_declaration_changed")
        );

        stop.trigger("run2_done");
        writer.close("run2_done").expect("run2 close");
        running.catalog.0.join().expect("run2 catalog join");
        running.custody.0.join().expect("run2 custody join");
        let _ = std::fs::remove_dir_all(&dir);
    }
}
