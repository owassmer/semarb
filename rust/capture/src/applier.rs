//! The one fold of this capture's tape.
//!
//! Every receipt the sequencer publishes is folded here, once, in the sequencer's order. What it
//! did to the world state is published as a step on the shared ring, where any other process
//! follows it without decoding a frame. Inside this process the state is read through a
//! [`Ledger`]: a read names a cut and runs on this thread once the fold has reached it, so
//! there is one world state in the process and no second fold to keep one.
//!
//! The fold takes its receipts from the sequencer in memory, not from the tape's files, so it
//! is behind the wire by the time it takes to fold and by nothing else. What was already on the
//! tape when this run began is read from the tape once, before the first live receipt.
//!
//! With an ops store ([`Ops`], [`intake::ops`]) the fold starts from the store's newest checkpoint
//! instead, and reads the tape only from where the store leaves off. Every step the fold
//! publishes is handed, with the fold's count after it, to the store's thread, which stores it
//! and passes it to the checkpoints' thread, which keeps a replica of the state. Every
//! [`Spacing::checkpoint_every`] receipts, and at the run's end, the session stage hands over its
//! session with a receipt; the store's thread seals a checkpoint there, and the checkpoints'
//! thread encodes it from its replica. The fold's thread encodes only the fold's carried state,
//! about a megabyte, and the store's thread never waits while the view is encoded. Every
//! [`Spacing::carry_every`] receipts between them the store's thread writes that carried state
//! alone, a carried checkpoint, so a restart after a crash decodes only the tape after it.

use std::collections::{BTreeMap, VecDeque};
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};

use intake::bus::{Publication, Published, Publisher, Receipt, Replica};
use intake::lane::MarketLane;
use intake::ops::{self, Checkpointer, Counted, Sealed, Store};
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
                self.registry.series(origin, STAMP_TO_VIEW),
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
    /// The build whose store it is: the SHA-256 of capture's binary, as its `Began` records it.
    /// A store's bytes are one build's form, and a restart folds as the build that stored it.
    pub build: [u8; 32],
    pub spacing: Spacing,
}

/// How often the ops store takes its checkpoints, as whoever deploys capture states it. A full
/// checkpoint encodes the whole state off the fold's thread; a carried one is the fold's carried
/// state alone, about a megabyte ([`intake::ops::Store::carry`]). A restart after a crash applies
/// the records stored after the newest full checkpoint through the newest carried one, and
/// decodes the tape again only after that.
#[derive(Clone, Copy, Debug)]
pub struct Spacing {
    /// A full checkpoint is taken at the first receipt after this many since the last one was
    /// written, and at the run's `Stopped`.
    pub checkpoint_every: NonZeroU64,
    /// A carried checkpoint is taken at the first receipt after this many since the last
    /// checkpoint of either kind. Where none is stated, a restart decodes again everything a run
    /// recorded after its newest full checkpoint.
    pub carry_every: Option<NonZeroU64>,
}

/// What the fold's thread hands the store's thread, in the fold's order.
enum ToStore {
    /// A published step and the fold's count after it.
    Step(Arc<Published>, Counted),
    /// A checkpoint at the receipt of the step handed over last, with the fold's carried state
    /// there.
    Checkpoint { cut: u64, carried: Vec<u8> },
    /// A carried checkpoint at the receipt of the step handed over last.
    Carried { cut: u64, carried: Vec<u8> },
}

/// One step the fold made, for the publication thread to publish in the fold's order, with what
/// the store takes beside it: the fold's count after it, and a checkpoint asked for there.
struct ToPublish {
    receipt: Receipt,
    outcome: intake::FoldOutcome,
    counted: Option<Counted>,
    handed: Option<ToStore>,
}

/// What the store's thread hands the checkpoints' thread, in the fold's order.
enum ToCheckpoints {
    Step(Arc<Published>),
    /// A checkpoint sealed at the step handed over last, with the fold's carried state there.
    Checkpoint(Sealed, Vec<u8>),
}

/// The fold has ended: its state will not advance and cannot be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ended;

struct Read {
    through: u64,
    run: Box<dyn FnOnce(&view::Folded) + Send>,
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
    /// One past the last receipt the store holds.
    pub next: u64,
    /// The store's thread is writing a checkpoint.
    pub checkpointing: bool,
}

/// What the fold's thread and the store's thread share: how far the store has got, and whether
/// it is writing the checkpoint asked for last.
#[derive(Clone)]
struct Progress {
    stored: Arc<AtomicU64>,
    checkpointing: Arc<AtomicBool>,
}

/// The world state the fold holds, for a reader on another thread of this process.
#[derive(Clone)]
pub struct Ledger {
    reads: mpsc::Sender<Read>,
    nudge: Nudge,
    writer: Arc<TapeWriter>,
    undecoded: Arc<Mutex<Undecoded>>,
    restart: Option<Restart>,
    progress: Option<Progress>,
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
    /// Ask for `read` to be run against the world state once it holds every receipt before
    /// `through`. The state may hold later receipts too: `View::cut_u64` inside `read` says how
    /// far it is. Reads are run in the order they were asked, each as soon as its cut is
    /// reached.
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
        let run = Box::new(move |folded: &view::Folded| {
            // A caller that stopped waiting is not an error of the fold's.
            let _ = reply.send(read(folded));
        });
        self.reads
            .send(Read {
                through: through.0,
                run,
            })
            .map_err(|mpsc::SendError(_)| Ended)?;
        self.nudge.nudge();
        Ok(Asked { answer })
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
    /// tape from its first record.
    pub fn restart(&self) -> Option<Restart> {
        self.restart
    }

    /// How far the ops store has got, where the fold keeps one. It stores each step after the
    /// fold publishes it, so it trails the fold by the steps still on their way to it.
    pub fn stored(&self) -> Option<Stored> {
        self.progress.as_ref().map(|progress| Stored {
            next: progress.stored.load(Ordering::Acquire),
            checkpointing: progress.checkpointing.load(Ordering::Acquire),
        })
    }

    /// The first receipt of `origin` that the fold's decoder refused in the current run, if
    /// there has been one. It is noted before any read at a later cut is run, so a caller that
    /// asks after its read returns has the answer for that read's state.
    pub fn undecoded(&self, origin: &str) -> Option<Refused> {
        let noted = self.undecoded.lock().expect("undecoded poisoned");
        noted.of(origin).cloned()
    }
}

/// Whether the tape's first record at or after `cut` begins a run.
fn begins_run(dir: &Path, cut: u64) -> std::io::Result<bool> {
    let mut reader = TapeReader::open_at(dir, Seq(cut))?;
    Ok(reader
        .read_next()?
        .is_some_and(|env| matches!(env.record, Record::Began { .. })))
}

/// The fold this run starts from, and the store that continues from it: the store's newest
/// checkpoint and what it holds after it, or an empty fold where the store has no checkpoint or
/// cannot restart one. The store is cut where the fold stands, so it stores the fold's next step.
fn restored(
    dir: &Path,
    ops: &Ops,
    blobs: &BlobStore,
    first: u64,
) -> Result<(Publisher, Store, Checkpointer, Option<Restart>), String> {
    let fresh = || Publisher::new(Fold::with_blob_store(blobs.clone()));
    println!(
        "capture: ops store {} in forms {}",
        ops::store_dir(dir, &ops.build).display(),
        ops::identity().iter().map(|b| format!("{b:02x}")).collect::<String>()
    );
    let started = std::time::Instant::now();
    let restarted = ops::restore(dir, &ops.build, Some(blobs.clone()), first, |cut| {
        begins_run(dir, cut)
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
                ops::store_dir(dir, &ops.build).display()
            );
            (fresh(), None)
        }
    };
    let store = Store::open_at(dir, &ops.build, true, publisher.taken())
        .map_err(|err| format!("open the ops store: {err}"))?;
    if store.next() != publisher.taken() {
        return Err(format!(
            "the ops store ends at {} and the fold at {}",
            store.next(),
            publisher.taken()
        ));
    }
    let replica = Replica::of(publisher.folded().clone(), Some(blobs.clone()), publisher.taken());
    let checkpointer = Checkpointer::new(replica, publisher.chain())
        .map_err(|err| format!("spawn the ops store's market lane: {err}"))?;
    Ok((publisher, store, checkpointer, restart))
}

/// The store's thread: store every step in order, pass it to the checkpoints' thread, and seal
/// each checkpoint asked for. A store that cannot go on says why and stops; the fold goes on
/// without it.
fn keep(
    mut store: Store,
    steps: mpsc::Receiver<ToStore>,
    checkpoints: mpsc::Sender<ToCheckpoints>,
    progress: Progress,
) {
    let mut chain = None;
    for message in steps {
        let kept = match message {
            ToStore::Step(published, count) => {
                let stored = store
                    .append(&published, count)
                    .map_err(|err| format!("store step {}: {err}", published.step.cut()));
                progress.stored.store(store.next(), Ordering::Release);
                chain = Some(published.chain);
                // A checkpoints' thread that has stopped has said why.
                let _ = checkpoints.send(ToCheckpoints::Step(published));
                stored
            }
            ToStore::Checkpoint { cut, carried } => match chain {
                Some(chain) => match store.seal(&chain) {
                    Ok(sealed) if sealed.cut() == cut => {
                        let _ = checkpoints.send(ToCheckpoints::Checkpoint(sealed, carried));
                        Ok(())
                    }
                    Ok(sealed) => Err(format!("a checkpoint asked at {cut} sealed at {}", sealed.cut())),
                    Err(err) => Err(format!("seal a checkpoint at {cut}: {err}")),
                },
                None => Err(format!("a checkpoint asked at {cut} before any step was stored")),
            },
            ToStore::Carried { cut, carried } => match chain {
                Some(chain) if store.next() == cut + 1 => store
                    .carry(&chain, &carried)
                    .map_err(|err| format!("write a carried checkpoint at {cut}: {err}")),
                Some(_) => Err(format!("a carried checkpoint asked at {cut} with the store at {}", store.next())),
                None => Err(format!("a carried checkpoint asked at {cut} before any step was stored")),
            },
        };
        if let Err(why) = kept {
            eprintln!("capture: the ops store {} stops here: {why}", store.dir().display());
            progress.checkpointing.store(false, Ordering::Release);
            return;
        }
    }
    if let Err(err) = store.flush() {
        eprintln!("capture: the ops store {} did not flush: {err}", store.dir().display());
    }
}

/// The checkpoints' thread: apply every step to the replica and write each sealed checkpoint
/// from it. One that cannot go on says why and stops; the store goes on without checkpoints.
fn checkpoint(
    mut checkpointer: Checkpointer,
    steps: mpsc::Receiver<ToCheckpoints>,
    checkpointing: Arc<AtomicBool>,
) {
    for message in steps {
        let done = match message {
            ToCheckpoints::Step(published) => checkpointer.step(&published),
            ToCheckpoints::Checkpoint(sealed, carried) => {
                let cut = sealed.cut();
                let started = std::time::Instant::now();
                let written = checkpointer.checkpoint(sealed, &carried);
                if written.is_ok() {
                    println!(
                        "capture: ops store checkpoint at {cut} written in {} ms",
                        started.elapsed().as_millis()
                    );
                }
                checkpointing.store(false, Ordering::Release);
                written
            }
        };
        if let Err(why) = done {
            eprintln!("capture: the ops store's checkpoints stop here: {why}");
            return;
        }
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
    let blobs = writer.blob_store();
    let (mut publisher, store, restart, progress) = match ops {
        Some(ops) => {
            let (publisher, store, checkpointer, restart) =
                restored(&writer.dir(), ops, &blobs, tap.first().0)?;
            let (steps, taken) = mpsc::channel();
            let (to_checkpoints, checkpoint_steps) = mpsc::channel();
            let progress = Progress {
                stored: Arc::new(AtomicU64::new(publisher.taken())),
                checkpointing: Arc::new(AtomicBool::new(false)),
            };
            let shared = progress.clone();
            let keeping = thread::Builder::new()
                .name("ops".to_owned())
                .spawn(move || keep(store, taken, to_checkpoints, shared))
                .map_err(|err| format!("spawn the ops store: {err}"))?;
            let flag = Arc::clone(&progress.checkpointing);
            let checkpointing = thread::Builder::new()
                .name("ops-checkpoints".to_owned())
                .spawn(move || checkpoint(checkpointer, checkpoint_steps, flag))
                .map_err(|err| format!("spawn the ops store's checkpoints: {err}"))?;
            let marks = Marks {
                every: ops.spacing.checkpoint_every.get(),
                carry: ops.spacing.carry_every.map(NonZeroU64::get),
                since: 0,
                since_any: 0,
                writing: Arc::clone(&progress.checkpointing),
            };
            (publisher, Some((steps, marks, [keeping, checkpointing])), restart, Some(progress))
        }
        None => (Publisher::new(Fold::with_blob_store(blobs)), None, None, None),
    };
    if let Some(bus) = bus {
        publisher
            .ring(&bus.ring, bus.bytes, run_id, tap.first().0)
            .map_err(|err| format!("create bus ring {}: {err}", bus.ring.display()))?;
    }
    let (reads, asked) = mpsc::channel();
    let undecoded = Arc::new(Mutex::new(Undecoded::default()));
    let ledger = Ledger {
        reads,
        nudge: tap.nudger(),
        writer: Arc::clone(&writer),
        undecoded: Arc::clone(&undecoded),
        restart,
        progress,
    };
    let handle = thread::Builder::new()
        .name("applier".to_owned())
        .spawn(move || {
            let lag = Lag {
                registry: latency,
                series: BTreeMap::new(),
            };
            let (steps, marks, threads) = match store {
                Some((steps, marks, threads)) => (Some(steps), Some(marks), Some(threads)),
                None => (None, None, None),
            };
            if let Err(reason) = follow(&mut publisher, &writer, tap, &asked, lag, &undecoded, steps, marks) {
                eprintln!("capture: applier: {reason}");
                stop.trigger("applier_failed");
            }
            // The store has every step the fold published once its threads end; its last
            // checkpoint, at the run's end, is written before the fold is.
            for thread in threads.into_iter().flatten() {
                if thread.join().is_err() {
                    eprintln!("capture: an ops store thread panicked");
                }
            }
            // Reads still waiting are dropped with `asked`: their callers see `Ended`.
        })
        .map_err(|err| format!("spawn applier: {err}"))?;
    Ok((handle, ledger))
}

/// Run every waiting read whose cut the fold has reached, in the order they were asked, on the
/// fold's state with the lane's market lent to it once the lane holds every step the fold took.
fn answer(waiting: &mut Vec<Read>, publisher: &mut Publisher, lane: &MarketLane) {
    let taken = publisher.taken();
    if waiting.iter().all(|read| read.through > taken) {
        return;
    }
    publisher.read_with_market(lane, |folded| {
        for read in std::mem::take(waiting) {
            if read.through <= taken {
                (read.run)(folded);
            } else {
                waiting.push(read);
            }
        }
    });
}

/// When the session stage hands over its session for a checkpoint: a full one at the first
/// receipt after `every` since the last was asked for, once the store has written that one, and
/// at every `Stopped`; a carried one at the first receipt after `carry` since the last of either
/// kind. One full checkpoint is asked for at a time, so a store slower than the receipts writes
/// fewer of them and never queues them; a carried one is written by the store's thread in order
/// and is small.
struct Marks {
    every: u64,
    carry: Option<u64>,
    since: u64,
    since_any: u64,
    /// The store is writing the checkpoint asked for last.
    writing: Arc<AtomicBool>,
}

/// What a session handed over at a receipt is for.
enum Handed {
    Checkpoint,
    Carried,
}

impl Marks {
    /// The session encoded after it read `env`, when a checkpoint is to be taken there, and of
    /// which kind.
    fn at(&mut self, env: &Envelope, session: &Session) -> Option<(Vec<u8>, Handed)> {
        self.since += 1;
        self.since_any += 1;
        let stopped = matches!(env.record, Record::Stopped { .. });
        let due = self.since >= self.every && !self.writing.load(Ordering::Acquire);
        let handed = if stopped || due {
            self.since = 0;
            self.writing.store(true, Ordering::Release);
            Handed::Checkpoint
        } else if self.carry.is_some_and(|carry| self.since_any >= carry) {
            Handed::Carried
        } else {
            return None;
        };
        self.since_any = 0;
        let mut bytes = Vec::new();
        session.encode(&mut bytes);
        Some((bytes, handed))
    }
}

/// What the session stage hands the fold, in the sequencer's order.
enum Staged {
    /// A receipt, with the session's reading of it; `live` when the sequencer published it in
    /// this run rather than the tape holding it from before. `session` is the session after it
    /// read the receipt, where a checkpoint is to be taken there, and of which kind.
    Receipt {
        env: Arc<Envelope>,
        sessioned: Box<Sessioned>,
        live: bool,
        session: Option<(Vec<u8>, Handed)>,
    },
    /// A read was asked: the fold collects it.
    Nudged,
    /// The sequencer ended the tap: the tape is closed.
    Ended,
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
    store: Option<mpsc::Sender<ToStore>>,
    marks: Option<Marks>,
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
    let mut publication = publisher.publication();
    let to_lane = publication.local();
    let storing = store.is_some();
    let (to_publish, publishing) = mpsc::channel::<ToPublish>();
    thread::scope(|scope| {
        let stage = thread::Builder::new()
            .name("session".to_owned())
            .spawn_scoped(scope, move || {
                if let Err(reason) = read_ahead(session, &pool, &dir, from, tap, &staged, marks) {
                    // The fold is told why; if it is gone there is no one to tell.
                    let _ = staged.send(Staged::Failed(reason));
                }
            })
            .map_err(|err| format!("start the session stage: {err}"))?;
        let applying = &lane;
        let laning = thread::Builder::new()
            .name("market-lane".to_owned())
            .spawn_scoped(scope, move || {
                while let Ok(published) = to_lane.recv() {
                    applying.apply(&published.step.transition);
                }
                applying.end();
            })
            .map_err(|err| format!("start the market lane: {err}"))?;
        let publish = thread::Builder::new()
            .name("publish".to_owned())
            .spawn_scoped(scope, move || -> Result<Publication, String> {
                for ToPublish { receipt, outcome, counted, handed } in publishing {
                    let cut = outcome.transition.cut;
                    let published = publication
                        .publish(receipt, outcome)
                        .map_err(|err| format!("publish {cut}: {err}"))?;
                    // A store whose thread has stopped has said why; publication goes on.
                    if let Some(store) = &store {
                        if let Some(count) = counted {
                            let _ = store.send(ToStore::Step(Arc::clone(&published), count));
                        }
                        if let Some(handed) = handed {
                            let _ = store.send(handed);
                        }
                    }
                }
                publication.end_locals();
                Ok(publication)
            })
            .map_err(|err| format!("start the publication: {err}"))?;
        let mut waiting = Vec::new();
        let mut pools = crate::pools::PoolWatch::default();
        let ended = loop {
            match readings.recv() {
                Ok(Staged::Receipt {
                    env,
                    sessioned,
                    live,
                    session,
                }) => {
                    let (receipt, outcome) = match publisher.take_sessioned_unpublished(&env, *sessioned) {
                        Ok(taken) => taken,
                        Err(err) => break Err(format!("fold {:?}: {err}", env.seq)),
                    };
                    let counted = storing.then(|| Counted::of(publisher.fold().count(), &receipt));
                    let handed = match session {
                        Some((session, handed)) if storing => {
                            let mut carried = Vec::new();
                            match publisher.fold().carried_with(&session, &mut carried) {
                                Ok(()) => {
                                    let cut = outcome.transition.cut;
                                    Some(match handed {
                                        Handed::Checkpoint => ToStore::Checkpoint { cut, carried },
                                        Handed::Carried => ToStore::Carried { cut, carried },
                                    })
                                }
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
                    for line in pools.after(publisher.view(), &outcome.transition, live) {
                        eprintln!("capture: pool {line}");
                    }
                    if to_publish
                        .send(ToPublish {
                            receipt,
                            outcome,
                            counted,
                            handed,
                        })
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
                    answer(&mut waiting, publisher, &lane);
                }
                Ok(Staged::Nudged) => {
                    waiting.extend(asked.try_iter());
                    answer(&mut waiting, publisher, &lane);
                }
                Ok(Staged::Ended) => break Ok(()),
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
        publisher.rejoin(published?);
        laned?;
        staged_end?;
        ended
    })
}

/// The session stage: read the tape this run found from `from`, then the sequencer's receipts,
/// each in order through `session`, with the pool decoding ahead the frames that read alone.
fn read_ahead(
    mut session: Session,
    pool: &Pool,
    dir: &std::path::Path,
    from: Seq,
    mut tap: Tap,
    staged: &mpsc::SyncSender<Staged>,
    mut marks: Option<Marks>,
) -> Result<(), String> {
    let mut window: VecDeque<(Arc<Envelope>, Pending, bool)> = VecDeque::new();
    let first = tap.first();
    let mut reader = TapeReader::open_at(dir, from)
        .map_err(|err| format!("open the tape at {from:?}: {err}"))?;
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
    // What was on the tape when this run began, read once, before the first live receipt.
    loop {
        while window.len() < pool.width() && reader.next_seq() < first {
            let Some(env) = reader
                .read_next()
                .map_err(|err| format!("read the tape at {:?}: {err}", reader.next_seq()))?
            else {
                return Err(format!(
                    "the tape ends at {:?}, before this run's first record {first:?}",
                    reader.next_seq()
                ));
            };
            let env = Arc::new(env);
            let pending = pool.submit(Arc::clone(&env), session.codecs());
            window.push_back((env, pending, false));
        }
        let Some((env, pending, live)) = window.pop_front() else {
            break;
        };
        let sessioned = session.take(&env, false, pending.wait());
        if hand(env, sessioned, live, &session).is_err() {
            return Ok(());
        }
    }
    drop(reader);
    let mut ended = false;
    loop {
        // Hand out what the sequencer has already published, without waiting for more.
        while window.len() < pool.width() && !ended {
            match tap.try_take() {
                Some(Taken::Receipt(env)) => {
                    let pending = pool.submit(Arc::clone(&env), session.codecs());
                    window.push_back((env, pending, true));
                }
                Some(Taken::Nudged) => {
                    if staged.send(Staged::Nudged).is_err() {
                        return Ok(());
                    }
                }
                Some(Taken::Ended) => ended = true,
                None => break,
            }
        }
        if let Some((env, pending, live)) = window.pop_front() {
            let sessioned = session.take(&env, false, pending.wait());
            if hand(env, sessioned, live, &session).is_err() {
                return Ok(());
            }
        } else if ended {
            // The sequencer ends the tap when the tape closes.
            let _ = staged.send(Staged::Ended);
            return Ok(());
        } else {
            match tap.take() {
                Taken::Receipt(env) => {
                    let pending = pool.submit(Arc::clone(&env), session.codecs());
                    window.push_back((env, pending, true));
                }
                Taken::Nudged => {
                    if staged.send(Staged::Nudged).is_err() {
                        return Ok(());
                    }
                }
                Taken::Ended => ended = true,
            }
        }
    }
}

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
}
