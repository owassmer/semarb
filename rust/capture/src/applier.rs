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

use std::collections::{BTreeMap, VecDeque};
use std::path::PathBuf;
use std::sync::mpsc;
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};

use intake::bus::Publisher;
use intake::predecode::{Pending, Pool};
use intake::{Fold, Session, Sessioned};
use tape::clock;
use tape::live::{Nudge, Taken, Tap};
use tape::record::{Envelope, Record, Seq};
use tape::store::{TapeReader, TapeWriter};
use view::View;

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

/// The fold has ended: its state will not advance and cannot be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ended;

struct Read {
    through: u64,
    run: Box<dyn FnOnce(&View) + Send>,
}

/// The world state the fold holds, for a reader on another thread of this process.
#[derive(Clone)]
pub struct Ledger {
    reads: mpsc::Sender<Read>,
    nudge: Nudge,
    writer: Arc<TapeWriter>,
    undecoded: Arc<Mutex<Undecoded>>,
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
        read: impl FnOnce(&View) -> R + Send + 'static,
    ) -> Result<Asked<R>, Ended> {
        let (reply, answer) = mpsc::sync_channel(1);
        let run = Box::new(move |view: &View| {
            // A caller that stopped waiting is not an error of the fold's.
            let _ = reply.send(read(view));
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
        read: impl FnOnce(&View) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.ask(through, read)?.wait()
    }

    /// [`Ledger::at`] everything sequenced before this call.
    pub fn now<R: Send + 'static>(
        &self,
        read: impl FnOnce(&View) -> R + Send + 'static,
    ) -> Result<R, Ended> {
        self.at(self.writer.next_seq(), read)
    }

    /// The first receipt of `origin` that the fold's decoder refused in the current run, if
    /// there has been one. It is noted before any read at a later cut is run, so a caller that
    /// asks after its read returns has the answer for that read's state.
    pub fn undecoded(&self, origin: &str) -> Option<Refused> {
        let noted = self.undecoded.lock().expect("undecoded poisoned");
        noted.of(origin).cloned()
    }
}

/// Start the fold. `tap` must have been made before this run's first record, so that the tape
/// holds everything before `tap.first()` and the tap delivers everything from it.
pub fn spawn(
    writer: Arc<TapeWriter>,
    tap: Tap,
    bus: Option<&Bus>,
    run_id: u64,
    latency: Arc<LatencyRegistry>,
    stop: StopSignal,
) -> Result<(JoinHandle<()>, Ledger), String> {
    let mut publisher = Publisher::new(Fold::with_blob_store(writer.blob_store()));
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
    };
    let handle = thread::Builder::new()
        .name("applier".to_owned())
        .spawn(move || {
            let lag = Lag {
                registry: latency,
                series: BTreeMap::new(),
            };
            if let Err(reason) = follow(&mut publisher, &writer, tap, &asked, lag, &undecoded) {
                eprintln!("capture: applier: {reason}");
                stop.trigger("applier_failed");
            }
            // Reads still waiting are dropped with `asked`: their callers see `Ended`.
        })
        .map_err(|err| format!("spawn applier: {err}"))?;
    Ok((handle, ledger))
}

/// Run every waiting read whose cut the fold has reached, in the order they were asked.
fn answer(waiting: &mut Vec<Read>, publisher: &Publisher) {
    if waiting.iter().all(|read| read.through > publisher.taken()) {
        return;
    }
    for read in std::mem::take(waiting) {
        if read.through <= publisher.taken() {
            (read.run)(publisher.view());
        } else {
            waiting.push(read);
        }
    }
}

/// What the session stage hands the fold, in the sequencer's order.
enum Staged {
    /// A receipt, with the session's reading of it; `live` when the sequencer published it in
    /// this run rather than the tape holding it from before.
    Receipt {
        env: Arc<Envelope>,
        sessioned: Box<Sessioned>,
        live: bool,
    },
    /// A read was asked: the fold collects it.
    Nudged,
    /// The sequencer ended the tap: the tape is closed.
    Ended,
    /// The stage could not go on.
    Failed(String),
}

fn follow(
    publisher: &mut Publisher,
    writer: &TapeWriter,
    tap: Tap,
    asked: &mpsc::Receiver<Read>,
    mut lag: Lag,
    undecoded: &Mutex<Undecoded>,
) -> Result<(), String> {
    let note = |env: &Envelope, step: &intake::bus::Step| {
        let refused = step.decode_error.as_ref();
        if refused.is_some() || matches!(env.record, Record::Began { .. }) {
            let mut noted = undecoded.lock().expect("undecoded poisoned");
            noted.note(env, refused);
        }
    };
    // Three stages, each in the sequencer's order where order matters: a pool decodes the
    // frames that read alone, as many at once as the machine runs (`intake::predecode`); one
    // thread reads every receipt through the session decoder in sequence (`intake::Session`);
    // and this thread applies each reading to the one state and publishes its step. Readings
    // of the state run here, between two receipts, as they did when this thread decoded too.
    let session = publisher.take_session();
    let pool = Pool::new().map_err(|err| format!("start the decoders: {err}"))?;
    let (staged, readings) = mpsc::sync_channel::<Staged>(pool.width());
    let dir = writer.dir();
    thread::scope(|scope| {
        let stage = thread::Builder::new()
            .name("session".to_owned())
            .spawn_scoped(scope, move || {
                if let Err(reason) = read_ahead(session, &pool, &dir, tap, &staged) {
                    // The fold is told why; if it is gone there is no one to tell.
                    let _ = staged.send(Staged::Failed(reason));
                }
            })
            .map_err(|err| format!("start the session stage: {err}"))?;
        let mut waiting = Vec::new();
        let ended = loop {
            match readings.recv() {
                Ok(Staged::Receipt {
                    env,
                    sessioned,
                    live,
                }) => {
                    let step = match publisher.take_sessioned(&env, *sessioned) {
                        Ok(step) => step,
                        Err(err) => break Err(format!("publish {:?}: {err}", env.seq)),
                    };
                    if live {
                        lag.record(&env);
                    }
                    note(&env, &step.step);
                    // Every read whose cut the fold has reached is answered before anything
                    // waits: a read collected earlier may need no receipt not yet folded.
                    answer(&mut waiting, publisher);
                }
                Ok(Staged::Nudged) => {
                    waiting.extend(asked.try_iter());
                    answer(&mut waiting, publisher);
                }
                Ok(Staged::Ended) => break Ok(()),
                Ok(Staged::Failed(reason)) => break Err(reason),
                Err(mpsc::RecvError) => break Err("the session stage ended unannounced".to_owned()),
            }
        };
        // The stage ends once it has nothing to hand on or no one to hand it to.
        drop(readings);
        match stage.join() {
            Ok(()) => ended,
            Err(_) => Err("the session stage panicked".to_owned()),
        }
    })
}

/// The session stage: read the tape this run found, then the sequencer's receipts, each in
/// order through `session`, with the pool decoding ahead the frames that read alone.
fn read_ahead(
    mut session: Session,
    pool: &Pool,
    dir: &std::path::Path,
    mut tap: Tap,
    staged: &mpsc::SyncSender<Staged>,
) -> Result<(), String> {
    let mut window: VecDeque<(Arc<Envelope>, Pending, bool)> = VecDeque::new();
    let first = tap.first();
    let mut reader = TapeReader::open(dir).map_err(|err| format!("open the tape: {err}"))?;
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
        let sessioned = Box::new(session.take(&env, false, pending.wait()));
        if staged.send(Staged::Receipt { env, sessioned, live }).is_err() {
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
            let sessioned = Box::new(session.take(&env, false, pending.wait()));
            if staged.send(Staged::Receipt { env, sessioned, live }).is_err() {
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
