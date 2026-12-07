//! Receipt: the one way a record enters the tape as it happens.
//!
//! A world of the desk is a prefix of the tape, and receipt is where the world steps: something
//! that happened at the desk's boundary becomes the record at the next place in the order.
//! Three things happen to a record, each done by one party.
//!
//! - **It is stamped** by the thread that met the bytes, which alone knows when they arrived.
//!   Receipt is given the stamp and reads no clock for it.
//! - **It is handed over.** Under one short lock it takes the next place in the order and is
//!   given to the writer and to every consumer. The hand-over compresses nothing and asks the
//!   operating system for nothing, so writing cannot delay the next receipt.
//! - **It is written** by one writer thread, which appends it to the tape's directory, and
//!   within an interval marks and gives the file to the drive.
//!
//! One hand-over feeds the file and the consumers, so what a consumer is fed is what a reader
//! of the tape is given: the same records in the same order, from the writer's beginning. A
//! consumer's cut is the number of the last record it took, and a mark says when records were
//! with the drive, which is another thing.
//!
//! **Output commit.** Records are not held back until they are with the drive; a consumer has
//! them at once. What waits is an act: before the desk puts bytes on a stream, it states its
//! instruction and calls [`Receipt::sync`], which returns once everything handed over before
//! the call is with the drive. So whatever left the desk, the tape holds what it depended on,
//! and a writer that stops takes with it only records that nothing sent rested on.
//!
//! **A hold.** If more is handed over than the writer has appended and the consumers have
//! taken, beyond a bound, the hand-over waits until the writer or a consumer has made room, and
//! then says so: a statement on the channel [`HELD`] with the instants the wait began and
//! ended. Receipts stamped after a wait began may have waited in the transport, and the tape
//! says for how long.
//!
//! **Beginning and stopping.** A writer's first record is its beginning. If a writer at
//! receipt before it stopped without saying so, its next records say that it has. Its last
//! record, when the tape is closed, says that it stopped, which ends every stream it held.

use std::fmt;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::directory::{self, Appender};
use crate::record::{
    Carried, Cut, Frame, Identity, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What, Why,
};

/// The channel of a hold. Its bytes are four little-endian 64-bit numbers: the wall and
/// monotonic instants at which the hand-over began to wait, and those at which it went on.
pub const HELD: &str = "tape/held";

/// The sizes of a run.
#[derive(Debug, Clone)]
pub struct Settings {
    /// The zstd level segments are written at.
    pub level: i32,
    /// About how long a segment's file grows before the next begins.
    pub segment_bytes: u64,
    /// A record is marked and with the drive at most this long after it is handed over.
    pub mark_every: Duration,
    /// The hand-over waits while more bytes than this are handed over and not yet both appended
    /// and taken by every consumer.
    pub hold_bytes: u64,
    /// The number of consumers fed.
    pub feeds: usize,
}

/// The source of the stamps receipt makes itself: of a mark, of a hold, of a writer's beginning
/// and its stop.
pub type Clock = Arc<dyn Fn() -> Stamp + Send + Sync>;

/// The tape is shut: it takes nothing more, and why.
#[derive(Debug, Clone)]
pub enum Shut {
    /// It was closed.
    Closed,
    /// The tape could not be taken, or its writer thread stopped at this fault.
    Failed(Arc<directory::Error>),
    /// Its writer thread panicked.
    Panicked,
}

impl fmt::Display for Shut {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Shut::Closed => write!(f, "the tape is closed"),
            Shut::Failed(error) => write!(f, "the tape takes nothing more: {error}"),
            Shut::Panicked => write!(f, "the tape's writer thread panicked"),
        }
    }
}

impl std::error::Error for Shut {}

enum Message {
    Record(Arc<Record>),
    /// Mark and sync now.
    Sync,
}

struct Order {
    /// The place the next record takes.
    next: u64,
    /// The bytes of every record handed over.
    handed: u64,
    /// The writer's queue. None once the tape is closed.
    writer: Option<Sender<Message>>,
    /// Each consumer's queue, and the bytes it has taken.
    feeds: Vec<(Sender<Arc<Record>>, Arc<AtomicU64>)>,
}

struct Progress {
    /// Every record before this place is with the drive.
    synced: u64,
    /// The fault the writer stopped at, once it has.
    stopped: Option<Arc<directory::Error>>,
}

struct Shared {
    order: Mutex<Order>,
    /// Signalled when room is made or the tape shuts, for a hand-over that waits.
    room: Condvar,
    /// The hand-overs that wait for room.
    waiting: AtomicU64,
    progress: Mutex<Progress>,
    progressed: Condvar,
    /// The bytes of every record the writer has appended.
    appended: AtomicU64,
    clock: Clock,
    hold_bytes: u64,
}

/// What a record counts for against the bound of a hold.
fn weight(what: &What) -> u64 {
    let bytes = match what {
        What::Received { frame, .. } | What::Sent { frame, .. } => frame.bytes.len(),
        What::Stated { bytes, .. } => bytes.len(),
        What::Began(_) | What::Stopped { .. } | What::Opened(_) | What::Ended { .. } => 0,
    };
    64 + u64::try_from(bytes).expect("a length in memory fits 64 bits")
}

impl Shared {
    fn order(&self) -> MutexGuard<'_, Order> {
        self.order
            .lock()
            .expect("no thread panics holding the order")
    }

    fn progress(&self) -> MutexGuard<'_, Progress> {
        self.progress
            .lock()
            .expect("no thread panics holding the progress")
    }

    fn shut(&self) -> Shut {
        match &self.progress().stopped {
            Some(error) => Shut::Failed(error.clone()),
            None => Shut::Closed,
        }
    }

    /// The bytes handed over that the writer has not appended or some consumer has not taken.
    fn outstanding(&self, order: &Order) -> u64 {
        let mut done = self.appended.load(Ordering::SeqCst);
        for (_, taken) in &order.feeds {
            done = done.min(taken.load(Ordering::SeqCst));
        }
        order.handed - done
    }

    /// Whether a record of a weight must wait for room.
    fn full(&self, order: &Order, bytes: u64) -> bool {
        let outstanding = self.outstanding(order);
        outstanding > 0 && outstanding + bytes > self.hold_bytes
    }

    /// Room was made, or the tape shut: wake the hand-overs that wait. A waiter counts itself
    /// while it holds the order, before it looks at what is outstanding, and whoever makes
    /// room counts the room before looking at the waiters; so one of the two sees the other.
    fn wake(&self) {
        if self.waiting.load(Ordering::SeqCst) > 0 {
            // A waiter that has counted itself holds the order until it waits.
            drop(self.order());
            self.room.notify_all();
        }
    }

    /// Give a record its place, and give it to the writer and to every consumer.
    fn place(&self, order: &mut Order, at: Stamp, what: What) -> Result<Seq, Shut> {
        let Some(writer) = &order.writer else {
            return Err(self.shut());
        };
        let seq = Seq(order.next);
        let bytes = weight(&what);
        let record = Arc::new(Record { seq, at, what });
        if writer.send(Message::Record(record.clone())).is_err() {
            order.writer = None;
            return Err(self.shut());
        }
        // A consumer that has gone is fed no more, and no hold waits for it.
        order
            .feeds
            .retain(|(feed, _)| feed.send(record.clone()).is_ok());
        order.next += 1;
        order.handed += bytes;
        Ok(seq)
    }

    fn hand(&self, run: RunId, at: Stamp, what: What) -> Result<Seq, Shut> {
        let bytes = weight(&what);
        let mut order = self.order();
        if self.full(&order, bytes) {
            let from = (self.clock)();
            self.waiting.fetch_add(1, Ordering::SeqCst);
            let waited = loop {
                if !self.full(&order, bytes) {
                    break Ok(());
                }
                if order.writer.is_none() || self.progress().stopped.is_some() {
                    break Err(self.shut());
                }
                order = self
                    .room
                    .wait(order)
                    .expect("no thread panics holding the order");
            };
            self.waiting.fetch_sub(1, Ordering::SeqCst);
            waited?;
            let to = (self.clock)();
            let mut interval = Vec::with_capacity(32);
            for instant in [from.wall_ns, from.monotonic_ns, to.wall_ns, to.monotonic_ns] {
                interval.extend_from_slice(&instant.to_le_bytes());
            }
            let held = What::Stated {
                run,
                channel: HELD.to_owned(),
                bytes: interval,
            };
            self.place(&mut order, to, held)?;
        }
        self.place(&mut order, at, what)
    }
}

/// The way in to an open tape. It is cloned to every thread that hands records over.
#[derive(Clone)]
pub struct Receipt {
    shared: Arc<Shared>,
    run: RunId,
}

impl Receipt {
    /// This writer's name on the tape.
    pub fn run(&self) -> RunId {
        self.run
    }

    /// The current tape sequence cut (the index the next handed-over record will take).
    pub fn next_seq(&self) -> Seq {
        Seq(self.shared.order().next)
    }

    /// A stream opened, at an instant: one connection of a transport to an origin, on which
    /// bytes arrive in one grammar. The transport is named as the document that defines it
    /// names it, and it says what the kinds of the stream's frames mean.
    pub fn open(
        &self,
        origin: &str,
        channel: &str,
        transport: &str,
        endpoint: &str,
        at: Stamp,
    ) -> Result<Stream, Shut> {
        let opened = What::Opened(Opened {
            run: self.run,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            carried: Carried::Connection {
                transport: transport.to_owned(),
                endpoint: endpoint.to_owned(),
            },
        });
        let seq = self.shared.hand(self.run, at, opened)?;
        Ok(Stream {
            receipt: self.clone(),
            name: StreamId(seq),
            ended: false,
        })
    }

    /// The writer states something of its own, on one of its own channels.
    pub fn state(&self, channel: &str, bytes: Vec<u8>, at: Stamp) -> Result<Seq, Shut> {
        let stated = What::Stated {
            run: self.run,
            channel: channel.to_owned(),
            bytes,
        };
        self.shared.hand(self.run, at, stated)
    }

    /// Begin an imported writer (`Identity::Imported`) through this tape's single ordered
    /// hand-over lock, so imported writers feed the exact same writer thread and live consumer
    /// feeds as native receipt writers.
    pub fn begin_imported(
        &self,
        process: u64,
        monotonic_clock: &str,
        format: &str,
        at: Stamp,
    ) -> Result<ImportedRun, Shut> {
        let began = What::Began(Run {
            process,
            monotonic_clock: monotonic_clock.to_owned(),
            identity: Identity::Imported {
                format: format.to_owned(),
            },
        });
        let seq = self.shared.hand(self.run, at, began)?;
        Ok(ImportedRun {
            receipt: self.clone(),
            run: RunId(seq),
            stopped: false,
        })
    }

    /// Return once every record handed over before this call is with the drive. The number of
    /// records that then are.
    pub fn sync(&self) -> Result<Seq, Shut> {
        let wanted = {
            let order = self.shared.order();
            let Some(writer) = &order.writer else {
                return Err(self.shared.shut());
            };
            if writer.send(Message::Sync).is_err() {
                return Err(self.shared.shut());
            }
            order.next
        };
        let mut progress = self.shared.progress();
        loop {
            if progress.synced >= wanted {
                return Ok(Seq(progress.synced));
            }
            if let Some(error) = &progress.stopped {
                return Err(Shut::Failed(error.clone()));
            }
            progress = self
                .shared
                .progressed
                .wait(progress)
                .expect("no thread panics holding the progress");
        }
    }
}

/// An open stream: one connection of a transport. Ending it gives it up, so nothing is
/// received on it afterwards.
pub struct Stream {
    receipt: Receipt,
    name: StreamId,
    ended: bool,
}

impl Stream {
    /// The stream's name on the tape.
    pub fn name(&self) -> StreamId {
        self.name
    }

    /// A frame arrived on the stream, at an instant.
    pub fn received(&self, frame: Frame, at: Stamp) -> Result<Seq, Shut> {
        let received = What::Received {
            stream: self.name,
            frame,
        };
        self.receipt.shared.hand(self.receipt.run, at, received)
    }

    /// The writer put a frame on the stream, at an instant.
    pub fn sent(&self, frame: Frame, at: Stamp) -> Result<Seq, Shut> {
        let sent = What::Sent {
            stream: self.name,
            frame,
        };
        self.receipt.shared.hand(self.receipt.run, at, sent)
    }

    /// Reading of the stream ended, at an instant.
    pub fn end(mut self, why: Why, at: Stamp) -> Result<Seq, Shut> {
        self.ended = true;
        let ended = What::Ended {
            stream: self.name,
            why,
        };
        self.receipt.shared.hand(self.receipt.run, at, ended)
    }
}

impl Drop for Stream {
    /// A stream given up without its end stated has ended all the same: whatever held it reads
    /// it no more.
    fn drop(&mut self) {
        if !self.ended {
            let ended = What::Ended {
                stream: self.name,
                why: Why::Failed("the stream was given up without its end stated".to_owned()),
            };
            let at = (self.receipt.shared.clock)();
            match self.receipt.shared.hand(self.receipt.run, at, ended) {
                Ok(_) => {}
                // A tape that takes nothing more does not take this. The stream's end is then
                // its writer's stop, which that writer or the next one states.
                Err(Shut::Closed | Shut::Failed(_) | Shut::Panicked) => {}
            }
        }
    }
}

/// An open imported writer (`Identity::Imported`) handing records over through [`Receipt`]'s
/// single ordered lock. Ending it stops the imported writer and every stream it still holds.
pub struct ImportedRun {
    receipt: Receipt,
    run: RunId,
    stopped: bool,
}

impl ImportedRun {
    /// The imported writer's name on the tape.
    pub fn run(&self) -> RunId {
        self.run
    }

    /// Open a stream whose transport carriage is not stated by the imported format.
    pub fn open_unstated(&self, origin: &str, channel: &str, at: Stamp) -> Result<Stream, Shut> {
        let opened = What::Opened(Opened {
            run: self.run,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            carried: Carried::Unstated,
        });
        let seq = self.receipt.shared.hand(self.receipt.run, at, opened)?;
        Ok(Stream {
            receipt: self.receipt.clone(),
            name: StreamId(seq),
            ended: false,
        })
    }

    /// Hand over a statement emitted by the imported writer on one of its channels.
    pub fn state(&self, channel: &str, bytes: Vec<u8>, at: Stamp) -> Result<Seq, Shut> {
        let stated = What::Stated {
            run: self.run,
            channel: channel.to_owned(),
            bytes,
        };
        self.receipt.shared.hand(self.receipt.run, at, stated)
    }

    /// Mark the imported writer stopped (ended by the native receipt writer), closing any streams
    /// it still held.
    pub fn stop(mut self, at: Stamp) -> Result<Seq, Shut> {
        self.stopped = true;
        let stopped = What::Stopped {
            run: self.run,
            by: self.receipt.run,
        };
        self.receipt.shared.hand(self.receipt.run, at, stopped)
    }
}

impl Drop for ImportedRun {
    fn drop(&mut self) {
        if !self.stopped {
            let stopped = What::Stopped {
                run: self.run,
                by: self.receipt.run,
            };
            let at = (self.receipt.shared.clock)();
            match self.receipt.shared.hand(self.receipt.run, at, stopped) {
                Ok(_) | Err(Shut::Closed | Shut::Failed(_) | Shut::Panicked) => {}
            }
        }
    }
}

/// What a consumer finds when it asks without waiting.
#[derive(Debug)]
pub enum Polled {
    Record(Arc<Record>),
    /// Nothing has been handed over since the last record it took.
    Nothing,
    /// The tape is closed, and every record has been given.
    Closed,
}

/// A consumer's feed: every record, in the tape's order, from the writer's beginning.
pub struct Feed {
    records: Receiver<Arc<Record>>,
    taken: Arc<AtomicU64>,
    shared: Arc<Shared>,
}

impl Feed {
    /// The next record if one has been handed over.
    pub fn poll(&mut self) -> Polled {
        match self.records.try_recv() {
            Ok(record) => Polled::Record(self.tally(record)),
            Err(mpsc::TryRecvError::Empty) => Polled::Nothing,
            Err(mpsc::TryRecvError::Disconnected) => Polled::Closed,
        }
    }

    /// Count a record as taken, against the bound of a hold.
    fn tally(&self, record: Arc<Record>) -> Arc<Record> {
        self.taken.fetch_add(weight(&record.what), Ordering::SeqCst);
        self.shared.wake();
        record
    }
}

impl Iterator for Feed {
    type Item = Arc<Record>;

    /// The next record, waiting for it. None once the tape is closed and every record given.
    fn next(&mut self) -> Option<Arc<Record>> {
        match self.records.recv() {
            Ok(record) => Some(self.tally(record)),
            Err(mpsc::RecvError) => None,
        }
    }
}

impl Drop for Feed {
    /// A consumer that has gone takes nothing more, and no hold waits for it.
    fn drop(&mut self) {
        let mut order = self.shared.order();
        order
            .feeds
            .retain(|(_, taken)| !Arc::ptr_eq(taken, &self.taken));
        drop(order);
        self.shared.room.notify_all();
    }
}

/// An open tape: its writer thread, for as long as this lives.
pub struct Tape {
    receipt: Receipt,
    writer: JoinHandle<Result<Cut, Arc<directory::Error>>>,
}

/// Open the tape of a directory for one writer at receipt. The writer's beginning is its first
/// record, and its place is the writer's name.
pub fn open(
    directory: &Path,
    settings: &Settings,
    run: Run,
    clock: Clock,
) -> Result<(Tape, Vec<Feed>), Shut> {
    let failed = |error| Shut::Failed(Arc::new(error));
    let appender =
        Appender::open(directory, settings.level, settings.segment_bytes).map_err(failed)?;
    let name = RunId(appender.next());
    let beginning = appender.beginning(run);
    let (to_writer, inbox) = mpsc::channel();
    let mut queues = Vec::new();
    let mut senders = Vec::new();
    for _ in 0..settings.feeds {
        let (sender, records) = mpsc::channel();
        let taken = Arc::new(AtomicU64::new(0));
        senders.push((sender, taken.clone()));
        queues.push((records, taken));
    }
    let shared = Arc::new(Shared {
        order: Mutex::new(Order {
            next: name.0 .0,
            handed: 0,
            writer: Some(to_writer),
            feeds: senders,
        }),
        room: Condvar::new(),
        waiting: AtomicU64::new(0),
        progress: Mutex::new(Progress {
            synced: name.0 .0,
            stopped: None,
        }),
        progressed: Condvar::new(),
        appended: AtomicU64::new(0),
        clock,
        hold_bytes: settings.hold_bytes,
    });
    let feeds = queues
        .into_iter()
        .map(|(records, taken)| Feed {
            records,
            taken,
            shared: shared.clone(),
        })
        .collect();
    let mark_every = settings.mark_every;
    let writer = {
        let shared = shared.clone();
        thread::Builder::new()
            .name("tape writer".to_owned())
            .spawn(move || {
                let result = write(appender, &inbox, &shared, mark_every).map_err(Arc::new);
                let mut progress = shared.progress();
                match &result {
                    Ok(cut) => progress.synced = cut.next.0,
                    Err(error) => progress.stopped = Some(error.clone()),
                }
                drop(progress);
                shared.progressed.notify_all();
                // A hand-over that waits for room is told the tape takes nothing more.
                drop(shared.order());
                shared.room.notify_all();
                result
            })
            .map_err(|error| failed(directory::Error::Io(error)))?
    };
    let receipt = Receipt { shared, run: name };
    // Its beginning, whose place is its name, and of each writer before it that did not say it
    // stopped, that it has.
    let began = (receipt.shared.clock)();
    for what in beginning {
        receipt.shared.hand(name, began, what)?;
    }
    Ok((Tape { receipt, writer }, feeds))
}

impl Tape {
    /// The way in, to be cloned to each thread that hands records over.
    pub fn receipt(&self) -> Receipt {
        self.receipt.clone()
    }

    /// Close the tape: the writer says it stopped, which ends every stream it still held, and
    /// nothing more is taken. The writer thread appends what was handed over, marks, and
    /// closes its segment, and every consumer's feed ends. The cut the tape stops at.
    pub fn close(self) -> Result<Cut, Shut> {
        let shared = &self.receipt.shared;
        let said = {
            let mut order = shared.order();
            let stopped = What::Stopped {
                run: self.receipt.run,
                by: self.receipt.run,
            };
            let said = shared.place(&mut order, (shared.clock)(), stopped);
            order.writer = None;
            order.feeds.clear();
            said
        };
        // A hand-over that waits for room is told the tape takes nothing more.
        shared.room.notify_all();
        match self.writer.join() {
            // The writer thread closed the tape, so it took the writer's word that it stopped.
            Ok(Ok(cut)) => said.map(|_| cut),
            Ok(Err(error)) => Err(Shut::Failed(error)),
            Err(_) => Err(Shut::Panicked),
        }
    }
}

/// What the writer thread does next.
enum Step {
    Took(Message),
    /// The oldest record no mark covers has waited the interval.
    Due,
    /// The tape is closed, and everything handed over is appended.
    Done,
}

/// The writer thread: append what is handed over, in its order, and mark within the interval
/// or when a sync is asked for.
fn write(
    mut appender: Appender,
    inbox: &Receiver<Message>,
    shared: &Shared,
    mark_every: Duration,
) -> Result<Cut, directory::Error> {
    // When the oldest record not yet covered by a mark was appended.
    let mut unmarked: Option<Instant> = None;
    loop {
        let step = match unmarked {
            None => match inbox.recv() {
                Ok(message) => Step::Took(message),
                Err(mpsc::RecvError) => Step::Done,
            },
            Some(since) => match mark_every.checked_sub(since.elapsed()) {
                None => Step::Due,
                Some(left) => match inbox.recv_timeout(left) {
                    Ok(message) => Step::Took(message),
                    Err(RecvTimeoutError::Timeout) => Step::Due,
                    Err(RecvTimeoutError::Disconnected) => Step::Done,
                },
            },
        };
        match step {
            Step::Took(Message::Record(record)) => {
                let seq = appender.append(record.at, &record.what)?;
                assert_eq!(
                    seq, record.seq,
                    "the order handed over is the order appended"
                );
                shared
                    .appended
                    .fetch_add(weight(&record.what), Ordering::SeqCst);
                shared.wake();
                if unmarked.is_none() {
                    unmarked = Some(Instant::now());
                }
            }
            Step::Took(Message::Sync) | Step::Due => {
                let cut = appender.mark((shared.clock)())?;
                shared.progress().synced = cut.next.0;
                shared.progressed.notify_all();
                unmarked = None;
            }
            Step::Done => return appender.close((shared.clock)()),
        }
    }
}
