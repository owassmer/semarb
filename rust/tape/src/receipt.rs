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
//! of the tape is given: the same records in the same order, from the writer's beginning, each
//! delivered as the reader delivers it, with the stream it is on and the writer whose clocks
//! stamped it ([`Feed`]). A consumer's cut is the number of the last record it took, and a mark
//! says when records were with the drive, which is another thing.
//!
//! **Output commit.** Records are not held back until they are with the drive; a consumer has
//! them at once. What waits is an act: before any byte of an act leaves, the writer states the
//! act's tie with [`Receipt::state_synced`], which returns once the tie and everything handed
//! over before it are with the drive. The act may then leave on a record no mark covers yet, as
//! an armed act fires on the frame that meets its condition. Nothing the tape can lose while it
//! keeps the act rests on that: a tape is lost only from its end, so a tape that holds the
//! statement of the act's use holds every record before it, the one that released it among
//! them. A writer that stops between the write and the next mark leaves the tie and nothing
//! after it, which is a write interrupted, settled from the origin's own records.
//!
//! **A hold.** If more is handed over than the writer has appended and the consumers have
//! taken, beyond a bound, the hand-over waits until the writer or a consumer has made room, and
//! then says so: a statement on the channel [`HELD`] with the instants the wait began and
//! ended. Receipts stamped after a wait began may have waited in the transport, and the tape
//! says for how long.
//!
//! **A record has a place.** Every record handed over has a place in a segment, wherever it
//! falls ([`segment::has_place`]): a transport hands over what it read or wrote at once, in parts
//! the format holds, and a statement another process submits is answered with a refusal where
//! it has none. A record with no place is a defect of the code that handed it over. It ends that
//! thread at the hand-over, before the record takes a place, so the writer never meets a record
//! it cannot append and no consumer is fed one the file will not hold; every other thread goes
//! on.
//!
//! **Beginning and stopping.** A writer's first record is its beginning. If the writer before
//! it stopped without saying so, its next records say that it has. Its last record, when the
//! tape is closed, says that it stopped, which ends every stream it held.

use std::fmt;
use std::io;
use std::marker::PhantomData;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::directory::{self, Appender, Delivered, Grade};
use crate::encoding::Fault;
use crate::record::{
    Cut, Frame, Live, Opened, Record, Run, RunId, Seq, Stamp, StreamId, What, Why,
};
use crate::segment;
use crate::submission::Submissions;

/// The channel of a hold, the tape's own: each statement on it is a [`Held`].
pub const HELD: &str = "tape/held";

/// The channel a writer states why it stops on, the tape's own: each statement on it is the cause,
/// as UTF-8 text, of the stop that follows it, stated when the stop begins (the watch's bound, the
/// volume's floor, an operator's request), so a gap the stop leaves has its cause on the tape.
pub const STOPPING: &str = "tape/stopping";

/// A hold: the instant the hand-over began to wait for room, and the instant it went on.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Held {
    pub from: Stamp,
    pub to: Stamp,
}

impl Held {
    /// Its statement's bytes: four little-endian 64-bit numbers, the wall and monotonic
    /// instants at which the hand-over began to wait, and those at which it went on.
    pub fn bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(32);
        for instant in [
            self.from.wall_ns,
            self.from.monotonic_ns,
            self.to.wall_ns,
            self.to.monotonic_ns,
        ] {
            bytes.extend_from_slice(&instant.to_le_bytes());
        }
        bytes
    }

    /// The hold a statement's bytes state, where they are one hold's whole: its four instants,
    /// the monotonic one at which it went on no earlier than the one at which it began. The wall
    /// clock may be set back during a wait; the monotonic clock is never set.
    pub fn of(bytes: &[u8]) -> Result<Held, Fault> {
        let Ok(instants) = <&[u8; 32]>::try_from(bytes) else {
            return Err(if bytes.len() < 32 {
                Fault::Short
            } else {
                Fault::Long
            });
        };
        let at = |place: usize| {
            let mut word = [0u8; 8];
            word.copy_from_slice(&instants[place..place + 8]);
            u64::from_le_bytes(word)
        };
        let held = Held {
            from: Stamp {
                wall_ns: at(0),
                monotonic_ns: at(8),
            },
            to: Stamp {
                wall_ns: at(16),
                monotonic_ns: at(24),
            },
        };
        if held.to.monotonic_ns < held.from.monotonic_ns {
            return Err(Fault::Order);
        }
        Ok(held)
    }

    /// How long the hand-over waited, in nanoseconds on the monotonic clock.
    pub fn waited_ns(&self) -> u64 {
        self.to
            .monotonic_ns
            .checked_sub(self.from.monotonic_ns)
            .expect("a hold of its form ends no earlier than it begins")
    }
}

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

/// That a record is with the drive: it and every record before it are in the tape's file and
/// given to the drive, so the death of the process leaves it on the tape. What a crash of the host
/// or a loss of power leaves is the drive's to say (`directory`'s sync). Only
/// [`Receipt::state_synced`] makes one, once for its record, and only to the writer that handed
/// the record over. It is neither copied nor cloned, so whatever holds it holds the one witness
/// of that record, and spends it by taking it by value. It is bound to the tape that made it and
/// to its record. When the record happened is the record's own stamp, the appender's reading as
/// it took its place.
#[derive(Debug, PartialEq, Eq)]
pub struct Synced {
    tape: u64,
    /// The run that handed the record over.
    run: RunId,
    record: Seq,
    /// How far the record is with the drive: past the death of the process, or past a crash of the
    /// host and a loss of power too.
    grade: Grade,
}

impl Synced {
    /// The record it is the witness of.
    pub fn record(&self) -> Seq {
        self.record
    }

    /// How far the record is with the drive.
    pub fn grade(&self) -> Grade {
        self.grade
    }

    /// Whether this is the witness of that record of the tape this receipt is the way in to.
    pub fn witnesses(&self, receipt: &Receipt, record: Seq) -> bool {
        self.tape == receipt.shared.tape && self.record == record
    }
}

/// The tapes this process has opened, numbered as each is opened, so a witness is bound to the
/// tape that made it.
static OPENED: AtomicU64 = AtomicU64::new(0);

/// When a record handed over happened.
enum When {
    /// At an instant its caller read.
    At(Stamp),
    /// As it takes its place: the appender reads its clock then, holding the order, after any wait
    /// for room.
    Placed,
}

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
    /// Mark and sync now, at a grade.
    Sync(Grade),
}

/// What a consumer's queue carries: a record handed over, or a wake for the consumer that waits
/// for its next record ([`Waker`]).
enum Fed {
    Record(Arc<Record>),
    Wake,
}

struct Order {
    /// The place the next record takes.
    next: u64,
    /// The bytes of every record handed over.
    handed: u64,
    /// The writer's queue. None once the tape is closed.
    writer: Option<Sender<Message>>,
    /// How many writes are entered on the run's streams and not yet left: the run does not stop
    /// while one is.
    entered: u64,
    /// The run has begun to stop: no write is entered after this.
    stopping: bool,
    /// Each consumer's queue, and the bytes it has taken.
    feeds: Vec<(Sender<Fed>, Arc<AtomicU64>)>,
}

struct Progress {
    /// Every record before this place is with the drive, past the death of the process.
    synced: u64,
    /// Every record before this place is with the drive past a crash of the host or a loss of
    /// power too.
    drive_synced: u64,
    /// The fault the writer stopped at, once it has.
    stopped: Option<Arc<directory::Error>>,
}

struct Shared {
    /// The tape's number among those this process has opened.
    tape: u64,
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
    /// The run this writer is, as its beginning states it.
    run: Run,
    /// Signalled when an entered write leaves, for a stop that waits for every one.
    drained: Condvar,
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
        // Once the run has begun to stop, what is left to hand over is each entered write's
        // remainder, and a consumer may be the very thread that is stopping the run: the hold
        // then waits on the appender alone, so a stop never waits on itself.
        if !order.stopping {
            for (_, taken) in &order.feeds {
                done = done.min(taken.load(Ordering::SeqCst));
            }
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
            .retain(|(feed, _)| feed.send(Fed::Record(record.clone())).is_ok());
        order.next += 1;
        order.handed += bytes;
        Ok(seq)
    }

    fn hand(&self, run: RunId, at: Stamp, what: What) -> Result<Seq, Shut> {
        self.hand_when(run, When::At(at), what)
    }

    /// Hand a record over, stamped as `when` says, and give its place.
    fn hand_when(&self, run: RunId, when: When, what: What) -> Result<Seq, Shut> {
        // A record with no place in a segment would stop the writer, and the tape with it,
        // after its consumers had been fed it. No caller hands one over, so one that does has a
        // defect, which ends the caller's thread here, before the record takes a place.
        let item = segment::item_bytes(&what);
        assert!(
            item <= segment::ITEM_BYTES,
            "a record whose item takes {item} bytes was handed over; a segment holds no item \
             over 2^28 bytes"
        );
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
            let held = What::Stated {
                run,
                channel: HELD.to_owned(),
                bytes: Held { from, to }.bytes(),
            };
            self.place(&mut order, to, held)?;
        }
        let at = match when {
            When::At(at) => at,
            When::Placed => (self.clock)(),
        };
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

    /// The run this writer is, as its beginning states it: its process, its binary, and the host,
    /// boot and clock every record it writes is stamped on. A reader delivers each of its records
    /// with this run as its writer.
    pub fn writer(&self) -> &Run {
        &self.shared.run
    }

    /// The current tape sequence cut (the index the next handed-over record will take).
    pub fn next_seq(&self) -> Seq {
        Seq(self.shared.order().next)
    }

    /// This moment, on the clock the tape was opened with.
    pub(crate) fn stamp(&self) -> Stamp {
        (self.shared.clock)()
    }

    /// The clock the tape was opened with. Whatever stamps a record of this writer's reads it,
    /// so every stamp of the run is a reading of the one clock its run names.
    pub fn clock(&self) -> Clock {
        self.shared.clock.clone()
    }

    /// Hand over a record this writer makes, at an instant.
    pub(crate) fn hand_over(&self, what: What, at: Stamp) -> Result<Seq, Shut> {
        self.shared.hand(self.run, at, what)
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
            transport: transport.to_owned(),
            endpoint: endpoint.to_owned(),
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

    /// The writer states something of its own, on one of its own channels, and returns once the
    /// record is with the drive past the death of the process: what the one sender states before
    /// an act's bytes leave. The record is stamped by the appender as it takes its place, after any
    /// wait for room, so its stamp says when the commitment happened and not when its caller asked.
    pub fn state_synced(&self, channel: &str, bytes: Vec<u8>) -> Result<Synced, Shut> {
        let mut witnesses = self.state_synced_each(channel, vec![bytes], Grade::Process)?;
        Ok(witnesses
            .pop()
            .expect("one statement stated synced has one witness"))
    }

    /// State each of these statements on a channel, stamped as each takes its place, and return
    /// once all of them are with the drive at the grade asked: they are handed over in their order,
    /// then one sync covers them all, so statements stated together make one trip to the drive. The
    /// witness of each, given once, in their order, stating its grade.
    pub fn state_synced_each(
        &self,
        channel: &str,
        statements: Vec<Vec<u8>>,
        grade: Grade,
    ) -> Result<Vec<Synced>, Shut> {
        let mut records = Vec::with_capacity(statements.len());
        for bytes in statements {
            let stated = What::Stated {
                run: self.run,
                channel: channel.to_owned(),
                bytes,
            };
            records.push(self.shared.hand_when(self.run, When::Placed, stated)?);
        }
        // Every record handed over before the sync is with the drive, at its grade, when it
        // returns.
        self.sync_at(grade)?;
        Ok(records
            .into_iter()
            .map(|record| Synced {
                tape: self.shared.tape,
                run: self.run,
                record,
                grade,
            })
            .collect())
    }

    /// Return once every record handed over before this call is with the drive past the death of
    /// the process. The number of records that then are.
    pub fn sync(&self) -> Result<Seq, Shut> {
        self.sync_at(Grade::Process)
    }

    /// Return once every record handed over before this call is with the drive at a grade. The
    /// number of records that then are, at that grade.
    pub fn sync_at(&self, grade: Grade) -> Result<Seq, Shut> {
        let wanted = {
            let order = self.shared.order();
            let Some(writer) = &order.writer else {
                return Err(self.shared.shut());
            };
            if writer.send(Message::Sync(grade)).is_err() {
                return Err(self.shared.shut());
            }
            order.next
        };
        let mut progress = self.shared.progress();
        loop {
            let reached = match grade {
                Grade::Process => progress.synced,
                Grade::Drive => progress.drive_synced,
            };
            if reached >= wanted {
                return Ok(Seq(reached));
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

    /// Enter a write on the stream: refused where the stream has ended or its run has begun to
    /// stop, and while the entry is held, the run's stop waits for it, so the write's parts and
    /// its end are handed over before the run's stop. A reading taken within the entry is of this
    /// tape and this run ([`Entered::read`]).
    pub fn enter(&self) -> Result<Entered, Shut> {
        let shared = &self.receipt.shared;
        let mut order = shared.order();
        if self.ended || order.stopping || order.writer.is_none() {
            return Err(Shut::Closed);
        }
        order.entered += 1;
        Ok(Entered {
            shared: shared.clone(),
            run: self.receipt.run,
        })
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

/// What a consumer finds when it asks without waiting.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the consumer; a box \
              would add an allocation to every record fed"
)]
#[derive(Debug)]
pub enum Polled {
    /// The next record, as a reader of the tape delivers it.
    Record(Delivered),
    /// Nothing has been handed over since the last record it took.
    Nothing,
    /// The tape is closed, and every record has been given.
    Closed,
}

/// A consumer's feed: every record, in the tape's order, from the writer's beginning, each
/// delivered as a reader of the tape delivers it, with the stream it is on and the writer whose
/// clocks stamped it. The writer's own decisions read its records here, at once, and stand where
/// a reader of its tape will.
pub struct Feed {
    records: Receiver<Fed>,
    taken: Arc<AtomicU64>,
    shared: Arc<Shared>,
    /// The writers live and the streams open at the place of the next record fed.
    live: Live,
}

impl Feed {
    /// The next record if one has been handed over.
    pub fn poll(&mut self) -> Polled {
        loop {
            match self.records.try_recv() {
                Ok(Fed::Record(record)) => return Polled::Record(self.deliver(record)),
                // A wake is for a consumer that waits; one that asks without waiting has its
                // answer already.
                Ok(Fed::Wake) => {}
                Err(mpsc::TryRecvError::Empty) => return Polled::Nothing,
                Err(mpsc::TryRecvError::Disconnected) => return Polled::Closed,
            }
        }
    }

    /// The next record, or a wake, waiting for whichever comes first. None once the tape is closed
    /// and every record given.
    pub fn next_or_woken(&mut self) -> Option<Waited> {
        match self.records.recv() {
            Ok(Fed::Record(record)) => Some(Waited::Record(self.deliver(record))),
            Ok(Fed::Wake) => Some(Waited::Woken),
            Err(mpsc::RecvError) => None,
        }
    }

    /// A way for another thread to wake this feed's consumer where it waits.
    pub fn waker(&self) -> Waker {
        Waker {
            shared: self.shared.clone(),
            taken: self.taken.clone(),
        }
    }

    /// Count a record as taken, against the bound of a hold, and deliver it at its place: what is
    /// taken of its place is read before the record is taken in, as a reader reads it.
    fn deliver(&mut self, record: Arc<Record>) -> Delivered {
        self.taken.fetch_add(weight(&record.what), Ordering::SeqCst);
        self.shared.wake();
        let record = Arc::unwrap_or_clone(record);
        let seq = record.seq;
        let delivered = directory::delivered_at(&self.live, record).expect(
            "receipt hands over only records that name a writer that is live and a stream that \
             is open where they stand",
        );
        let lawful = self.live.take(seq, &delivered.record.what);
        assert!(lawful, "a record delivered at its place is taken in there");
        delivered
    }
}

impl Iterator for Feed {
    type Item = Delivered;

    /// The next record, waiting for it. None once the tape is closed and every record given.
    fn next(&mut self) -> Option<Delivered> {
        loop {
            match self.next_or_woken()? {
                Waited::Record(delivered) => return Some(delivered),
                Waited::Woken => {}
            }
        }
    }
}

/// What a consumer finds when it waits on its feed.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the consumer; a box \
              would add an allocation to every record fed"
)]
#[derive(Debug)]
pub enum Waited {
    /// The next record, as a reader of the tape delivers it.
    Record(Delivered),
    /// Another thread woke it ([`Waker::wake`]), after every record handed over before the wake.
    Woken,
}

/// A way to wake one feed's consumer where it waits for its next record, from another thread: so a
/// thread that waits for records and for word from other threads waits in one place. It wakes
/// through the tape's own queue to that feed, so a feed the tape feeds no longer is not woken, and
/// no waker keeps a closed tape's feed from ending.
#[derive(Clone)]
pub struct Waker {
    shared: Arc<Shared>,
    taken: Arc<AtomicU64>,
}

impl Waker {
    /// Wake the feed's consumer: its wait returns woken, after every record handed over before
    /// this call.
    pub fn wake(&self) {
        let order = self.shared.order();
        let feed = order
            .feeds
            .iter()
            .find(|(_, taken)| Arc::ptr_eq(taken, &self.taken));
        if let Some((feed, _)) = feed {
            match feed.send(Fed::Wake) {
                // A consumer that has gone needs no waking.
                Ok(()) | Err(_) => {}
            }
        }
    }
}

/// A write entered on a stream of a run that has not begun to stop: while it is held, the run does
/// not stop. Readings taken within it are of its tape and run.
pub struct Entered {
    shared: Arc<Shared>,
    run: RunId,
}

impl Entered {
    /// A reading of the run's own clock now, naming the tape and the run it is of. It borrows the
    /// entry, so it is judged only while the write is entered:
    ///
    /// ```compile_fail,E0505
    /// fn late(stream: &tape::receipt::Stream) {
    ///     let entered = stream.enter().unwrap();
    ///     let reading = entered.read();
    ///     drop(entered);
    ///     let _ = reading.stamp();
    /// }
    /// ```
    ///
    /// ```no_run
    /// fn in_time(stream: &tape::receipt::Stream) {
    ///     let entered = stream.enter().unwrap();
    ///     let reading = entered.read();
    ///     let _ = reading.stamp();
    ///     drop(entered);
    /// }
    /// ```
    pub fn read(&self) -> Reading<'_> {
        Reading {
            stamp: (self.shared.clock)(),
            tape: self.shared.tape,
            run: self.run,
            entry: PhantomData,
        }
    }
}

impl Drop for Entered {
    /// The write has left: a stop that waits for it may go on.
    fn drop(&mut self) {
        let mut order = self.shared.order();
        order.entered -= 1;
        drop(order);
        self.shared.drained.notify_all();
    }
}

/// A reading of a run's clock taken within a write entered on one of its streams: the stamp, and
/// the tape and the run it is of. Only an entered write makes one, it lives no longer than the
/// entry, and it is neither copied nor cloned, so a reading is judged once, while its write is
/// entered, and cannot be of a run other than the one whose stream the write is on.
#[derive(Debug)]
pub struct Reading<'e> {
    stamp: Stamp,
    tape: u64,
    run: RunId,
    entry: PhantomData<&'e Entered>,
}

impl Reading<'_> {
    /// When it was taken, on the run's clock.
    pub fn stamp(&self) -> Stamp {
        self.stamp
    }

    /// Whether it was taken on the tape, and in the run, a witness is of.
    pub fn is_of(&self, witness: &Synced) -> bool {
        self.tape == witness.tape && self.run == witness.run
    }
}

impl Feed {
    /// Whether this is a feed of the tape this receipt is the way in to.
    pub fn is_of(&self, receipt: &Receipt) -> bool {
        Arc::ptr_eq(&self.shared, &receipt.shared)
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
    directory: PathBuf,
    receipt: Receipt,
    writer: JoinHandle<Result<Cut, Arc<directory::Error>>>,
}

impl Tape {
    /// The directory the tape is the tape of.
    pub fn directory(&self) -> &Path {
        &self.directory
    }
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
    let beginning = appender.beginning(run.clone());
    // What is live where the writer's beginning stands: each feed reads the first record it is
    // fed against it.
    let at_beginning = appender.live().clone();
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
        tape: OPENED.fetch_add(1, Ordering::SeqCst),
        order: Mutex::new(Order {
            next: name.0 .0,
            handed: 0,
            writer: Some(to_writer),
            feeds: senders,
            entered: 0,
            stopping: false,
        }),
        room: Condvar::new(),
        waiting: AtomicU64::new(0),
        progress: Mutex::new(Progress {
            synced: name.0 .0,
            drive_synced: name.0 .0,
            stopped: None,
        }),
        progressed: Condvar::new(),
        appended: AtomicU64::new(0),
        clock,
        hold_bytes: settings.hold_bytes,
        run,
        drained: Condvar::new(),
    });
    let feeds = queues
        .into_iter()
        .map(|(records, taken)| Feed {
            records,
            taken,
            shared: shared.clone(),
            live: at_beginning.clone(),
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
    Ok((
        Tape {
            directory: directory.to_owned(),
            receipt,
            writer,
        },
        feeds,
    ))
}

impl Tape {
    /// The way in, to be cloned to each thread that hands records over.
    pub fn receipt(&self) -> Receipt {
        self.receipt.clone()
    }

    /// Take statements other processes submit on these channels, each written as this writer's
    /// record on its channel (`submission`).
    pub fn take_submissions(&self, channels: Vec<String>) -> io::Result<Submissions> {
        Submissions::open(&self.directory, self.receipt.clone(), channels)
    }

    /// Begin the run's stop ([`Stopper::begin`]).
    pub fn begin_stop(&self) {
        self.stopper().begin();
    }

    /// A way for any thread to begin the run's stop, whatever the thread that will close the tape
    /// is doing.
    pub fn stopper(&self) -> Stopper {
        Stopper {
            shared: self.receipt.shared.clone(),
        }
    }

    /// End the run without saying it stopped, as a crash ends it, but with everything handed over
    /// kept: no write is entered from here, nothing more is taken, and the writer thread appends
    /// what was handed over, marks, and closes its segment. The run's stop is then said by the
    /// writer that takes the tape next, as for any writer that stopped without saying so. A run
    /// abandons where it cannot attest what saying it stopped attests, that every right it made has
    /// its use on the tape: so the tape leaves those acts as a crash leaves them, possibly sent.
    /// What a write still entered hands over after this is refused, as a crash refuses it. The cut
    /// the tape stands at.
    pub fn abandon(self) -> Result<Cut, Shut> {
        let shared = &self.receipt.shared;
        {
            let mut order = shared.order();
            order.stopping = true;
            order.writer = None;
            order.feeds.clear();
        }
        // A hand-over that waits for room is told the tape takes nothing more.
        shared.room.notify_all();
        match self.writer.join() {
            Ok(Ok(cut)) => Ok(cut),
            Ok(Err(error)) => Err(Shut::Failed(error)),
            Err(_) => Err(Shut::Panicked),
        }
    }

    /// Close the tape: the writer says it stopped, which ends every stream it still held, and
    /// nothing more is taken. The writer thread appends what was handed over, marks, and
    /// closes its segment, and every consumer's feed ends. The cut the tape stops at.
    pub fn close(self) -> Result<Cut, Shut> {
        let shared = &self.receipt.shared;
        let said = {
            let mut order = shared.order();
            // No write is entered after this, and every write entered goes on to hand over its
            // parts and its end before the run says it stopped.
            order.stopping = true;
            // A hand-over that waits for room counts the appender alone from now.
            shared.room.notify_all();
            while order.entered > 0 {
                order = shared
                    .drained
                    .wait(order)
                    .expect("no thread panics holding the order");
            }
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

/// A way to begin a run's stop from any thread ([`Tape::stopper`]).
#[derive(Clone)]
pub struct Stopper {
    shared: Arc<Shared>,
}

impl Stopper {
    /// Begin the run's stop: no write is entered on its streams from here, and the hold counts the
    /// appender alone, so whatever the run still hands over while it drains (an entered write's
    /// remainder, the statement of a use) never waits on a consumer, which may be the very thread
    /// that is stopping the run. A write entered before goes on, and the run does not stop while
    /// it is held. Statements are still taken until the tape is closed. Beginning it again changes
    /// nothing.
    pub fn begin(&self) {
        self.shared.order().stopping = true;
        // A hand-over that waits for room counts the appender alone from now.
        self.shared.room.notify_all();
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
            Step::Took(Message::Sync(grade)) => {
                let cut = appender.mark((shared.clock)(), grade)?;
                {
                    let mut progress = shared.progress();
                    progress.synced = cut.next.0;
                    if grade == Grade::Drive {
                        progress.drive_synced = cut.next.0;
                    }
                }
                shared.progressed.notify_all();
                unmarked = None;
            }
            Step::Due => {
                let cut = appender.mark((shared.clock)(), Grade::Process)?;
                shared.progress().synced = cut.next.0;
                shared.progressed.notify_all();
                unmarked = None;
            }
            Step::Done => return appender.close((shared.clock)()),
        }
    }
}
