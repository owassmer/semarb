//! Receipt: the one way a record enters the tape.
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
//! of the tape is given: the same records in the same order.
//!
//! **Output commit.** Records are not held back until they are with the drive; a consumer has
//! them at once. What waits is an act: before the desk puts bytes on a connection, it states
//! its instruction and calls [`Receipt::sync`], which returns once everything handed over
//! before the call is with the drive. So whatever left the desk, the tape holds what it
//! depended on, and a writer that stops takes with it only records that nothing sent rested on.
//!
//! **A hold.** If more is handed over than the writer has appended and the consumers have
//! taken, beyond a bound, the hand-over waits, and then says so: a statement on the channel
//! [`HELD`] with the instants the wait began and ended. Receipts stamped after a wait began may
//! have waited in the transport, and the tape says for how long.

use std::fmt;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use crate::directory::{self, Appender};
use crate::record::{ConnectionId, Cut, Frame, Opened, Record, Run, RunId, Seq, Stamp, What, Why};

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

/// The source of the stamps receipt makes itself: of a mark, of a hold, of a writer's beginning.
pub type Clock = Arc<dyn Fn() -> Stamp + Send + Sync>;

/// The tape takes nothing more, and why.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stopped {
    pub why: String,
}

impl fmt::Display for Stopped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "the tape takes nothing more: {}", self.why)
    }
}

impl std::error::Error for Stopped {}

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
    /// Why the writer stopped, once it has.
    stopped: Option<String>,
}

struct Shared {
    order: Mutex<Order>,
    /// Signalled when the writer appends, for a hand-over that waits.
    room: Condvar,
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
        What::Received { frame, .. } | What::Sent { frame, .. } => frame.bytes().len(),
        What::Stated { bytes, .. } => bytes.len(),
        What::Began(_) | What::Opened(_) | What::Ended { .. } => 0,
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

    fn stopped(&self) -> Stopped {
        let why = match &self.progress().stopped {
            Some(why) => why.clone(),
            None => "it is closed".to_owned(),
        };
        Stopped { why }
    }

    /// The bytes handed over that the writer has not appended or some consumer has not taken.
    fn outstanding(&self, order: &Order) -> u64 {
        let mut done = self.appended.load(Ordering::Acquire);
        for (_, taken) in &order.feeds {
            done = done.min(taken.load(Ordering::Acquire));
        }
        order.handed - done
    }

    /// Give a record its place, and give it to the writer and to every consumer.
    fn place(&self, order: &mut Order, at: Stamp, what: What) -> Result<Seq, Stopped> {
        let Some(writer) = &order.writer else {
            return Err(self.stopped());
        };
        let seq = Seq(order.next);
        let bytes = weight(&what);
        let record = Arc::new(Record { seq, at, what });
        if writer.send(Message::Record(record.clone())).is_err() {
            order.writer = None;
            return Err(self.stopped());
        }
        // A consumer that has gone is fed no more, and no hold waits for it.
        order
            .feeds
            .retain(|(feed, _)| feed.send(record.clone()).is_ok());
        order.next += 1;
        order.handed += bytes;
        Ok(seq)
    }

    fn hand(&self, run: RunId, at: Stamp, what: What) -> Result<Seq, Stopped> {
        let bytes = weight(&what);
        let mut order = self.order();
        if self.outstanding(&order) > 0 && self.outstanding(&order) + bytes > self.hold_bytes {
            let from = (self.clock)();
            while self.outstanding(&order) > 0 && self.outstanding(&order) + bytes > self.hold_bytes
            {
                if order.writer.is_none() || self.progress().stopped.is_some() {
                    return Err(self.stopped());
                }
                // A consumer taking a record signals nobody, so the wait also ends by itself.
                order = self
                    .room
                    .wait_timeout(order, Duration::from_millis(2))
                    .expect("no thread panics holding the order")
                    .0;
            }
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

    /// A connection opened, at an instant.
    pub fn open(
        &self,
        origin: &str,
        channel: &str,
        endpoint: &str,
        at: Stamp,
    ) -> Result<Connection, Stopped> {
        let opened = What::Opened(Opened {
            run: self.run,
            origin: origin.to_owned(),
            channel: channel.to_owned(),
            endpoint: endpoint.to_owned(),
        });
        let seq = self.shared.hand(self.run, at, opened)?;
        Ok(Connection {
            receipt: self.clone(),
            name: ConnectionId(seq),
            ended: false,
        })
    }

    /// The desk states something of its own, on one of its own channels.
    pub fn state(&self, channel: &str, bytes: Vec<u8>, at: Stamp) -> Result<Seq, Stopped> {
        let stated = What::Stated {
            run: self.run,
            channel: channel.to_owned(),
            bytes,
        };
        self.shared.hand(self.run, at, stated)
    }

    /// Return once every record handed over before this call is with the drive. The number of
    /// records that then are.
    pub fn sync(&self) -> Result<Seq, Stopped> {
        let wanted = {
            let order = self.shared.order();
            let Some(writer) = &order.writer else {
                return Err(self.shared.stopped());
            };
            if writer.send(Message::Sync).is_err() {
                return Err(self.shared.stopped());
            }
            order.next
        };
        let mut progress = self.shared.progress();
        loop {
            if progress.synced >= wanted {
                return Ok(Seq(progress.synced));
            }
            if let Some(why) = &progress.stopped {
                return Err(Stopped { why: why.clone() });
            }
            progress = self
                .shared
                .progressed
                .wait(progress)
                .expect("no thread panics holding the progress");
        }
    }
}

/// An open connection. Ending it gives it up, so nothing is received on it afterwards.
pub struct Connection {
    receipt: Receipt,
    name: ConnectionId,
    ended: bool,
}

impl Connection {
    /// The connection's name on the tape.
    pub fn name(&self) -> ConnectionId {
        self.name
    }

    /// Bytes arrived on the connection, at an instant.
    pub fn received(&self, frame: Frame, at: Stamp) -> Result<Seq, Stopped> {
        let received = What::Received {
            connection: self.name,
            frame,
        };
        self.receipt.shared.hand(self.receipt.run, at, received)
    }

    /// The desk put bytes on the connection, at an instant.
    pub fn sent(&self, frame: Frame, at: Stamp) -> Result<Seq, Stopped> {
        let sent = What::Sent {
            connection: self.name,
            frame,
        };
        self.receipt.shared.hand(self.receipt.run, at, sent)
    }

    /// Reading of the connection ended, at an instant.
    pub fn end(mut self, why: Why, at: Stamp) -> Result<Seq, Stopped> {
        self.ended = true;
        let ended = What::Ended {
            connection: self.name,
            why,
        };
        self.receipt.shared.hand(self.receipt.run, at, ended)
    }
}

impl Drop for Connection {
    /// A connection given up without its end stated has ended all the same: whatever held it
    /// reads it no more.
    fn drop(&mut self) {
        if !self.ended {
            let ended = What::Ended {
                connection: self.name,
                why: Why::Failed("the connection was given up without its end stated".to_owned()),
            };
            let at = (self.receipt.shared.clock)();
            // A tape that takes nothing more cannot take this either, and there is nobody to
            // tell.
            let _ = self.receipt.shared.hand(self.receipt.run, at, ended);
        }
    }
}

/// A consumer's feed: every record, in the tape's order, from the writer's beginning.
pub struct Feed {
    records: Receiver<Arc<Record>>,
    taken: Arc<AtomicU64>,
}

impl Feed {
    /// The next record if one has been handed over.
    pub fn poll(&mut self) -> Option<Arc<Record>> {
        match self.records.try_recv() {
            Ok(record) => Some(self.tally(record)),
            Err(mpsc::TryRecvError::Empty | mpsc::TryRecvError::Disconnected) => None,
        }
    }

    /// Count a record as taken, against the bound of a hold.
    fn tally(&self, record: Arc<Record>) -> Arc<Record> {
        self.taken
            .fetch_add(weight(&record.what), Ordering::Release);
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

/// An open tape: its writer thread, for as long as this lives.
pub struct Tape {
    receipt: Receipt,
    writer: JoinHandle<Result<Cut, directory::Error>>,
}

/// Open the tape of a directory for one writer. The writer's beginning is its first record,
/// and its place is the writer's name.
pub fn open(
    directory: &Path,
    settings: &Settings,
    run: Run,
    clock: Clock,
) -> Result<(Tape, Vec<Feed>), directory::Error> {
    let appender = Appender::open(directory, settings.level, settings.segment_bytes)?;
    let name = RunId(appender.next());
    let (to_writer, inbox) = mpsc::channel();
    let mut feeds = Vec::new();
    let mut senders = Vec::new();
    for _ in 0..settings.feeds {
        let (sender, records) = mpsc::channel();
        let taken = Arc::new(AtomicU64::new(0));
        senders.push((sender, taken.clone()));
        feeds.push(Feed { records, taken });
    }
    let shared = Arc::new(Shared {
        order: Mutex::new(Order {
            next: name.0 .0,
            handed: 0,
            writer: Some(to_writer),
            feeds: senders,
        }),
        room: Condvar::new(),
        progress: Mutex::new(Progress {
            synced: name.0 .0,
            stopped: None,
        }),
        progressed: Condvar::new(),
        appended: AtomicU64::new(0),
        clock,
        hold_bytes: settings.hold_bytes,
    });
    let mark_every = settings.mark_every;
    let writer = {
        let shared = shared.clone();
        thread::Builder::new()
            .name("tape writer".to_owned())
            .spawn(move || {
                let result = write(appender, &inbox, &shared, mark_every);
                let mut progress = shared.progress();
                match &result {
                    Ok(cut) => progress.synced = cut.next.0,
                    Err(error) => progress.stopped = Some(error.to_string()),
                }
                drop(progress);
                shared.progressed.notify_all();
                shared.room.notify_all();
                result
            })
            .map_err(directory::Error::Io)?
    };
    let receipt = Receipt { shared, run: name };
    let began = (receipt.shared.clock)();
    let first = receipt.shared.hand(name, began, What::Began(run));
    assert_eq!(
        first,
        Ok(name.0),
        "the writer's beginning is its first record"
    );
    Ok((Tape { receipt, writer }, feeds))
}

impl Tape {
    /// The way in, to be cloned to each thread that hands records over.
    pub fn receipt(&self) -> Receipt {
        self.receipt.clone()
    }

    /// Close the tape: nothing more is taken, the writer appends what was handed over, marks,
    /// and closes its segment, and every consumer's feed ends. The cut the tape stops at.
    /// Connections are ended before this, or their ends are not on the tape.
    pub fn close(self) -> Result<Cut, Stopped> {
        {
            let mut order = self.receipt.shared.order();
            order.writer = None;
            order.feeds.clear();
        }
        match self.writer.join() {
            Ok(Ok(cut)) => Ok(cut),
            Ok(Err(error)) => Err(Stopped {
                why: error.to_string(),
            }),
            Err(_) => Err(Stopped {
                why: "the writer thread panicked".to_owned(),
            }),
        }
    }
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
        let message = match unmarked {
            None => inbox
                .recv()
                .map_err(|mpsc::RecvError| RecvTimeoutError::Disconnected),
            Some(since) => inbox.recv_timeout(mark_every.saturating_sub(since.elapsed())),
        };
        let mut sync = false;
        match message {
            Ok(Message::Record(record)) => {
                let seq = appender.append(record.at, &record.what)?;
                assert_eq!(
                    seq, record.seq,
                    "the order handed over is the order appended"
                );
                shared
                    .appended
                    .fetch_add(weight(&record.what), Ordering::Release);
                shared.room.notify_all();
                if unmarked.is_none() {
                    unmarked = Some(Instant::now());
                }
            }
            Ok(Message::Sync) => sync = true,
            Err(RecvTimeoutError::Timeout) => {}
            Err(RecvTimeoutError::Disconnected) => return appender.close((shared.clock)()),
        }
        if sync || unmarked.is_some_and(|since| since.elapsed() >= mark_every) {
            let cut = appender.mark((shared.clock)())?;
            shared.progress().synced = cut.next.0;
            shared.progressed.notify_all();
            unmarked = None;
        }
    }
}
