//! The custodian: the one process that holds the venue keys and the sockets. It is the tape's one
//! appender and its one sender. It appends every frame of every stream it holds and the
//! statements the desk submits on its channel, folds its tape through `intake` with `exact` as its
//! gate, and sends only the hand-offs that fold releases, each tied on its own channel before its
//! bytes leave, through `wire`'s transports under the right the tie and the fold's verdict make
//! (`intake::sink`).
//!
//! In every run it carries out reads and cancels; an act that opens exposure or moves money (an
//! order, an amend, a transfer) it carries out only in a run started on Owen's word, and in any
//! other run it ties such a hand-off and withholds it.
//!
//! # A run
//!
//! A run of the custodian ([`Custodian`]) takes the tape for itself, so its beginning takes the
//! tape's next place. Every record before that place, its predecessors', it reads through the
//! tape's reader into its fold, and every record from its beginning on, its own, it takes from
//! its own feed the moment it is handed over, before any mark covers it: what its fold releases
//! is decided on the tape as it is written, not as the drive has it. Both are one fold of one
//! tape, so the run stands, record by record, where a reader of its tape will stand.
//!
//! The desk's statements reach the run as submissions on the desk's channel, each written as the
//! run's own record and so taken by its fold like any other.
//!
//! A watch on the fold ([`Watchdog`]) ends the run where records wait that the fold has not taken
//! and it has taken none for a bound: a fold that stalls would keep every connection open while
//! nothing it holds is acted on, so the run ends instead, and its sockets close with it.
//!
//! The act loop (each act the fold admits tied, the fold's verdict on the tie made the right to
//! send, and the right spent by a transport or a withhold) comes with the kernel's act that sends.

#![forbid(unsafe_code)]

use std::fmt;
use std::io;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use exact::evidence::Descriptions;
use exact::terms::Terms;
use exact::text::Text;
use exact::view::{writers, Desk, View};
use intake::door::{INSTRUCTS_ON, SENDS_ON};
use intake::fold::{Fold, NotACatalog, NotTaken, Took};
use tape::directory::{self, Delivered, Delivery, Reader};
use tape::receipt::{self, Clock, Feed, Polled, Receipt, Settings, Shut, Tape};
use tape::record::{Cut, Run};
use tape::submission::Submissions;

/// The view of the empty prefix of the desk the custodian serves, under the catalog's descriptions
/// and terms, whose channels are the door's.
pub fn view(descriptions: Descriptions, terms: Terms) -> View {
    let desk = Desk {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    let writers = writers(Vec::new()).expect("no writer stated is a table of writers");
    View::of_desk(descriptions, writers, terms, desk).expect("the desk's two channels are two")
}

/// Why a run of the custodian could not begin, or took its tape no further.
#[derive(Debug)]
pub enum Stopped {
    /// The tape could not be taken, or takes nothing more.
    Tape(Shut),
    /// The tape before the run could not be read.
    Read(directory::Error),
    /// The catalog's bytes are no catalog the door reads a tape by.
    Catalog(NotACatalog),
    /// The fold took a record no further.
    Fold(NotTaken),
    /// The tape before the run gave no more at this place, short of the run's beginning.
    Short { reached: u64, beginning: u64 },
    /// The desk's submissions could not be taken.
    Submissions(io::Error),
}

impl fmt::Display for Stopped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stopped::Tape(shut) => write!(f, "the tape: {shut}"),
            Stopped::Read(error) => write!(f, "the tape before this run: {error}"),
            Stopped::Catalog(error) => write!(f, "{error}"),
            Stopped::Fold(not_taken) => write!(f, "the fold took a record no further: {not_taken}"),
            Stopped::Short { reached, beginning } => write!(
                f,
                "the tape before this run gave no more at record {reached}, short of the run's \
                 beginning at {beginning}"
            ),
            Stopped::Submissions(error) => write!(f, "the desk's submissions: {error}"),
        }
    }
}

impl std::error::Error for Stopped {}

/// One run of the custodian: its tape, taken for it, and its fold, at the record it has reached.
pub struct Custodian {
    tape: Tape,
    receipt: Receipt,
    feed: Feed,
    fold: Fold,
    submissions: Submissions,
    /// How many records the fold has taken, which is the place of the next it takes.
    taken: Arc<AtomicU64>,
}

impl Custodian {
    /// Take the tape of a directory for a run: open it, so the run's beginning takes the next
    /// place; read every record before that place through the reader into the fold, which reads
    /// the tape by a compiled catalog; and take the desk's statements on its channel. The fold
    /// then stands at the run's beginning, and takes the run's own records from its feed.
    pub fn open(
        directory: &Path,
        settings: &Settings,
        run: Run,
        clock: Clock,
        catalog: &[u8],
    ) -> Result<Custodian, Stopped> {
        let mut fold = Fold::of_catalog(catalog, view).map_err(Stopped::Catalog)?;
        let fed = Settings {
            feeds: 1,
            ..settings.clone()
        };
        let (tape, mut feeds) =
            receipt::open(directory, &fed, run, clock).map_err(Stopped::Tape)?;
        let feed = feeds.pop().expect("a tape opened with one feed gives one");
        let receipt = tape.receipt();
        let beginning = receipt.run().0 .0;
        let mut reader = Reader::open(directory);
        let mut next = 0;
        while next < beginning {
            match reader.next_delivered().map_err(Stopped::Read)? {
                Delivery::Record(delivered) => {
                    fold.take(&delivered).map_err(Stopped::Fold)?;
                    next = delivered.record.seq.0 + 1;
                }
                Delivery::Marked { .. } => {}
                Delivery::End(_) => {
                    return Err(Stopped::Short {
                        reached: next,
                        beginning,
                    })
                }
            }
        }
        let submissions = tape
            .take_submissions(vec![INSTRUCTS_ON.to_owned()])
            .map_err(Stopped::Submissions)?;
        Ok(Custodian {
            tape,
            receipt,
            feed,
            fold,
            submissions,
            taken: Arc::new(AtomicU64::new(beginning)),
        })
    }

    /// The way in to the run's tape, to be cloned to each thread that hands records over.
    pub fn receipt(&self) -> Receipt {
        self.receipt.clone()
    }

    /// The view after every record the fold has taken.
    pub fn view(&self) -> &View {
        self.fold.view()
    }

    /// The next record the run hands over, waiting for it, and what it came to in the fold. None
    /// once the tape is closed and every record taken.
    pub fn take_next(&mut self) -> Option<Result<(Delivered, Took), Stopped>> {
        let delivered = self.feed.next()?;
        Some(self.take(delivered))
    }

    /// The next record the run has handed over, if one waits, and what it came to in the fold.
    pub fn take_waiting(&mut self) -> Option<Result<(Delivered, Took), Stopped>> {
        match self.feed.poll() {
            Polled::Record(delivered) => Some(self.take(delivered)),
            Polled::Nothing | Polled::Closed => None,
        }
    }

    fn take(&mut self, delivered: Delivered) -> Result<(Delivered, Took), Stopped> {
        let took = self.fold.take(&delivered).map_err(Stopped::Fold)?;
        self.taken
            .store(delivered.record.seq.0 + 1, Ordering::SeqCst);
        Ok((delivered, took))
    }

    /// A watch on this run's fold, which calls `end` where records wait that the fold has not
    /// taken and it has taken none for `bound`.
    pub fn watch(&self, bound: Duration, end: impl FnOnce() + Send + 'static) -> Watchdog {
        Watchdog::start(self.receipt.clone(), self.taken.clone(), bound, end)
    }

    /// End the run: take no more submissions, and close the tape, the writer saying it stopped.
    /// The cut the tape stops at.
    pub fn close(self) -> Result<Cut, Stopped> {
        self.submissions.close().map_err(Stopped::Submissions)?;
        self.tape.close().map_err(Stopped::Tape)
    }
}

/// A watch on a run's fold: where records wait that the fold has not taken, and it has taken none
/// for a bound, the run's end is called, once.
pub struct Watchdog {
    stop: Arc<AtomicBool>,
    watching: Option<JoinHandle<()>>,
}

impl Watchdog {
    /// Watch a fold that has taken `taken` records of the tape `receipt` hands records over to.
    pub fn start(
        receipt: Receipt,
        taken: Arc<AtomicU64>,
        bound: Duration,
        end: impl FnOnce() + Send + 'static,
    ) -> Watchdog {
        let stop = Arc::new(AtomicBool::new(false));
        let watching = {
            let stop = stop.clone();
            thread::Builder::new()
                .name("custodian watchdog".to_owned())
                .spawn(move || watch(&receipt, &taken, bound, &stop, end))
                .expect("a thread to watch the fold")
        };
        Watchdog {
            stop,
            watching: Some(watching),
        }
    }
}

impl Drop for Watchdog {
    fn drop(&mut self) {
        self.stop.store(true, Ordering::SeqCst);
        if let Some(watching) = self.watching.take() {
            match watching.join() {
                Ok(()) | Err(_) => {}
            }
        }
    }
}

/// Look at the fold four times a bound: where it has taken fewer records than were handed over,
/// and the number it has taken has not moved for the bound, call the end and look no more.
fn watch(
    receipt: &Receipt,
    taken: &AtomicU64,
    bound: Duration,
    stop: &AtomicBool,
    end: impl FnOnce(),
) {
    let mut last = taken.load(Ordering::SeqCst);
    let mut since = Instant::now();
    while !stop.load(Ordering::SeqCst) {
        thread::sleep(bound / 4);
        let now = taken.load(Ordering::SeqCst);
        if now != last {
            last = now;
            since = Instant::now();
            continue;
        }
        let waiting = receipt.next_seq().0 > now;
        if !waiting {
            since = Instant::now();
            continue;
        }
        if since.elapsed() >= bound {
            end();
            return;
        }
    }
}
