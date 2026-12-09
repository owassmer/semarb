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
//! A watch on the fold ([`Watchdog`]) ends the run once a record handed over has waited a bound
//! without the fold taking it, whether the fold has stopped or takes records more slowly than they
//! come. Either way the run would keep every connection open while what it holds is acted on late
//! or never, so the run ends instead, and its sockets close with it, which is what a venue's
//! cancel on disconnect waits for.
//!
//! # Its acts
//!
//! A run carries out its acts ([`Custodian::carry`], the loop in [`acts`]): it states every scope
//! it carries and every connection it opens, ties each act its fold admits, makes the right to send it of the tie's witness and
//! its own fold, spends the right on the connection the act goes on, and states the use. Its stop
//! is a crash with a grace period, and begins at its request, from whichever thread asks: its
//! writes end and every connection's socket is shut there; then every connection's owner states
//! the use of each right it holds and is joined, every tie made durable as it stopped is given its
//! use, and the run says it stopped. Where it cannot attest that every right it made has its use,
//! it abandons the tape instead, as a crash leaves it.

#![forbid(unsafe_code)]

pub mod acts;
pub mod endpoints;

pub use acts::{Carrying, Endpoint, Stop, TwsStart};
pub use endpoints::Served;

use std::collections::VecDeque;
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
use exact::view::{Desk, View, Writers};
use intake::door::{DESK_SOURCE, INSTRUCTS_ON, SENDS_ON};
use intake::fold::{Fold, NotACatalog, NotOwn, NotTaken, Own, Took};
use tape::directory::Delivered;
use tape::receipt::{self, Clock, Receipt, Settings, Shut, Tape};
use tape::record::{Cut, Run};
use tape::source::{Source, SOURCE};
use tape::submission::Submissions;

/// The view of the empty prefix of the desk the custodian serves, under the catalog's
/// descriptions, the writers it states for each log, and its terms, whose channels are the
/// door's.
pub fn view(descriptions: Descriptions, writers: Writers, terms: Terms) -> View {
    let desk = Desk {
        instructs_on: Text::from_bytes(INSTRUCTS_ON.as_bytes()),
        sends_on: Text::from_bytes(SENDS_ON.as_bytes()),
    };
    View::of_desk(descriptions, writers, terms, desk).expect("the desk's two channels are two")
}

/// Why a run of the custodian could not begin, or took its tape no further.
#[derive(Debug)]
pub enum Stopped {
    /// The tape could not be taken, or takes nothing more.
    Tape(Shut),
    /// The catalog's bytes are no catalog the door reads a tape by.
    Catalog(NotACatalog),
    /// The fold of the run's own tape could not be opened.
    Own(NotOwn),
    /// The fold took a record no further.
    Fold(NotTaken),
    /// The desk's submissions could not be taken.
    Submissions(io::Error),
    /// The run abandoned its tape: it could not attest that every right it made has its use on the
    /// tape, so nothing says it stopped, and its acts stand as a crash leaves them.
    Abandoned { why: String },
}

impl fmt::Display for Stopped {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Stopped::Tape(shut) => write!(f, "the tape: {shut}"),
            Stopped::Catalog(error) => write!(f, "{error}"),
            Stopped::Own(not_own) => write!(f, "the fold of this run's tape: {not_own}"),
            Stopped::Fold(not_taken) => write!(f, "the fold took a record no further: {not_taken}"),
            Stopped::Submissions(error) => write!(f, "the desk's submissions: {error}"),
            Stopped::Abandoned { why } => write!(
                f,
                "the run abandoned its tape, as a crash leaves it, since {why}"
            ),
        }
    }
}

impl std::error::Error for Stopped {}

/// One run of the custodian: its tape, taken for it, and its fold, at the record it has reached.
pub struct Custodian {
    tape: Tape,
    /// The fold of the run's own tape, which holds the tape's way in with it.
    own: Own,
    submissions: Submissions,
    /// How many records the fold has taken, which is the place of the next it takes.
    taken: Arc<AtomicU64>,
    /// The run has begun to stop ([`Stop`]).
    stopping: Arc<AtomicBool>,
    /// The stop's cause has been stated.
    said: Arc<AtomicBool>,
    /// The sockets of the run's connections, which its stop shuts.
    sockets: Arc<acts::Sockets>,
}

impl Custodian {
    /// Take the tape of a directory for a run: open it, so the run's beginning takes the next
    /// place, and state the run's source right after it (`tape::source`: the program, the source
    /// it was built from, and the catalog it reads by, as read); read every record before the
    /// run's beginning through the reader into the fold, which reads the tape by the compiled
    /// catalog; and take the desk's statements on its channels, its instructions and the source
    /// each desk process states of itself. The fold then stands at the run's beginning, and takes
    /// the run's own records from its feed.
    pub fn open(
        directory: &Path,
        settings: &Settings,
        run: Run,
        clock: Clock,
        catalog: &[u8],
        source: &Source,
    ) -> Result<Custodian, Stopped> {
        let fold = Fold::of_catalog(catalog, view).map_err(Stopped::Catalog)?;
        let fed = Settings {
            feeds: 1,
            ..settings.clone()
        };
        let (tape, mut feeds) =
            receipt::open(directory, &fed, run, clock).map_err(Stopped::Tape)?;
        let receipt = tape.receipt();
        receipt
            .state(SOURCE, source.bytes(), (receipt.clock())())
            .map_err(Stopped::Tape)?;
        let feed = feeds.pop().expect("a tape opened with one feed gives one");
        let own = Own::open(&tape, feed, fold).map_err(Stopped::Own)?;
        let beginning = own.receipt().run().0 .0;
        let submissions = tape
            .take_submissions(vec![INSTRUCTS_ON.to_owned(), DESK_SOURCE.to_owned()])
            .map_err(Stopped::Submissions)?;
        Ok(Custodian {
            tape,
            own,
            submissions,
            taken: Arc::new(AtomicU64::new(beginning)),
            stopping: Arc::new(AtomicBool::new(false)),
            said: Arc::new(AtomicBool::new(false)),
            sockets: Arc::new(acts::Sockets::default()),
        })
    }

    /// A way for another thread to stop the run, which begins at its request ([`Stop::request`]).
    pub fn stop(&self) -> Stop {
        Stop::new(
            self.stopping.clone(),
            self.tape.stopper(),
            self.receipt(),
            self.said.clone(),
            self.sockets.clone(),
            self.own.waker(),
        )
    }

    /// Carry out the acts the run's fold admits, until the run is asked to stop ([`Custodian::stop`])
    /// or its tape is closed; then stop the run in order ([`acts`]). The cut the tape stops at.
    pub fn carry(self, carrying: Carrying) -> Result<Cut, Stopped> {
        acts::carry(self, carrying)
    }

    /// The way in to the run's tape, to be cloned to each thread that hands records over.
    pub fn receipt(&self) -> Receipt {
        self.own.receipt().clone()
    }

    /// The fold of the run's own tape: what a right to send is made of, with a tie's witness.
    pub fn own(&self) -> &Own {
        &self.own
    }

    /// The view after every record the fold has taken.
    pub fn view(&self) -> &View {
        self.own.view()
    }

    /// The next record the run hands over, waiting for it, and what it came to in the fold. None
    /// once the tape is closed and every record taken.
    pub fn take_next(&mut self) -> Option<Result<(Delivered, Took), Stopped>> {
        let taken = self.own.take_next()?;
        Some(self.counted(taken))
    }

    /// The next record the run has handed over, if one waits, and what it came to in the fold.
    pub fn take_waiting(&mut self) -> Option<Result<(Delivered, Took), Stopped>> {
        let taken = self.own.take_waiting()?;
        Some(self.counted(taken))
    }

    /// A record the fold took, counted for the watch.
    fn counted(
        &self,
        taken: Result<(Delivered, Took), NotTaken>,
    ) -> Result<(Delivered, Took), Stopped> {
        let (delivered, took) = taken.map_err(Stopped::Fold)?;
        self.taken
            .store(delivered.record.seq.0 + 1, Ordering::SeqCst);
        Ok((delivered, took))
    }

    /// A watch on this run's fold, which calls `end` once a record handed over has waited `bound`
    /// without the fold taking it ([`Watchdog`]).
    pub fn watch(&self, bound: Duration, end: impl FnOnce() + Send + 'static) -> Watchdog {
        Watchdog::start(self.receipt(), self.taken.clone(), bound, end)
    }

    /// End the run: take no more submissions, and close the tape, the writer saying it stopped.
    /// The cut the tape stops at.
    pub fn close(self) -> Result<Cut, Stopped> {
        self.submissions.close().map_err(Stopped::Submissions)?;
        self.tape.close().map_err(Stopped::Tape)
    }

    /// End the run without saying it stopped ([`Tape::abandon`]): take no more submissions, and
    /// keep everything handed over, as a crash leaves the tape. The cut the tape stands at.
    pub fn abandon(self) -> Result<Cut, Stopped> {
        let submissions = self.submissions.close();
        let abandoned = self.tape.abandon().map_err(Stopped::Tape);
        submissions.map_err(Stopped::Submissions)?;
        abandoned
    }
}

/// A watch on a run's fold: once the oldest record handed over that the fold has not taken has
/// waited a bound, the run's end is called, once. It is called no sooner, and no later than five
/// quarters of the bound after that record was handed over, give or take the scheduler's lateness.
/// So a fold that has stopped is ended, and so is one that still takes records but more slowly
/// than they are handed over, whose oldest record has waited longer at every look.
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

/// Look at the fold four times a bound, and call the end once the oldest record it has not taken
/// has waited the bound by the looks ([`Looks`]); then look no more.
fn watch(
    receipt: &Receipt,
    taken: &AtomicU64,
    bound: Duration,
    stop: &AtomicBool,
    end: impl FnOnce(),
) {
    let mut looks = Looks::default();
    while !stop.load(Ordering::SeqCst) {
        thread::sleep(bound / 4);
        // The place is read before the instant, so every record before it was handed over by then.
        let handed = receipt.next_seq().0;
        let at = Instant::now();
        let waited = looks.look(handed, at, taken.load(Ordering::SeqCst));
        if waited.is_some_and(|waited| waited >= bound) {
            end();
            return;
        }
    }
}

/// What the watch has seen of a run's tape: as much as says how long the oldest record the fold
/// has not taken has waited.
///
/// Each look notes the place of the next record to be handed over, and the instant by which every
/// record before that place had been. The oldest record the fold has not taken is at the place of
/// how many it has taken, and the first look that noted a place past it is the earliest instant it
/// is known to have been handed over by: the time since that look is how long, at least, it has
/// waited. A look that found nothing waiting witnesses nothing of a record handed over after it.
/// With looks a quarter of a bound apart, the first look past a record comes within a quarter
/// bound of its hand-over, so by the looks its wait reaches the bound no later than five quarters
/// of the bound after it was handed over.
#[derive(Default)]
struct Looks {
    /// The looks that noted a place past every record the fold had taken at the latest look,
    /// oldest first: the place noted, and the instant it was noted by.
    past: VecDeque<(u64, Instant)>,
    /// The furthest place any look has noted.
    noted: u64,
}

impl Looks {
    /// A look at `at`, which found every record before place `handed` handed over by then, and the
    /// fold having taken every record before place `taken`: how long, at least, the oldest record
    /// the fold has not taken has waited, or none where it has taken every one.
    fn look(&mut self, handed: u64, at: Instant, taken: u64) -> Option<Duration> {
        if handed > self.noted {
            self.past.push_back((handed, at));
            self.noted = handed;
        }
        while let Some(&(place, _)) = self.past.front() {
            if place > taken {
                break;
            }
            self.past.pop_front();
        }
        self.past
            .front()
            .map(|&(_, first)| at.duration_since(first))
    }
}

#[cfg(test)]
mod tests {
    use std::time::{Duration, Instant};

    use super::Looks;

    fn ms(count: u64) -> Duration {
        Duration::from_millis(count)
    }

    /// A record handed over just after a look that found nothing waiting has waited only since the
    /// first look that found it. With looks every 50 ms and a bound of 200 ms, a record handed over
    /// at 10 ms has waited the bound by the look at 250 ms, and not by the look at 200 ms, when it
    /// has waited 190: counted from the look before it, it would be ended then, early.
    #[test]
    fn a_record_has_waited_since_the_first_look_that_found_it() {
        let start = Instant::now();
        let mut looks = Looks::default();
        assert_eq!(looks.look(5, start, 5), None);
        assert_eq!(looks.look(6, start + ms(50), 5), Some(ms(0)));
        assert_eq!(looks.look(6, start + ms(200), 5), Some(ms(150)));
        assert_eq!(looks.look(6, start + ms(250), 5), Some(ms(200)));
        assert_eq!(looks.look(6, start + ms(300), 6), None);
    }

    /// A fold that takes a record at every look while four are handed over between looks leaves
    /// its oldest record waiting longer as the looks go on, though it never stops taking, until
    /// that record has waited the bound of 200 ms.
    #[test]
    fn a_fold_that_falls_behind_leaves_its_oldest_record_waiting_longer() {
        let start = Instant::now();
        let mut looks = Looks::default();
        let waits: Vec<Duration> = (0..8)
            .map(|look: u64| {
                looks
                    .look(4 * (look + 1), start + ms(50 * look), look + 1)
                    .expect("records wait at every look")
            })
            .collect();
        assert_eq!(
            waits,
            [0, 50, 100, 100, 150, 200, 250, 250].map(ms).to_vec()
        );
    }
}
