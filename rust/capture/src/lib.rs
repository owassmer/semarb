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
//! A fold that falls behind ends nothing. Every record it has not taken is on the tape, and it
//! takes each in turn; a right it makes late is judged at its reading against its act's own
//! deadline, so an act whose deadline passed while the fold was behind is withheld as late, never
//! sent. What stands at a venue past a stall is bounded by the venue's own terms of the order (its
//! expiry), which the decision sets and prices, and not by the run.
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

use std::fmt;
use std::io;
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;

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
            .take_submissions(vec![
                INSTRUCTS_ON.to_owned(),
                DESK_SOURCE.to_owned(),
                intake::forecast::CHANNEL.to_owned(),
            ])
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

    /// A record the fold took, counted, so the run's stop knows how far its fold stands.
    fn counted(
        &self,
        taken: Result<(Delivered, Took), NotTaken>,
    ) -> Result<(Delivered, Took), Stopped> {
        let (delivered, took) = taken.map_err(Stopped::Fold)?;
        self.taken
            .store(delivered.record.seq.0 + 1, Ordering::SeqCst);
        Ok((delivered, took))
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
