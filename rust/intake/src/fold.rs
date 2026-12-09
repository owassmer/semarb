//! The fold: each record of a tape through the door, and every record into the view.
//!
//! Both processes of the desk fold their tape this one way: the custodian, whose view releases
//! what it sends, and the desk, whose view and learned state decide. The door, each unit in
//! progress on its streams, and the view stand at one prefix of the tape. The fold takes only the
//! record at the view's cut, and each record it takes steps the view once: a frame of a flow by
//! what it gave, and any other record (a part of a unit, a transport's own frame or fault, the
//! tape's own custody) by moving the view's cut and the time the tape proves past it, so an act
//! of the desk's expires at the very record that proves its deadline over, live and replay alike.
//!
//! A record before the cut was taken already, and neither the door nor the view moves for it. A
//! record past the cut means a record before it was never taken, and a record the door refuses
//! is one no reader reads: each is a fault of the fold, never a state of the world. The fold
//! takes no record after a fault, and the view claims no prefix it has not applied.

use std::fmt;

use codec::rows_description::LoadedCatalog;
use exact::evidence::{Descriptions, Flow, Unframed};
use exact::num::{Cmp, Mag};
use exact::schema::Digest;
use exact::terms::Terms;
use exact::view::{Advanced, Applied, Gave, View};
use tape::directory::{self, Delivered, Delivery, Reader};
use tape::receipt::{Feed, Polled, Receipt, Tape, Waited, Waker};

use crate::door::{Carried, Custody, Door, NotOfItsGrammar, Passed, Refused};

/// What a record came to.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Took {
    /// A frame of a flow, applied to the view: what it gave, each act of the desk's its reading
    /// expired, and how it is not of its grammar where it is not.
    Gave {
        flow: Flow,
        gave: Gave,
        expired: Vec<Digest>,
        not_of_its_grammar: Option<NotOfItsGrammar>,
    },
    /// What a stream carries beside its whole units. The view's cut and time moved past it, and
    /// its reading expired each of these acts of the desk's.
    Carried {
        carried: Carried,
        expired: Vec<Digest>,
    },
    /// The tape's own custody. The view's cut and time moved past it, and its reading expired
    /// each of these acts of the desk's.
    Custody {
        custody: Custody,
        expired: Vec<Digest>,
    },
    /// A record before the view's cut, taken already: neither the door nor the view moved.
    NotAfter,
}

/// What the fold of a writer's own tape finds when it waits: the writer's next record and what it
/// came to, or a wake from another thread.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Awaited {
    Taken(Delivered, Took),
    Woken,
}

/// Why the fold took a record no further.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum NotTaken {
    /// The door refused it: the tape holds what no reader reads.
    Refused(Refused),
    /// It stands past the view's cut, at this place on the tape, so a record before it was never
    /// taken: the reader began past the cut, or the fold was given a record after one it did not
    /// take.
    Ahead { position: u64 },
    /// The view did not take the record at its own cut, at this place, as the next one.
    Unapplied { position: u64 },
    /// The fold took a record no further before this call, and takes none after it.
    Stopped,
}

impl fmt::Display for NotTaken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotTaken::Refused(refused) => write!(f, "the door refused a record: {refused:?}"),
            NotTaken::Ahead { position } => write!(
                f,
                "record {position} stands past the view's cut: a record before it was not taken"
            ),
            NotTaken::Unapplied { position } => write!(
                f,
                "the view did not take record {position}, at its own cut, as the next one"
            ),
            NotTaken::Stopped => write!(f, "the fold stopped before, and takes no further record"),
        }
    }
}

impl std::error::Error for NotTaken {}

/// Why a compiled catalog's bytes are no catalog the door can read a tape by: the codec's
/// words.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NotACatalog {
    pub detail: String,
}

impl fmt::Display for NotACatalog {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "not a catalog: {}", self.detail)
    }
}

impl std::error::Error for NotACatalog {}

/// Why the fold of a writer's own tape could not be opened.
#[derive(Debug)]
pub enum NotOwn {
    /// The feed is of another tape.
    NotItsFeed,
    /// The fold has taken records already, so its view is of some prefix other than this tape's.
    NotEmpty,
    /// The tape before the writer's beginning could not be read.
    Read(directory::Error),
    /// The fold took a record of the tape before the writer no further.
    Fold(NotTaken),
    /// The tape before the writer gave no more at this place, short of the writer's beginning.
    Short { reached: u64, beginning: u64 },
}

impl fmt::Display for NotOwn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NotOwn::NotItsFeed => write!(f, "the feed is of another tape"),
            NotOwn::NotEmpty => write!(f, "the fold has taken records of another prefix"),
            NotOwn::Read(error) => write!(f, "the tape before the writer: {error}"),
            NotOwn::Fold(not_taken) => write!(f, "the tape before the writer: {not_taken}"),
            NotOwn::Short { reached, beginning } => write!(
                f,
                "the tape before the writer gave no more at record {reached}, short of its \
                 beginning at {beginning}"
            ),
        }
    }
}

impl std::error::Error for NotOwn {}

/// The fold of a writer's own tape: every record before the writer's beginning, read through the
/// tape's own reader, then each of the writer's own records from its feed the moment it is handed
/// over. It is opened from the tape itself, a feed of that tape, and a fold that has taken
/// nothing, so its view is of the receipt's tape and of no other: what the custodian's right to
/// send is made of ([`crate::sink::Right::of`]), which no fold supplied beside a receipt can be.
pub struct Own {
    receipt: Receipt,
    feed: Feed,
    fold: Fold,
}

impl Own {
    /// The fold of a tape's own writer: the tape's way in, its feed, and the fold, which reads
    /// every record before the writer's beginning now and takes the writer's own from the feed.
    pub fn open(tape: &Tape, feed: Feed, mut fold: Fold) -> Result<Own, NotOwn> {
        let receipt = tape.receipt();
        if !feed.is_of(&receipt) {
            return Err(NotOwn::NotItsFeed);
        }
        if !fold.view().next().is_zero() {
            return Err(NotOwn::NotEmpty);
        }
        let beginning = receipt.run().0 .0;
        let mut reader = Reader::open(tape.directory());
        let mut next = 0;
        while next < beginning {
            match reader.next_delivered().map_err(NotOwn::Read)? {
                Delivery::Record(delivered) => {
                    fold.take(&delivered).map_err(NotOwn::Fold)?;
                    next = delivered.record.seq.0 + 1;
                }
                Delivery::Marked { .. } => {}
                Delivery::End(_) => {
                    return Err(NotOwn::Short {
                        reached: next,
                        beginning,
                    })
                }
            }
        }
        Ok(Own {
            receipt,
            feed,
            fold,
        })
    }

    /// The way in to the tape this is the fold of.
    pub fn receipt(&self) -> &Receipt {
        &self.receipt
    }

    /// The view after every record taken.
    pub fn view(&self) -> &View {
        self.fold.view()
    }

    /// The fold itself, for the right made of it.
    pub(crate) fn fold(&self) -> &Fold {
        &self.fold
    }

    /// The writer's next record, waiting for it, and what it came to. None once the tape is closed
    /// and every record taken.
    pub fn take_next(&mut self) -> Option<Result<(Delivered, Took), NotTaken>> {
        let delivered = self.feed.next()?;
        Some(self.fold.take(&delivered).map(|took| (delivered, took)))
    }

    /// The writer's next record and what it came to, or a wake ([`Own::waker`]), waiting for
    /// whichever comes first. None once the tape is closed and every record taken.
    pub fn take_next_or_woken(&mut self) -> Option<Result<Awaited, NotTaken>> {
        match self.feed.next_or_woken()? {
            Waited::Record(delivered) => Some(
                self.fold
                    .take(&delivered)
                    .map(|took| Awaited::Taken(delivered, took)),
            ),
            Waited::Woken => Some(Ok(Awaited::Woken)),
        }
    }

    /// A way for another thread to wake the thread that waits on this fold.
    pub fn waker(&self) -> Waker {
        self.feed.waker()
    }

    /// The writer's next record, if one waits, and what it came to.
    pub fn take_waiting(&mut self) -> Option<Result<(Delivered, Took), NotTaken>> {
        match self.feed.poll() {
            Polled::Record(delivered) => {
                Some(self.fold.take(&delivered).map(|took| (delivered, took)))
            }
            Polled::Nothing | Polled::Closed => None,
        }
    }
}

/// The door and the view, at the record the fold has reached.
pub struct Fold {
    door: Door,
    /// The view after every record taken. It is out of its place only while a record steps it.
    view: Option<View>,
    /// It took a record no further, and takes none after it.
    stopped: bool,
}

fn loaded(catalog: &[u8]) -> Result<LoadedCatalog, NotACatalog> {
    LoadedCatalog::from_json_bytes(catalog).map_err(|error| NotACatalog {
        detail: error.to_string(),
    })
}

impl Fold {
    /// The fold at a tape's first record, of this door and this view.
    pub fn new(door: Door, view: View) -> Fold {
        Fold {
            door,
            view: Some(view),
            stopped: false,
        }
    }

    /// The fold at a tape's first record, by a compiled catalog: the door reads streams by its
    /// channels, and the view is the caller's, made under its descriptions, the writers it
    /// states for each log, and its terms.
    pub fn of_catalog(
        catalog: &[u8],
        view: impl FnOnce(Descriptions, exact::view::Writers, Terms) -> View,
    ) -> Result<Fold, NotACatalog> {
        let door = Door::new(loaded(catalog)?);
        let (descriptions, writers, terms) = loaded(catalog)?.into_view_parts();
        Ok(Fold::new(door, view(descriptions, writers, terms)))
    }

    /// The door the fold reads its tape through.
    pub fn door(&self) -> &Door {
        &self.door
    }

    /// The view after every record taken.
    pub fn view(&self) -> &View {
        self.view
            .as_ref()
            .expect("the fold holds its view between records")
    }

    /// The view, taken out of its place while a record steps it.
    fn taken(&mut self) -> View {
        self.view
            .take()
            .expect("the fold holds its view between records")
    }

    /// What a record comes to. Records are given in the tape's order, from its first. Once the
    /// fold has taken a record no further, it takes none after it.
    pub fn take(&mut self, delivered: &Delivered) -> Result<Took, NotTaken> {
        if self.stopped {
            return Err(NotTaken::Stopped);
        }
        let took = self.step(delivered);
        self.stopped = took.is_err();
        took
    }

    /// A record, judged by its place against the view's cut before the door sees it: the door
    /// and the view move only for the record at the cut.
    fn step(&mut self, delivered: &Delivered) -> Result<Took, NotTaken> {
        let position = delivered.record.seq.0;
        match Mag::from_u64(position).compare(self.view().next()) {
            Cmp::Less => return Ok(Took::NotAfter),
            Cmp::Greater => return Err(NotTaken::Ahead { position }),
            Cmp::Equal => {}
        }
        match self.door.take(delivered).map_err(NotTaken::Refused)? {
            Passed::Arrived {
                arrived,
                not_of_its_grammar,
            } => {
                let flow = arrived.flow().clone();
                match self.taken().apply(arrived) {
                    Applied::After { now, gave, expired } => {
                        self.view = Some(now);
                        Ok(Took::Gave {
                            flow,
                            gave,
                            expired,
                            not_of_its_grammar,
                        })
                    }
                    Applied::NotAfter { as_it_was } | Applied::Ahead { as_it_was } => {
                        self.view = Some(as_it_was);
                        Err(NotTaken::Unapplied { position })
                    }
                }
            }
            Passed::Carried { carried, unframed } => {
                let expired = self.advance(unframed, position)?;
                Ok(Took::Carried { carried, expired })
            }
            Passed::Custody { custody, unframed } => {
                let expired = self.advance(unframed, position)?;
                Ok(Took::Custody { custody, expired })
            }
        }
    }

    /// The view moved past a record at its cut that is no frame: each act its reading expired.
    fn advance(&mut self, unframed: Unframed, position: u64) -> Result<Vec<Digest>, NotTaken> {
        match self.taken().advance(unframed) {
            Advanced::After { now, expired } => {
                self.view = Some(now);
                Ok(expired)
            }
            Advanced::NotAfter { as_it_was } | Advanced::Ahead { as_it_was } => {
                self.view = Some(as_it_was);
                Err(NotTaken::Unapplied { position })
            }
        }
    }
}
