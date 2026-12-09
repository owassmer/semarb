//! The view at a cut: what the desk keeps of the world's logs and of its own acts, and what it
//! replies to a read.
//!
//! The desk does not hold the world. It holds a prefix of its tape, and the tape is the
//! history. The view is the desk's state at a cut: what the laws read of what that prefix
//! established, folded record by record. It is the one fold of the world in the desk: capture
//! carries bytes, the learned state and the proposer read what each record gave, and every law
//! reads the world through a reply given here.
//!
//! ## What a record gives
//!
//! `apply` folds one record and hands back what it gave (`Gave`):
//!
//! - **The assertions a frame of the world established, each with its force.** An assertion
//!   is what one record established (`evidence`). Its **force** is derived and never stated by
//!   a row: it is constitutive where the party who speaks on the record's channel is the writer
//!   of the log the assertion is about, and reportive otherwise. A venue's statement of its own
//!   book makes it so. A relay's statement of that book describes it. It is **usable** from the
//!   cut just after its record: every record on a tape was taken at receipt by its writer, so
//!   the desk had it from there.
//! - **A repair owed.** A record whose frame is not as described established nothing. That is a
//!   defect of the desk's description, held as what it is, with the reading and the place. It
//!   is no state of the world, and no reply reads it as one.
//! - **An instruction of the desk's, as the fold judged it at its record, or a statement of the
//!   custodian's, as the fold judged it at its place** (below).
//!
//! And with it, where the view is a desk's, **each act whose deadline the record's reading
//! proved over while the act awaited a tie**: expired, never to be sent.
//!
//! Whoever counts, learns or searches takes what each record gave from `apply`. The view does
//! not keep it all: a view that kept every assertion would be a second copy of the tape.
//!
//! ## What the view keeps
//!
//! The view keeps what the kernel's laws read. Of the world, that is **the record of
//! obligations**: for each log and key of the keeper of an account, of a venue's terms and the
//! desk's own interests, fills and refusals, of a rail, of the issuer of a source, of the holder
//! of a power and of the parties to an agreement, what the log's writer has stated there: one
//! entry, or two that disagree. It is filed by log and key in a balanced tree (`ordered`), so a
//! read is logarithmic in what is kept, and an entry stated again is the one entry.
//!
//! Market data passes through: a venue's books, its trades and its statements of what its own
//! logs determine, and a publisher's reports. The proposer and the learned state read them from
//! what `apply` gives. A law that reads a window of them brings the window the view keeps, and
//! until one does, a read of market data finds nothing kept under its key.
//!
//! The one window kept is **the book law's**. A venue's book is folded from its own snapshot of
//! the book and every change it states after it, on one run of a writer's sequence of deliveries:
//! a stream of the tape, and the subscription the writer numbers within on it, where its row says
//! where a frame states its number (`description::SequenceSlot`). The writer numbers each delivery
//! of a run one more than the last, so a number that is not the next is a delivery missed, and
//! every book the run folded is unknown from there until the venue's next snapshot of it on the run.
//! A change that would leave less than nothing resting at a level is no book the venue keeps, and
//! leaves that book unknown too. The run's stream ending, or the writer's run that held it
//! stopping, ends what it can say. Only the venue's own statements fold: a relay's statement of a
//! book describes it.
//!
//! **Who writes each log** (`Writers`) is given with the desk: a reader's statements, each with
//! its passage. The logs of a kind whose subject is named in a registry are written by one
//! party, whole. There is no rule by a prefix of a name. A publisher writes its own log. Where
//! no writer is stated, nothing about that log is constitutive.
//!
//! ## A read, and its reply
//!
//! A law is a program of reads (`Selection.lean`'s `Law`), and everything its answer depends
//! on is a reply given here: the view's fields are private to this module, so there is no
//! other way to it. A read is of the entry one mechanism wrote under one key, or of every
//! entry it wrote under the keys of a range. A reply is one of two things:
//!
//! - **fixed**: the entries. Every history compatible with what the desk holds gives the same;
//! - **not fixed**, with what would fix it: the writer's own read-back, where two constitutive
//!   statements disagree under one key; or the writer's whole log over the keys read, where
//!   nothing the desk holds licenses reading them whole.
//!
//! Not fixed is not a failure. It is what the evidence in hand does not settle.
//!
//! A read under a key is fixed by one constitutive entry under it. The same entry stated twice
//! is one entry. A keeper's attestation is an entry of the keeper's log like any other, so it
//! fixes the read of its own key, which is how a balance is read with no whole log. A
//! reportive statement fixes nothing by itself. No record yet gives coverage of a range, so no
//! read of a range is fixed. A read of a listing's book under a protocol is fixed by the book law
//! where a run covers it: the book as the run folded it, filed at the sequence number of the last
//! entry folded. Where two runs cover it and disagree, what would fix it is the venue's read-back
//! of it; where none does, the venue's log over it.
//!
//! ## The fold
//!
//! `View::under` is the view of the empty prefix under the descriptions and the writers given,
//! and `View::of_desk` a desk's. Every record of the tape steps it once, in the tape's order: a
//! frame of a flow by `apply`, which hands back what the record gave, and every other record (a
//! part of a unit not yet whole, the tape's own custody, a run's beginning or its stop) by
//! `advance`, which establishes nothing of the world and still moves the cut and time past it.
//! A record extends the view only where it is the next one, at the cut: one at or before a record
//! applied is that record again, and one past the cut leaves records unapplied before it, so the
//! view gives itself back as it was and claims no prefix it has not seen. So live and replay reach
//! the same cut with the same answer, whatever the record was.
//!
//! ## The desk's acts
//!
//! A desk states its instructions on a channel of its own, and its custodian states on another
//! what became of each act (`instruct`). Each is read by the kernel's own form and by no row.
//! The desk's log keeps each act by its identity, while a law reads it, and the fold judges
//! each record of the two channels where it stands on the tape. `Act.lean` is the specification
//! of what follows, and its theorems are what this fold is held to.
//!
//! - **Time is what the tape proves, on the clock it was read on.** Every record's monotonic
//!   reading is of its run's clock, one boot's clock of one host. For each clock the log keeps
//!   the greatest reading applied, since each was taken before now. A tape has one appender at a
//!   time and a host never returns to a boot, so the beginning of a run on a boot of a host
//!   proves every clock of every other boot of that host ended, whichever run read it last; a new
//!   run, or a new clock domain, within one boot ends nothing.
//! - **An instruction is judged once, at its record.** The same identity again is the act held.
//!   One whose deadline is of another clock than its record's, or is already proved over, is
//!   kept by no one. Otherwise it is admitted where its claim's law holds of what its act asks,
//!   which the row of what the desk sends on the act's flow reads of its frame (`evidence::asks`)
//!   under the terms in force, and refused where it does not.
//! - **A tie is judged at its place.** Where its act awaits a tie, the tie makes it eligible if
//!   its own reading is within the deadline, and spends it otherwise. A tie of an act that
//!   awaits none changes nothing.
//! - **An eligible act's right has two uses**, an attempt and a withhold, and the first use
//!   recorded is the one. The right is the run's that wrote the tie, and dies with it: a use
//!   stated by any other run holds no right and changes nothing, so the act's effect stays open
//!   until the venue settles it. The fold says of each use whether it was the one the right
//!   permits: read at or after the tie's own reading, since the tie was durable before the right
//!   existed, and within the deadline, under a scope the tying run has stated it carries. A use
//!   that was not is the custodian's defect, and the act stands as the use says all the same,
//!   since a write entered may have reached the venue whatever its statement says of time.
//! - **An admitted act expires** at the first record that proves its deadline over, and is
//!   given as expired there. A closed act (refused, spent, withheld, settled) goes once its
//!   deadline is over, since no law reads it after: until then the same bytes again are the act
//!   held. An act whose effect does not outlive its sending (what it asks only informs) is
//!   settled by its use; while it is eligible it is kept for the run that tied it, so that run's
//!   statement of its use finds it however late it is placed, and it goes once its deadline is
//!   over and a later run's beginning proves the tying run over. An eligible or attempted act
//!   whose effect outlives its sending is open, and the log keeps it: what it did at the venue is
//!   part of the word's cash outcome, which the venue's fix of its listing's payout makes final
//!   and does not end.

use alloc::vec::Vec;

use crate::description::{Citation, Code};
use crate::evidence::{
    asks, cursor_asked, establishes, Arrived, Assertion, BootClock, Carriage, Descriptions, Ends,
    Establishes, Flow, Page, PageSelection, Projected, Reading, Sequenced, Unframed, Writer,
};
use crate::funding::{funded, order_debit, Funded};
use crate::history::{
    BookExtent, BookLevel, DeskEntry, EntryKey, ExerciseEntry, KeeperEntry, Mechanism, NamedNumber,
    Occurrence, Side, VenueEntry, Written,
};
use crate::instant::{civil, Date, Offset, Precision, Time, TimeOfDay, UtcInstant};
use crate::instruct::{
    admits, custody_from, instruction_from, lasts, numeral, within, Answered, Attempt, Came, Claim,
    Custody, Deadline, Holding, Instructed, Instruction, Intent, Opening, Returned, Standing, Tie,
    TiedBy, Wait, Why, Withhold, Word, Wrote,
};
use crate::name::{Agreement, Asset, Clock, Interest, Party, Protocol, Quantity, Scoped, State};
use crate::num::{Cmp, Int, Mag, PosMag, Sign, Q};
use crate::opt::Opt;
use crate::ordered::{first, get, put, take, take_first, Map, Taken};
use crate::schema::{Digest, Param, ParamValue, PostingTarget, ProvisionId};
use crate::terms::{DrawnOn, FixedUnder, Ordered, Terms};
use crate::text::Text;
use crate::tree::{held_under, Held as Holds, Member, Node, Segment};
use crate::unit::{Denominator, Dimension, UnitSpec};

/// A kind of log that a counterparty writes for a subject it names.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum LogKind {
    /// The holder of a power, on an agreement.
    Power,
    /// A venue, for a listing.
    Venue,
    /// A rail, under its agreement.
    Rail,
    /// The keeper of an account.
    Keeper,
    /// The issuer of a source.
    Issuer,
    /// The parties to an agreement.
    Parties,
}

/// A reader's statement of who writes logs: those of this kind whose subject is named in this
/// registry are written by this party, by these passages of the sources, at least one.
pub struct Writes {
    pub kind: LogKind,
    pub registry: Text,
    pub party: Code,
    pub by: Vec<Citation>,
}

/// Who writes each log, as the desk's readers have stated it: one statement to a kind and a
/// registry.
pub struct Writers {
    stated: Vec<Writes>,
}

fn both(left: bool, right: bool) -> bool {
    if left {
        right
    } else {
        false
    }
}

fn either(left: bool, right: bool) -> bool {
    if left {
        true
    } else {
        right
    }
}

/// A statement is of this kind of log in this registry.
fn is_of(statement: &Writes, kind: LogKind, registry: &[u8]) -> bool {
    let of_kind = statement.kind == kind;
    let of_registry = statement.registry.is(registry);
    both(of_kind, of_registry)
}

fn stated_before(stated: &[Writes], before: usize, kind: LogKind, registry: &[u8]) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = is_of(&stated[j], kind, registry);
        found = either(found, same);
        j += 1;
    }
    found
}

/// No two statements are of one kind and registry.
fn each_is_stated_once(stated: &[Writes]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < stated.len() {
        let again = stated_before(stated, i, stated[i].kind, stated[i].registry.bytes());
        twice = either(twice, again);
        i += 1;
    }
    !twice
}

/// Every statement cites at least one passage that makes its party the writer.
fn each_cites(stated: &[Writes]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < stated.len() {
        all = both(all, !stated[i].by.is_empty());
        i += 1;
    }
    all
}

/// These statements as who writes each log, where a kind of log in a registry has one writer
/// and each statement cites the passages that make it so.
pub fn writers(stated: Vec<Writes>) -> Option<Writers> {
    if both(each_is_stated_once(&stated), each_cites(&stated)) {
        Some(Writers { stated })
    } else {
        None
    }
}

fn party_of(code: &Code) -> Party {
    Party::of(Scoped::of(code.registry.bytes(), code.code.bytes()))
}

/// The writer found so far, or this statement's party where it is of the kind and registry.
fn or_stated(
    so_far: Option<Party>,
    statement: &Writes,
    kind: LogKind,
    registry: &[u8],
) -> Option<Party> {
    match so_far {
        Some(party) => Some(party),
        None => {
            if is_of(statement, kind, registry) {
                Some(party_of(&statement.party))
            } else {
                None
            }
        }
    }
}

fn stated_writer(known: &Writers, kind: LogKind, registry: &[u8]) -> Option<Party> {
    let mut found: Option<Party> = None;
    let mut i: usize = 0;
    while i < known.stated.len() {
        found = or_stated(found, &known.stated[i], kind, registry);
        i += 1;
    }
    found
}

/// The party who writes a mechanism's log, where one is established. A publisher writes its
/// own. The desk's own logs are written by no counterparty, so nothing a counterparty says of
/// them is constitutive.
fn writer_of(known: &Writers, mechanism: &Mechanism) -> Option<Party> {
    match mechanism {
        Mechanism::Publisher { party, quantity: _ } => Some(party.clone()),
        Mechanism::Power {
            agreement,
            provision: _,
        } => stated_writer(known, LogKind::Power, agreement.id().registry()),
        Mechanism::Venue { listing } => {
            stated_writer(known, LogKind::Venue, listing.id().registry())
        }
        Mechanism::Rail { rail_agreement } => {
            stated_writer(known, LogKind::Rail, rail_agreement.id().registry())
        }
        Mechanism::Keeper { account } => {
            stated_writer(known, LogKind::Keeper, account.id().registry())
        }
        Mechanism::Issuer { source } => {
            stated_writer(known, LogKind::Issuer, source.id().registry())
        }
        Mechanism::Parties { agreement } => {
            stated_writer(known, LogKind::Parties, agreement.id().registry())
        }
        Mechanism::Desk | Mechanism::Arrival | Mechanism::Reader => None,
    }
}

/// What a statement is, as evidence of a log: it makes the entry so, or it describes one.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Force {
    /// The speaker writes the log the statement is about.
    Constitutive,
    /// Another party writes it.
    Reportive,
}

fn force_where(writer: Option<Party>, speaker: &Party) -> Force {
    match writer {
        Some(party) => {
            if party == *speaker {
                Force::Constitutive
            } else {
                Force::Reportive
            }
        }
        None => Force::Reportive,
    }
}

/// The force of an assertion: who speaks it, against who writes the log it is about.
fn force_of(known: &Writers, stated: &Assertion) -> Force {
    let mechanism = stated.occurrence().written.mechanism();
    force_where(writer_of(known, &mechanism), stated.party())
}

/// An assertion a record established, with its force.
pub struct Held {
    stated: Assertion,
    force: Force,
}

impl Held {
    pub fn stated(&self) -> &Assertion {
        &self.stated
    }

    pub fn force(&self) -> Force {
        self.force
    }

    /// The cut from which this is usable: the number of records the prefix must hold, which
    /// is the cut just after its record.
    pub fn usable_from(&self) -> Mag {
        self.stated.position().add(&Mag::one())
    }
}

/// A repair the desk owes its own description: a record whose frame was not as described,
/// with which description was read and where the two parted.
pub struct Owed {
    position: Mag,
    flow: Flow,
    reading: Reading,
    place: Vec<Segment>,
}

impl Owed {
    pub fn position(&self) -> &Mag {
        &self.position
    }

    pub fn flow(&self) -> &Flow {
        &self.flow
    }

    pub fn reading(&self) -> &Reading {
        &self.reading
    }

    pub fn place(&self) -> &Vec<Segment> {
        &self.place
    }
}

/// Keys the named list presents for a writer. A registry and an upper bound on entry times may
/// restrict them further. Without a list, completeness still needs a witness.
#[derive(Clone)]
pub struct Range {
    pub registry: Opt<Text>,
    pub through: Opt<UtcInstant>,
    pub list: Opt<PageSelection>,
}

/// A read of the world's logs. `Selection.lean`'s `Read`.
#[derive(Clone)]
pub enum Read {
    /// The entry a mechanism wrote under one key.
    Some { mechanism: Mechanism, key: EntryKey },
    /// The mechanism's entries at the view's cut for the keys of a covered publisher list.
    Whole { mechanism: Mechanism, range: Range },
    /// A listing's book under one protocol, as the streams still open carry it (the book law).
    Book {
        listing: Agreement,
        protocol: Protocol,
    },
}

/// One statement of a book that streams still open carry: the entry, under its own position, and
/// each path that carries it.
pub struct Carried {
    pub entry: Occurrence,
    pub delivered: Vec<Delivered>,
}

/// A path that carries a statement of a book: the tape's stream, the subscription on it where the
/// frames state one, the greatest reading of a delivery on it on the clock of the run that holds
/// it, and the step within which the venue combines the book's changes before sending them on it,
/// none where it sends each change.
pub struct Delivered {
    pub stream: Mag,
    pub subscription: Opt<Mag>,
    pub reading: Mag,
    pub conflated: Opt<Precision>,
}

/// What would fix a read that is not fixed.
pub enum Wanted {
    /// Two constitutive statements disagree under this key: the writer's own read-back of it.
    ReadBack { mechanism: Mechanism, key: EntryKey },
    /// Nothing held licenses reading these keys whole: the writer's log over them.
    Coverage { of: Read },
    /// The agreement's authority must state its terms.
    Terms { agreement: Agreement },
    /// The terms must resolve which statement of this quantity governs the listing.
    TermPrecedence {
        listing: Agreement,
        quantity: Quantity,
    },
}

/// A venue-declared listing and the terms available to it at the view's cut. The records are
/// the declaration and the statements of terms used by the precedence join.
pub struct Listing {
    pub agreement: Agreement,
    pub terms: Vec<Param>,
    pub records: Vec<Mag>,
    pub wants: Vec<Wanted>,
}

/// Effective cash times considered by a read, in UTC nanoseconds. The window begins after
/// `after` and includes `through`. An omitted end leaves that side unbounded.
pub struct CashWindow {
    pub after: Option<Int>,
    pub through: Option<Int>,
}

/// Cash postings the keeper has established in a window. A sum of observed postings is a
/// measurement at the view's cut. A complete history additionally requires a coverage witness.
pub struct CashMovement {
    pub total: Q,
    pub postings: usize,
    pub unplaced: Vec<EntryKey>,
    pub disputed: Vec<EntryKey>,
}

impl CashMovement {
    /// The observed balance difference after applying the postings in this read.
    pub fn residual(&self, opening: &Q, closing: &Q) -> Option<Q> {
        if self.unplaced.is_empty() && self.disputed.is_empty() {
            Some(closing.sub(&opening.add(&self.total)))
        } else {
            None
        }
    }
}

enum InCashWindow {
    In,
    Out,
    Unplaced,
}

impl CashWindow {
    fn place(&self, valid: &Opt<UtcInstant>) -> InCashWindow {
        if self.after.is_none() && self.through.is_none() {
            return InCashWindow::In;
        }
        let Opt::Some { value: at } = valid else {
            return InCashWindow::Unplaced;
        };
        let start = at.ticks_ns();
        let end = start.plus(at.precision().step_ns().as_mag());
        let mut wholly_inside = true;
        if let Some(after) = &self.after {
            if end.compare(&after.plus_one()) != Cmp::Greater {
                return InCashWindow::Out;
            }
            wholly_inside = start.compare(after) == Cmp::Greater;
        }
        if let Some(through) = &self.through {
            if start.compare(through) == Cmp::Greater {
                return InCashWindow::Out;
            }
            wholly_inside = both(
                wholly_inside,
                end.compare(&through.plus_one()) != Cmp::Greater,
            );
        }
        if wholly_inside {
            InCashWindow::In
        } else {
            InCashWindow::Unplaced
        }
    }
}

/// A keeper's balance and the tape record that supplies it at this cut.
pub struct CashAttestation {
    pub value: Q,
    pub record: Mag,
}

/// The view's reply to a read.
#[allow(
    clippy::large_enum_variant,
    reason = "a reply is made once for a read and handed to the law that asked"
)]
pub enum Reply {
    /// The entries, which every history compatible with the view gives.
    Fixed { entries: Vec<Occurrence> },
    /// A book, as the streams still open carry it: each kind's latest statement of it (a run's
    /// fold, and the venue's latest carried statement of the whole), each under its own position,
    /// latest first where their positions compare, with the paths that carry it; and the greatest
    /// reading of the clock of the run that holds them, which each path's latest delivery is read
    /// against. Every message the venue sent on a path before its latest delivery has arrived, so
    /// what the view may not hold is what was sent since: the gap between the two readings, with
    /// the step within which the venue combines changes where it does. The view judges nothing of
    /// the gap.
    Book { carried: Vec<Carried>, now: Mag },
    /// The evidence in hand does not settle it.
    NotFixed { wants: Wanted },
}

/// One read a law made, with the reply it was given.
pub struct Asked {
    pub read: Read,
    pub reply: Reply,
}

/// A law's answer: established, with everything it depended on, or open, with what would fix
/// each read that was not fixed.
pub enum Answer<A> {
    Established {
        answer: A,
        trace: Vec<Asked>,
    },
    Open {
        wants: Vec<Wanted>,
        trace: Vec<Asked>,
    },
}

// The record of obligations: what is stated under each log and key that the laws read, filed
// in a balanced tree. Where an entry is filed is written as bytes, so that one comparison of
// bytes is the whole order of the tree.

/// What a log's writer has stated under one key: one entry, with the record it stands as of, or
/// two that disagree. A keeper's statement of what an account holds now stands as of the latest
/// record that states it; any other entry as of the first, the record from which it was known.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is kept for each key, and boxing the entry would add an allocation \
              to every key kept"
)]
enum Entered {
    One {
        entry: Occurrence,
        record: Mag,
        valid: Opt<UtcInstant>,
    },
    Two {
        key: EntryKey,
        listing: Option<ListingMark>,
    },
}

#[derive(Clone)]
struct ListingMark {
    agreement: Agreement,
    record: Mag,
}

fn named_listing(entry: &Occurrence, record: &Mag) -> Option<ListingMark> {
    if let Written::Venue {
        listing,
        entry: VenueEntry::ListingTerms { .. },
    } = &entry.written
    {
        Some(ListingMark {
            agreement: listing.clone(),
            record: record.clone(),
        })
    } else {
        None
    }
}

/// Whether an entry is a keeper's attestation of what an account holds now: a statement of the
/// keeper's current state, which a later one of it supersedes.
fn is_current_state(written: &Written) -> bool {
    match written {
        Written::Keeper { account: _, entry } => match entry {
            KeeperEntry::Attestation { .. } => true,
            KeeperEntry::Posting { .. } | KeeperEntry::Entitlement { .. } => false,
        },
        Written::Publisher { .. }
        | Written::Power { .. }
        | Written::Venue { .. }
        | Written::Rail { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => false,
    }
}

fn superseded_or_two(
    entry: Occurrence,
    record: Mag,
    valid: Opt<UtcInstant>,
    current: bool,
    earlier_listing: Option<ListingMark>,
) -> Entered {
    if current {
        Entered::One {
            entry,
            record,
            valid,
        }
    } else {
        let listing = match earlier_listing {
            Some(held) => Some(held),
            None => named_listing(&entry, &record),
        };
        Entered::Two {
            key: entry.key,
            listing,
        }
    }
}

/// The record an entry stated again stands as of: the later one for a keeper's current state, the
/// first for any other entry.
fn record_kept(first: Mag, later: Mag, current: bool) -> Mag {
    if current {
        later
    } else {
        first
    }
}

fn agreed_valid(earlier: Opt<UtcInstant>, later: Opt<UtcInstant>) -> Option<Opt<UtcInstant>> {
    match earlier {
        Opt::None => Some(later),
        Opt::Some { value: first } => match later {
            Opt::None => Some(Opt::Some { value: first }),
            Opt::Some { value } => {
                if first == value {
                    Some(Opt::Some { value })
                } else {
                    None
                }
            }
        },
    }
}

/// What is stated under a key, with one more statement of an entry there: the same entry again is
/// the one entry; a keeper's attestation of what an account holds now supersedes the one before it
/// under its key, since the later record is the keeper's statement of its state as it served it (a
/// key's instant can hold two states where the keeper states it to the second); and any other entry
/// is two that disagree.
fn again(stated: Entered, entry: Occurrence, record: Mag, valid: Opt<UtcInstant>) -> Entered {
    let current = is_current_state(&entry.written);
    match stated {
        Entered::One {
            entry: held,
            record: first,
            valid: earlier_valid,
        } => {
            if held.written == entry.written {
                if let Some(agreed) = agreed_valid(earlier_valid, valid.clone()) {
                    return Entered::One {
                        entry: held,
                        record: record_kept(first, record, current),
                        valid: agreed,
                    };
                }
            }
            superseded_or_two(entry, record, valid, current, named_listing(&held, &first))
        }
        Entered::Two { key: _, listing } => {
            superseded_or_two(entry, record, valid, current, listing)
        }
    }
}

/// The record of obligations with one more statement of an entry under where it is filed, made
/// at this record.
fn kept_with(
    kept: Map<Entered>,
    place: Vec<u8>,
    entry: Occurrence,
    record: Mag,
    valid: Opt<UtcInstant>,
) -> Map<Entered> {
    let Taken { rest, value } = take(kept, &place);
    let stated = match value {
        Some(before) => again(before, entry, record, valid),
        None => Entered::One {
            entry,
            record,
            valid,
        },
    };
    put(rest, place, stated)
}

/// What is stated under a key: nothing, one entry, or two that disagree.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a read and taken apart at once"
)]
enum Under {
    Nothing,
    One { entry: Occurrence },
    Two,
}

fn under_entered(stated: &Entered) -> Under {
    match stated {
        Entered::One { entry, .. } => Under::One {
            entry: entry.clone(),
        },
        Entered::Two { .. } => Under::Two,
    }
}

/// What the record of obligations holds under where an entry is filed.
fn under_place(kept: &Map<Entered>, place: &[u8]) -> Under {
    match get(kept, place) {
        Some(stated) => under_entered(stated),
        None => Under::Nothing,
    }
}

// Where an entry is filed, as bytes: its writer's log and its key. Each part is written so that
// no two lists of parts are one list of bytes, so two entries are filed in one place exactly
// where their logs and keys are one.

fn pushed(so_far: Vec<u8>, byte: u8) -> Vec<u8> {
    let mut out = so_far;
    out.push(byte);
    out
}

/// A run of bytes: each byte as it is, but a 0 or a 1 after a 1, and the run's end as a 0.
fn with_run(so_far: Vec<u8>, run: &[u8]) -> Vec<u8> {
    let mut out = so_far;
    let mut i: usize = 0;
    while i < run.len() {
        if run[i] < 2 {
            out.push(1);
        }
        out.push(run[i]);
        i += 1;
    }
    out.push(0);
    out
}

fn with_scoped(so_far: Vec<u8>, id: &Scoped) -> Vec<u8> {
    let out = with_run(so_far, id.registry());
    with_run(out, id.code())
}

fn with_mag(so_far: Vec<u8>, n: &Mag) -> Vec<u8> {
    with_run(so_far, &numeral(n))
}

fn with_int(so_far: Vec<u8>, n: &Int) -> Vec<u8> {
    match n {
        Int::Zero => pushed(so_far, 0),
        Int::Of { sign, mag } => match sign {
            Sign::Pos => with_mag(pushed(so_far, 1), mag.as_mag()),
            Sign::Neg => with_mag(pushed(so_far, 2), mag.as_mag()),
        },
    }
}

fn with_instant(so_far: Vec<u8>, at: &UtcInstant) -> Vec<u8> {
    let out = with_scoped(so_far, at.clock().id());
    let out = with_int(out, at.ticks_ns());
    with_mag(out, at.precision().step_ns().as_mag())
}

fn with_opt_instant(so_far: Vec<u8>, at: &Opt<UtcInstant>) -> Vec<u8> {
    match at {
        Opt::None => pushed(so_far, 0),
        Opt::Some { value } => with_instant(pushed(so_far, 1), value),
    }
}

fn with_opt_mag(so_far: Vec<u8>, n: &Opt<Mag>) -> Vec<u8> {
    match n {
        Opt::None => pushed(so_far, 0),
        Opt::Some { value } => with_mag(pushed(so_far, 1), value),
    }
}

fn with_entry_key(so_far: Vec<u8>, key: &EntryKey) -> Vec<u8> {
    let out = with_scoped(so_far, &key.id);
    let out = with_opt_instant(out, &key.at_utc);
    with_opt_mag(out, &key.seq)
}

fn venue_prefix(so_far: Vec<u8>) -> Vec<u8> {
    pushed(so_far, 2)
}

fn with_mechanism(so_far: Vec<u8>, mechanism: &Mechanism) -> Vec<u8> {
    match mechanism {
        Mechanism::Publisher { party, quantity } => {
            with_scoped(with_scoped(pushed(so_far, 0), party.id()), quantity.id())
        }
        Mechanism::Power {
            agreement,
            provision,
        } => {
            let out = with_scoped(pushed(so_far, 1), agreement.id());
            let out = with_scoped(out, provision.source.id());
            with_run(out, provision.locator.bytes())
        }
        Mechanism::Venue { listing } => with_scoped(venue_prefix(so_far), listing.id()),
        Mechanism::Rail { rail_agreement } => with_scoped(pushed(so_far, 3), rail_agreement.id()),
        Mechanism::Keeper { account } => with_scoped(pushed(so_far, 4), account.id()),
        Mechanism::Issuer { source } => with_scoped(pushed(so_far, 5), source.id()),
        Mechanism::Parties { agreement } => with_scoped(pushed(so_far, 6), agreement.id()),
        Mechanism::Desk => pushed(so_far, 7),
        Mechanism::Arrival => pushed(so_far, 8),
        Mechanism::Reader => pushed(so_far, 9),
    }
}

/// Where an entry under a key of a mechanism's log is filed.
fn place_of(mechanism: &Mechanism, key: &EntryKey) -> Vec<u8> {
    with_entry_key(with_mechanism(Vec::new(), mechanism), key)
}

/// Whether a venue's entry is of the record of obligations: the listing's terms, and the
/// interests, their states, fills and refusals of the desk's own acts. A book, a trade and the venue's
/// statement of what its own logs determine are market data.
fn venue_obligation(entry: &VenueEntry) -> bool {
    match entry {
        VenueEntry::Fill {
            interest: _,
            account: _,
            liquidity_role: _,
            trade_id: _,
            price: _,
            qty: _,
            delivered_legs: _,
            spawned_interest: _,
        }
        | VenueEntry::InterestStep {
            interest: _,
            protocol: _,
            step: _,
            account: _,
            fields: _,
            deadline: _,
            causing_act: _,
            spawned_interest: _,
        }
        | VenueEntry::InterestState {
            interest: _,
            protocol: _,
            state: _,
            account: _,
            fields: _,
        }
        | VenueEntry::Alias {
            interest: _,
            alias: _,
        }
        | VenueEntry::Refusal {
            causing_act: _,
            code: _,
            reason: _,
        }
        | VenueEntry::ListingTerms {
            params: _,
            legs: _,
            trading_state: _,
        }
        | VenueEntry::AgreementTerms { params: _ } => true,
        VenueEntry::BookSnapshot {
            protocol: _,
            bids: _,
            asks: _,
            extent: _,
        }
        | VenueEntry::BookHidden { protocol: _ }
        | VenueEntry::LevelNow {
            protocol: _,
            side: _,
            price: _,
            qty: _,
        }
        | VenueEntry::LevelChange {
            protocol: _,
            side: _,
            price: _,
            by: _,
        }
        | VenueEntry::RowInserted {
            protocol: _,
            side: _,
            position: _,
            price: _,
            qty: _,
        }
        | VenueEntry::RowUpdated {
            protocol: _,
            side: _,
            position: _,
            price: _,
            qty: _,
        }
        | VenueEntry::RowDeleted {
            protocol: _,
            side: _,
            position: _,
        }
        | VenueEntry::RowsReset { protocol: _ }
        | VenueEntry::Trade {
            protocol: _,
            trade_id: _,
            aggressor_side: _,
            price: _,
            qty: _,
            legs: _,
        }
        | VenueEntry::Attestation {
            projection: _,
            value: _,
        } => false,
    }
}

/// Whether an entry is of the record of obligations, which the view keeps. Every log of an
/// account, a rail, a source, a power and an agreement is; a venue's is in part; a publisher's
/// reports are market data.
fn is_obligation(written: &Written) -> bool {
    match written {
        Written::Venue { listing: _, entry } => venue_obligation(entry),
        Written::Publisher {
            party: _,
            quantity: _,
            entry: _,
        } => false,
        Written::Power {
            agreement: _,
            provision: _,
            entry: _,
        }
        | Written::Rail {
            rail_agreement: _,
            entry: _,
        }
        | Written::Keeper {
            account: _,
            entry: _,
        }
        | Written::Issuer {
            source: _,
            entry: _,
        }
        | Written::Parties {
            agreement: _,
            entry: _,
        } => true,
    }
}

/// The record of obligations with one more assertion, where it is a constitutive statement of
/// an obligation.
fn kept_one(kept: Map<Entered>, one: &Held) -> Map<Entered> {
    match obligation_place(one) {
        Some(place) => kept_with(
            kept,
            place,
            one.stated.occurrence().clone(),
            one.stated.position().clone(),
            one.stated.valid().clone(),
        ),
        None => kept,
    }
}

fn obligation_place(one: &Held) -> Option<Vec<u8>> {
    let occurrence = one.stated.occurrence();
    if both(
        is_obligation(&occurrence.written),
        one.force == Force::Constitutive,
    ) {
        Some(place_of(&occurrence.written.mechanism(), &occurrence.key))
    } else {
        None
    }
}

/// The record of obligations with what a record established of it.
fn with_obligations(kept: Map<Entered>, held: &[Held]) -> Map<Entered> {
    let mut out = kept;
    let mut i: usize = 0;
    while i < held.len() {
        out = kept_one(out, &held[i]);
        i += 1;
    }
    out
}

// The book law. A venue's book is folded from its own snapshot of the book and every change it
// states after it, on one run of a writer's numbered deliveries: a stream of the tape, and the
// subscription the writer numbers within on it. The writer numbers each delivery of the run one
// more than the last, so a number that is not the next is a delivery missed, and every book the
// run folded is unknown from there until the venue's next snapshot of it on the run. The run's
// stream ending, its writer's run stopping, or a later run of the tape's appender beginning (one
// appender writes a tape at a time, so a later run's first record proves every earlier run over,
// stopped or not) ends what it can say. Where several runs fold one book (the desk's connections
// to one venue), the fold through the latest position its keys state is the runs' statement of it
// (for Kalshi, the exchange's clock of the last change folded, the same on every connection): a
// run folded through an earlier one is behind, not in disagreement, and only two folds at one
// position that show the book differently want the venue's read-back. A change stated at a
// position before its book's on a live run is a clock that fell, which Kalshi allows only across
// an exchange maintenance period ("don't compare clocks from before a maintenance period with
// clocks after it"), so every book the run folded is of the period before and unknown until its
// next snapshot. A run that crossed a maintenance period and states no change of a book after it
// still holds that book at the old period's clock: the operator's own statement of its
// maintenance periods is what places it.
//
// A venue may also state a book whole within its extent in every message, numbering none of its
// deliveries: Kalshi's ticker states each market's best level on each side, PMUS's markets socket
// its top levels. Each such statement is the book as of the instant its key states, the venue's
// own time of it, so the latest is the book, and two statements at one instant that show it
// differently leave it not known until a later one. Whether a stream carries such a statement past
// its instant is the venue's to say, and the output says it (`description::Changes`): the stream
// sends each later change of the book, or the changes within each step of the venue's schedule
// combined at the step's end. A statement whose output says neither is the book at its instant and
// no later, and no stream carries it: a read of the book now does not read it. A carried statement
// stands while a path that carried it is open (its stream, and the subscription on it where the
// frames state one) and goes when the last of them ends.
//
// A read of a book gives each kind's latest statement of it, a run's fold and the latest carried
// statement of the whole, each under its own position and latest first where their positions
// compare: a fold's last change stands at the instant its frame states, where it states one, and
// a statement of the whole at its key's. Two at one instant that show the top differently want the
// venue's read-back. With each statement go the paths that carry it, each with the greatest
// reading of a frame delivered on it, and with them the greatest reading of the clock of the run
// that holds them: every message the venue sent on a path before its latest delivery has arrived,
// so what the view may not hold of the book is what was sent since. The view states those readings
// and judges nothing of the gap between them.

/// One listing's book under one protocol, as one run folds it: what the venue shows of it; the
/// sequence number of the last entry folded, as its key states it (for Kalshi, the exchange's own
/// clock for the book), where the key states one; and the instant that entry is valid at, where
/// its frame states one.
struct Folded {
    listing: Agreement,
    protocol: Protocol,
    shown: Shown,
    through: Opt<Mag>,
    at: Opt<UtcInstant>,
}

/// A book's two sides, each by price.
struct BookSides {
    bids: Map<BookLevel>,
    asks: Map<BookLevel>,
}

/// What the venue shows of a book: its sides as far as the extent it states, or that it hides it.
/// A hidden book is the venue's statement, a fact of the world, and not a book of no levels.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is kept for each book a run folds, and boxing the sides would add an \
              allocation to every one"
)]
enum Shown {
    Levels {
        sides: BookSides,
        extent: BookExtent,
    },
    Hidden,
}

/// One run of a writer's numbered deliveries: the tape's stream it comes on, the subscription on it
/// where the writer numbers each apart, the writer's run that holds the stream, the number of the
/// last delivery, and each book the run folds, by its listing and its protocol.
struct Sequence {
    stream: Mag,
    subscription: Opt<Mag>,
    writer: Mag,
    last: Mag,
    books: Map<Folded>,
}

/// Where a frame stands in a run of its writer's numbered deliveries: its stream, the subscription
/// numbered within on it where the writer numbers each apart, and its number.
struct RunAt {
    stream: Mag,
    subscription: Opt<Mag>,
    number: Mag,
}

/// A path the desk receives the world on: a stream of the tape, and the subscription on it where
/// the frames state one.
struct Path {
    stream: Mag,
    subscription: Opt<Mag>,
}

/// A path that has carried a book's whole statement: the tape's stream, the subscription on it
/// where the frames state one, the writer's run that holds the stream, and the step within which
/// the venue combines the book's changes before sending them on it, where it does.
struct Carrier {
    stream: Mag,
    subscription: Opt<Mag>,
    writer: Mag,
    conflated: Opt<Precision>,
}

/// The latest delivery on a path, kept under the path's place (its stream, and the subscription on
/// it where the frame states one): the stream, the writer's run that holds it, and the greatest
/// reading of that run's clock a frame on the path bears.
struct Delivery {
    stream: Mag,
    writer: Mag,
    reading: Mag,
}

/// The run of the tape's appender that wrote the latest record, and the greatest reading of its
/// clock that any of its records bears.
struct Now {
    run: Mag,
    reading: Mag,
}

/// What the book law holds at a cut: each run of a writer's numbered deliveries with the books it
/// folds; each book a venue states whole with the paths that carry it; the latest delivery on every
/// open path; and the run that wrote the latest record, with its clock's greatest reading.
struct Books {
    sequences: Map<Sequence>,
    stated: Map<Stated>,
    delivered: Map<Delivery>,
    now: Opt<Now>,
}

/// What has ended at a record: nothing; a stream, and every path on it; a writer's run, and every
/// path it holds; or, at the first record of a later run of the tape's appender, every path of
/// every other run.
enum PathsEnded {
    Nothing,
    Stream { stream: Mag },
    Run { run: Mag },
    AllBut { run: Mag },
}

/// A book as the latest of the venue's whole statements of it shows it: the instant of the
/// latest, what it shows, whether every statement at that instant shows the same, and the open
/// streams that have stated the book.
struct Stated {
    listing: Agreement,
    protocol: Protocol,
    at: UtcInstant,
    shown: Shown,
    agreed: bool,
    carriers: Vec<Carrier>,
}

/// Where a statement of a book falls against the latest one held: after it, before it, or at its
/// instant, showing the same or not.
enum Falls {
    Later,
    Earlier,
    AtSame,
    AtOther,
}

/// The place a level is kept under within a side: its price, exactly.
fn price_place(price: &Q) -> Vec<u8> {
    match price {
        Q::Zero => pushed(Vec::new(), 0),
        Q::Of { sign, size } => {
            let tag = match sign {
                Sign::Pos => 1,
                Sign::Neg => 2,
            };
            let out = with_mag(pushed(Vec::new(), tag), size.numer().as_mag());
            with_mag(out, size.denom().as_mag())
        }
    }
}

/// The place a book is kept under within a run: its listing and its protocol.
fn book_place(listing: &Agreement, protocol: &Protocol) -> Vec<u8> {
    with_scoped(with_scoped(Vec::new(), listing.id()), protocol.id())
}

fn name_book(reads: Map<Read>, listing: &Agreement, protocol: &Protocol) -> Map<Read> {
    put(
        reads,
        book_place(listing, protocol),
        Read::Book {
            listing: listing.clone(),
            protocol: protocol.clone(),
        },
    )
}

fn name_folded(books: &Map<Folded>, reads: Map<Read>) -> Map<Read> {
    match books {
        Map::Empty => reads,
        Map::Node { value, lower, higher, .. } => {
            let before = name_folded(lower, reads);
            name_folded(higher, name_book(before, &value.listing, &value.protocol))
        }
    }
}

fn name_sequences(sequences: &Map<Sequence>, reads: Map<Read>) -> Map<Read> {
    match sequences {
        Map::Empty => reads,
        Map::Node { value, lower, higher, .. } => {
            let before = name_sequences(lower, reads);
            name_sequences(higher, name_folded(&value.books, before))
        }
    }
}

fn name_stated(books: &Map<Stated>, reads: Map<Read>) -> Map<Read> {
    match books {
        Map::Empty => reads,
        Map::Node { value, lower, higher, .. } => {
            let before = name_stated(lower, reads);
            name_stated(higher, name_book(before, &value.listing, &value.protocol))
        }
    }
}

fn list_book_reads(reads: Map<Read>, mut out: Vec<Read>) -> Vec<Read> {
    match reads {
        Map::Empty => out,
        Map::Node { value, lower, higher, .. } => {
            out = list_book_reads(*lower, out);
            out.push(value);
            list_book_reads(*higher, out)
        }
    }
}

/// The place a path is kept under, and a run on it: its stream, and the subscription on it where
/// the frames state one.
fn path_place(stream: &Mag, subscription: &Opt<Mag>) -> Vec<u8> {
    with_opt_mag(with_mag(Vec::new(), stream), subscription)
}

/// A side of a snapshot, by price. A level the snapshot states twice is kept as stated last, and
/// one of no quantity rests nothing.
fn side_of(levels: &[BookLevel]) -> Map<BookLevel> {
    let mut out: Map<BookLevel> = Map::Empty;
    let mut i: usize = 0;
    while i < levels.len() {
        out = side_with(out, &levels[i]);
        i += 1;
    }
    out
}

/// A side with one level of a snapshot: kept as stated where it rests something, and nothing
/// resting at its price where it does not.
fn side_with(side: Map<BookLevel>, level: &BookLevel) -> Map<BookLevel> {
    let rests = level.qty.is_positive();
    let place = price_place(&level.price);
    let Taken { rest, value: _ } = take(side, &place);
    kept_if(rest, place, level.clone(), rests)
}

/// A side with a level at its place where the level rests something, and without one where it
/// does not.
fn kept_if(side: Map<BookLevel>, place: Vec<u8>, level: BookLevel, rests: bool) -> Map<BookLevel> {
    if rests {
        put(side, place, level)
    } else {
        side
    }
}

/// A side with the level at a price resting this many: none rests where it is zero, and a
/// quantity below zero is no book, so the side is not known.
fn with_level(side: Map<BookLevel>, price: &Q, qty: Q) -> Option<Map<BookLevel>> {
    let place = price_place(price);
    let negative = qty.is_negative();
    let zero = qty.is_zero();
    let Taken { rest, value: _ } = take(side, &place);
    let level = BookLevel {
        price: price.clone(),
        qty,
    };
    side_after(rest, place, level, negative, zero)
}

/// A side after a level is stated: not known where the level would rest less than nothing,
/// without it where it rests nothing, and with it otherwise.
fn side_after(
    side: Map<BookLevel>,
    place: Vec<u8>,
    level: BookLevel,
    negative: bool,
    zero: bool,
) -> Option<Map<BookLevel>> {
    if negative {
        None
    } else if zero {
        Some(side)
    } else {
        Some(put(side, place, level))
    }
}

/// What rests at a price on a side: its quantity, or nothing.
fn resting(side: &Map<BookLevel>, price: &Q) -> Q {
    match get(side, &price_place(price)) {
        Some(level) => level.qty.clone(),
        None => Q::zero(),
    }
}

/// Where a statement of a book or of one of its levels stands in its venue's log: the sequence
/// number its key states (for Kalshi, the exchange's clock), and the instant its frame says it is
/// valid at.
struct Position {
    through: Opt<Mag>,
    at: Opt<UtcInstant>,
}

/// A folded book after a change of the level at a price on a side, by this many, or after the
/// level is stated to rest this many: none where what would rest is below zero, which no book
/// holds, so the book is not known.
fn changed_book(
    book: Folded,
    side: Side,
    price: &Q,
    qty: LevelIs,
    position: &Position,
) -> Option<Folded> {
    let Folded {
        listing,
        protocol,
        shown,
        through: _,
        at: _,
    } = book;
    match shown {
        Shown::Levels { sides, extent } => {
            let whole = extent == BookExtent::Whole;
            let changed = sides_if_whole(sides, side, price, qty, whole);
            folded_with(listing, protocol, changed, position)
        }
        Shown::Hidden => None,
    }
}

/// A book's sides after a statement of a level, where the venue's statement of them is whole. On
/// a book the venue gives only the top of, a level may lie beyond the last one stated, so what it
/// changes is not known.
fn sides_if_whole(
    sides: BookSides,
    side: Side,
    price: &Q,
    qty: LevelIs,
    whole: bool,
) -> Option<BookSides> {
    if whole {
        sides_after(sides, side, price, qty)
    } else {
        None
    }
}

/// A book's sides after a statement of a level on one of them: none where what would rest is below
/// zero.
fn sides_after(sides: BookSides, side: Side, price: &Q, qty: LevelIs) -> Option<BookSides> {
    let BookSides { bids, asks } = sides;
    match side {
        Side::Buy => {
            let now = level_after(resting(&bids, price), qty);
            with_bids(with_level(bids, price, now), asks)
        }
        Side::Sell => {
            let now = level_after(resting(&asks, price), qty);
            with_asks(bids, with_level(asks, price, now))
        }
    }
}

/// A run's fold of a book, whole, where its sides are known, at the position of the entry that
/// left it so.
fn folded_with(
    listing: Agreement,
    protocol: Protocol,
    sides: Option<BookSides>,
    position: &Position,
) -> Option<Folded> {
    match sides {
        Some(sides) => Some(Folded {
            listing,
            protocol,
            shown: Shown::Levels {
                sides,
                extent: BookExtent::Whole,
            },
            through: position.through.clone(),
            at: position.at.clone(),
        }),
        None => None,
    }
}

/// What rests at a level after a statement of it: what rested there changed by a quantity, or
/// what it now rests.
fn level_after(rested: Q, qty: LevelIs) -> Q {
    match qty {
        LevelIs::By { by } => rested.add(&by),
        LevelIs::Now { now } => now,
    }
}

/// A book's sides with its bids as a statement left them, where they are known.
fn with_bids(bids: Option<Map<BookLevel>>, asks: Map<BookLevel>) -> Option<BookSides> {
    match bids {
        Some(bids) => Some(BookSides { bids, asks }),
        None => None,
    }
}

/// A book's sides with its asks as a statement left them, where they are known.
fn with_asks(bids: Map<BookLevel>, asks: Option<Map<BookLevel>>) -> Option<BookSides> {
    match asks {
        Some(asks) => Some(BookSides { bids, asks }),
        None => None,
    }
}

/// How a statement of one level says what rests there: changed by a quantity, or as it now is.
enum LevelIs {
    By { by: Q },
    Now { now: Q },
}

/// A run's books after one level is stated: changed where the book is folded on the run, and
/// dropped where what would rest is below zero. A level of a book the run has not folded since
/// a snapshot says nothing of it.
fn with_level_stated(
    books: Map<Folded>,
    listing: &Agreement,
    protocol: &Protocol,
    side: Side,
    price: &Q,
    qty: LevelIs,
    position: &Position,
) -> Map<Folded> {
    let place = book_place(listing, protocol);
    let fell = falls_on(&books, &place, position);
    level_stated_unless_fell(books, place, side, price, qty, position, fell)
}

/// Whether a statement of a level is placed before the last entry its book folded on the run: a
/// clock that fell on a live run.
fn falls_on(books: &Map<Folded>, place: &[u8], position: &Position) -> bool {
    match get(books, place) {
        Some(book) => fell_below(&book.through, &position.through),
        None => false,
    }
}

fn fell_below(through: &Opt<Mag>, at: &Opt<Mag>) -> bool {
    match through {
        Opt::Some { value: through } => match at {
            Opt::Some { value: at } => is_less(at.compare(through)),
            Opt::None => false,
        },
        Opt::None => false,
    }
}

fn is_less(order: Cmp) -> bool {
    match order {
        Cmp::Less => true,
        Cmp::Equal | Cmp::Greater => false,
    }
}

/// A run's books after one level is stated: none of them where its clock fell below its book's,
/// since an exchange maintenance period lies between and every book the run folded is of the
/// period before it; otherwise each as `book_changed` takes it.
fn level_stated_unless_fell(
    books: Map<Folded>,
    place: Vec<u8>,
    side: Side,
    price: &Q,
    qty: LevelIs,
    position: &Position,
    fell: bool,
) -> Map<Folded> {
    if fell {
        Map::Empty
    } else {
        let Taken { rest, value } = take(books, &place);
        let changed = book_changed(value, side, price, qty, position);
        put_or_leave(rest, place, changed)
    }
}

/// A book a run has folded, after a level of it is stated; none where the run has folded none,
/// or where what would rest is below zero.
fn book_changed(
    book: Option<Folded>,
    side: Side,
    price: &Q,
    qty: LevelIs,
    position: &Position,
) -> Option<Folded> {
    match book {
        Some(book) => changed_book(book, side, price, qty, position),
        None => None,
    }
}

/// A run's books with a book at its place, where there is one, and without one where there is
/// not.
fn put_or_leave(books: Map<Folded>, place: Vec<u8>, book: Option<Folded>) -> Map<Folded> {
    match book {
        Some(book) => put(books, place, book),
        None => books,
    }
}

/// A run's books after one entry of a venue's log: a snapshot folds its book anew, a change or
/// a statement of a level folds into a book the run has folded, and anything else leaves them.
fn with_venue_entry(
    books: Map<Folded>,
    listing: &Agreement,
    entry: &VenueEntry,
    position: &Position,
) -> Map<Folded> {
    match entry {
        VenueEntry::BookSnapshot {
            protocol,
            bids,
            asks,
            extent,
        } => put(
            books,
            book_place(listing, protocol),
            Folded {
                listing: listing.clone(),
                protocol: protocol.clone(),
                shown: shown_of_snapshot(bids, asks, *extent),
                through: position.through.clone(),
                at: position.at.clone(),
            },
        ),
        VenueEntry::BookHidden { protocol } => put(
            books,
            book_place(listing, protocol),
            Folded {
                listing: listing.clone(),
                protocol: protocol.clone(),
                shown: Shown::Hidden,
                through: position.through.clone(),
                at: position.at.clone(),
            },
        ),
        VenueEntry::LevelChange {
            protocol,
            side,
            price,
            by,
        } => with_level_stated(
            books,
            listing,
            protocol,
            *side,
            price,
            LevelIs::By { by: by.clone() },
            position,
        ),
        VenueEntry::LevelNow {
            protocol,
            side,
            price,
            qty,
        } => with_level_stated(
            books,
            listing,
            protocol,
            *side,
            price,
            LevelIs::Now { now: qty.clone() },
            position,
        ),
        VenueEntry::RowInserted { .. }
        | VenueEntry::RowUpdated { .. }
        | VenueEntry::RowDeleted { .. }
        | VenueEntry::RowsReset { .. }
        | VenueEntry::Trade { .. }
        | VenueEntry::Fill { .. }
        | VenueEntry::InterestStep { .. }
        | VenueEntry::InterestState { .. }
        | VenueEntry::Alias { .. }
        | VenueEntry::Refusal { .. }
        | VenueEntry::ListingTerms { .. }
        | VenueEntry::AgreementTerms { .. }
        | VenueEntry::Attestation { .. } => books,
    }
}

/// A run's books after what one frame established: each constitutive statement of a venue's own
/// book, in the frame's order. A relay's statement of a book describes it and folds nothing.
fn books_after(books: Map<Folded>, held: &[Held]) -> Map<Folded> {
    let mut out = books;
    let mut i: usize = 0;
    while i < held.len() {
        out = books_with(out, &held[i]);
        i += 1;
    }
    out
}

/// A run's books after one assertion of a frame, where it is a constitutive statement.
fn books_with(books: Map<Folded>, one: &Held) -> Map<Folded> {
    let constitutive = one.force == Force::Constitutive;
    books_with_occurrence(
        books,
        one.stated.occurrence(),
        one.stated.valid(),
        constitutive,
    )
}

/// A run's books after one entry: a venue's own statement of its book folds, at the position its
/// key and its frame state, and anything else leaves them.
fn books_with_occurrence(
    books: Map<Folded>,
    occurrence: &Occurrence,
    valid: &Opt<UtcInstant>,
    constitutive: bool,
) -> Map<Folded> {
    match &occurrence.written {
        Written::Venue { listing, entry } => {
            let position = Position {
                through: occurrence.key.seq.clone(),
                at: valid.clone(),
            };
            folded_if(books, listing, entry, &position, constitutive)
        }
        Written::Publisher { .. }
        | Written::Power { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => books,
    }
}

/// A run's books after a venue's entry, where the statement of it is the venue's own.
fn folded_if(
    books: Map<Folded>,
    listing: &Agreement,
    entry: &VenueEntry,
    position: &Position,
    constitutive: bool,
) -> Map<Folded> {
    if constitutive {
        with_venue_entry(books, listing, entry, position)
    } else {
        books
    }
}

/// Where a frame stands in a run of its writer's numbered deliveries: every assertion of one frame
/// stands where the frame does, so the first that says; none where the frame is numbered in none.
fn frame_sequence(held: &[Held]) -> Option<RunAt> {
    let mut found: Option<RunAt> = None;
    let mut i: usize = 0;
    while i < held.len() {
        found = sequence_or(found, &held[i]);
        i += 1;
    }
    found
}

/// Where a frame stands, as found so far, or as this assertion says where nothing is found yet.
fn sequence_or(so_far: Option<RunAt>, one: &Held) -> Option<RunAt> {
    match so_far {
        Some(found) => Some(found),
        None => sequence_stated(one.stated.sequence()),
    }
}

/// Where an assertion says its frame stands in a run, where it says the frame is numbered.
fn sequence_stated(stated: &Opt<Sequenced>) -> Option<RunAt> {
    match stated {
        Opt::Some { value } => numbered_at(value),
        Opt::None => None,
    }
}

fn numbered_at(sequenced: &Sequenced) -> Option<RunAt> {
    match &sequenced.number {
        Opt::Some { value } => Some(RunAt {
            stream: sequenced.stream.clone(),
            subscription: sequenced.subscription.clone(),
            number: value.clone(),
        }),
        Opt::None => None,
    }
}

/// The runs after a frame of the world, written by this run of the tape's appender: where the
/// frame stands in its writer's sequence, the run it is on takes it. Its number is the next of
/// the run's, or the run's books are not known from here; and then its book entries fold.
fn with_frame(sequences: Map<Sequence>, held: &[Held], writer: &Mag) -> Map<Sequence> {
    let stands = frame_sequence(held);
    match stands {
        None => sequences,
        Some(at) => stepped_run(sequences, at, held, writer),
    }
}

/// The runs after a frame that stands at this place in a run of its writer's numbered deliveries.
fn stepped_run(sequences: Map<Sequence>, at: RunAt, held: &[Held], writer: &Mag) -> Map<Sequence> {
    let place = path_place(&at.stream, &at.subscription);
    let Taken { rest, value } = take(sequences, &place);
    let books = books_carried(value, &at.number);
    let RunAt {
        stream,
        subscription,
        number,
    } = at;
    put(
        rest,
        place,
        Sequence {
            stream,
            subscription,
            writer: writer.clone(),
            last: number,
            books: books_after(books, held),
        },
    )
}

/// The books a run carries into a delivery of this number: every book it folded, where the
/// number is the next of the run's, and none where a delivery was missed or the run is new.
fn books_carried(run: Option<Sequence>, number: &Mag) -> Map<Folded> {
    match run {
        Some(run) => {
            let Sequence {
                stream: _,
                subscription: _,
                writer: _,
                last,
                books,
            } = run;
            let next = *number == last.add(&Mag::one());
            books_if(books, next)
        }
        None => Map::Empty,
    }
}

/// Books, where they are kept, and none where they are not.
fn books_if(books: Map<Folded>, kept: bool) -> Map<Folded> {
    if kept {
        books
    } else {
        Map::Empty
    }
}

/// The runs after what one record gave: a frame of the world steps the run it is on.
fn with_gave(sequences: Map<Sequence>, gave: &Gave, writer: &Mag) -> Map<Sequence> {
    match gave {
        Gave::World { held } => with_frame(sequences, held, writer),
        Gave::Instructed { .. }
        | Gave::Tied { .. }
        | Gave::Attempted { .. }
        | Gave::Withheld { .. }
        | Gave::Holding { .. }
        | Gave::Opening { .. }
        | Gave::Word { .. }
        | Gave::Owed { .. } => sequences,
    }
}

/// Whether a path is one that has ended: on the stream that ended, held by the writer's run that
/// stopped, or held by a run before the one that has begun.
fn path_ended(stream: &Mag, writer: &Mag, ended: &PathsEnded) -> bool {
    match ended {
        PathsEnded::Nothing => false,
        PathsEnded::Stream { stream: gone } => *stream == *gone,
        PathsEnded::Run { run } => *writer == *run,
        PathsEnded::AllBut { run } => *writer != *run,
    }
}

fn ends_run(run: &Sequence, ended: &PathsEnded) -> bool {
    path_ended(&run.stream, &run.writer, ended)
}

/// What a record says has ended, as the book law reads it.
fn ended_as_said(ends: &Ends) -> PathsEnded {
    match ends {
        Ends::Nothing => PathsEnded::Nothing,
        Ends::Stream { stream } => PathsEnded::Stream {
            stream: stream.clone(),
        },
        Ends::Run { run } => PathsEnded::Run { run: run.clone() },
    }
}

/// What a record of this run ends of the paths held: every path of every other run, where the
/// latest record before it was of another run, since one appender writes a tape at a time and a
/// later run's first record proves the run before it over, stopped or not; nothing otherwise.
fn began_after(now: &Opt<Now>, run: &Mag) -> PathsEnded {
    match now {
        Opt::Some { value } => began_unless_same(&value.run, run),
        Opt::None => PathsEnded::Nothing,
    }
}

fn began_unless_same(held: &Mag, run: &Mag) -> PathsEnded {
    if *held == *run {
        PathsEnded::Nothing
    } else {
        PathsEnded::AllBut { run: run.clone() }
    }
}

/// Whether anything has ended.
fn ends_nothing(ended: &PathsEnded) -> bool {
    match ended {
        PathsEnded::Nothing => true,
        PathsEnded::Stream { .. } | PathsEnded::Run { .. } | PathsEnded::AllBut { .. } => false,
    }
}

fn with_ended(so_far: Vec<Vec<u8>>, key: &[u8], ended: bool) -> Vec<Vec<u8>> {
    if ended {
        let mut place: Vec<u8> = Vec::new();
        let mut i: usize = 0;
        while i < key.len() {
            place.push(key[i]);
            i += 1;
        }
        let mut out = so_far;
        out.push(place);
        out
    } else {
        so_far
    }
}

fn ended_places(map: &Map<Sequence>, ended: &PathsEnded, so_far: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    match map {
        Map::Empty => so_far,
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => {
            let below = ended_places(lower, ended, so_far);
            let with_this = with_ended(below, key, ends_run(value, ended));
            ended_places(higher, ended, with_this)
        }
    }
}

/// The runs after a record at which a stream, a writer's run, or every run before a later one has
/// ended: each run on it goes, with every book it folded.
fn ended(sequences: Map<Sequence>, ended: &PathsEnded) -> Map<Sequence> {
    if ends_nothing(ended) {
        sequences
    } else {
        let gone = ended_places(&sequences, ended, Vec::new());
        let mut out = sequences;
        for place in gone {
            let Taken { rest, value: _ } = take(out, &place);
            out = rest;
        }
        out
    }
}

/// The path that carries an assertion's statement of a book whole: the stream it came on, with the
/// subscription its frame states it was delivered on, where its output says how that stream states
/// the book's later changes; none where it says nothing of it, since then the statement is the
/// book at its instant and no later.
fn carrier_of(
    changes: &Opt<Carriage>,
    sequence: &Opt<Sequenced>,
    stream: &Mag,
    writer: &Mag,
) -> Option<Carrier> {
    match changes {
        Opt::Some { value } => Some(Carrier {
            stream: stream.clone(),
            subscription: subscription_of(sequence),
            writer: writer.clone(),
            conflated: conflation_of(value),
        }),
        Opt::None => None,
    }
}

/// The subscription a frame says it was delivered on, where it says one.
fn subscription_of(sequence: &Opt<Sequenced>) -> Opt<Mag> {
    match sequence {
        Opt::Some { value } => value.subscription.clone(),
        Opt::None => Opt::None,
    }
}

/// The step within which a venue combines a book's changes before sending them, where it does.
fn conflation_of(carriage: &Carriage) -> Opt<Precision> {
    match carriage {
        Carriage::Every => Opt::None,
        Carriage::Conflated { step } => Opt::Some {
            value: step.clone(),
        },
    }
}

/// The whole statements after what one record gave: a frame of the world that came on a stream
/// states its books, each carried by its path where its output says how the stream states the
/// book's later changes.
fn with_gave_whole(
    stated: Map<Stated>,
    gave: &Gave,
    stream: &Opt<Mag>,
    writer: &Mag,
) -> Map<Stated> {
    match gave {
        Gave::World { held } => with_whole(stated, held, stream, writer),
        Gave::Instructed { .. }
        | Gave::Tied { .. }
        | Gave::Attempted { .. }
        | Gave::Withheld { .. }
        | Gave::Holding { .. }
        | Gave::Opening { .. }
        | Gave::Word { .. }
        | Gave::Owed { .. } => stated,
    }
}

/// The whole statements after a frame of the world: where it came on a stream and stands in no
/// writer's sequence, each constitutive statement it makes of a book whole.
fn with_whole(stated: Map<Stated>, held: &[Held], stream: &Opt<Mag>, writer: &Mag) -> Map<Stated> {
    let numbered = frame_sequence(held).is_some();
    match stream {
        Opt::Some { value } => whole_if_unnumbered(stated, held, value, writer, numbered),
        Opt::None => stated,
    }
}

fn whole_if_unnumbered(
    stated: Map<Stated>,
    held: &[Held],
    stream: &Mag,
    writer: &Mag,
    numbered: bool,
) -> Map<Stated> {
    if numbered {
        stated
    } else {
        wholes_after(stated, held, stream, writer)
    }
}

fn wholes_after(stated: Map<Stated>, held: &[Held], stream: &Mag, writer: &Mag) -> Map<Stated> {
    let mut out = stated;
    let mut i: usize = 0;
    while i < held.len() {
        out = whole_with(out, &held[i], stream, writer);
        i += 1;
    }
    out
}

/// The whole statements after one assertion of a frame, where it is constitutive and carried.
fn whole_with(stated: Map<Stated>, one: &Held, stream: &Mag, writer: &Mag) -> Map<Stated> {
    let constitutive = one.force == Force::Constitutive;
    let carrier = carrier_of(one.stated.changes(), one.stated.sequence(), stream, writer);
    whole_with_occurrence(stated, one.stated.occurrence(), constitutive, carrier)
}

fn whole_with_occurrence(
    stated: Map<Stated>,
    occurrence: &Occurrence,
    constitutive: bool,
    carrier: Option<Carrier>,
) -> Map<Stated> {
    match &occurrence.written {
        Written::Venue { listing, entry } => whole_if_constitutive(
            stated,
            listing,
            entry,
            &occurrence.key,
            constitutive,
            carrier,
        ),
        Written::Publisher { .. }
        | Written::Power { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => stated,
    }
}

/// The whole statements after a venue's entry, where the statement of it is the venue's own and a
/// path carries it; a statement no path carries is the book at its instant, which no read of the
/// book now reads.
fn whole_if_constitutive(
    stated: Map<Stated>,
    listing: &Agreement,
    entry: &VenueEntry,
    key: &EntryKey,
    constitutive: bool,
    carrier: Option<Carrier>,
) -> Map<Stated> {
    match carrier {
        Some(carrier) => whole_if_own(stated, listing, entry, key, constitutive, carrier),
        None => stated,
    }
}

fn whole_if_own(
    stated: Map<Stated>,
    listing: &Agreement,
    entry: &VenueEntry,
    key: &EntryKey,
    constitutive: bool,
    carrier: Carrier,
) -> Map<Stated> {
    if constitutive {
        with_whole_entry(stated, listing, entry, key, carrier)
    } else {
        stated
    }
}

/// The whole statements after a venue's entry: a snapshot of a book, or its statement that it
/// hides it, states the book at the instant its key states; anything else leaves them.
fn with_whole_entry(
    stated: Map<Stated>,
    listing: &Agreement,
    entry: &VenueEntry,
    key: &EntryKey,
    carrier: Carrier,
) -> Map<Stated> {
    match entry {
        VenueEntry::BookSnapshot {
            protocol,
            bids,
            asks,
            extent,
        } => stated_at(
            stated,
            listing,
            protocol,
            shown_of_snapshot(bids, asks, *extent),
            &key.at_utc,
            carrier,
        ),
        VenueEntry::BookHidden { protocol } => stated_at(
            stated,
            listing,
            protocol,
            Shown::Hidden,
            &key.at_utc,
            carrier,
        ),
        VenueEntry::LevelChange { .. }
        | VenueEntry::LevelNow { .. }
        | VenueEntry::RowInserted { .. }
        | VenueEntry::RowUpdated { .. }
        | VenueEntry::RowDeleted { .. }
        | VenueEntry::RowsReset { .. }
        | VenueEntry::Trade { .. }
        | VenueEntry::Fill { .. }
        | VenueEntry::InterestStep { .. }
        | VenueEntry::InterestState { .. }
        | VenueEntry::Alias { .. }
        | VenueEntry::Refusal { .. }
        | VenueEntry::ListingTerms { .. }
        | VenueEntry::AgreementTerms { .. }
        | VenueEntry::Attestation { .. } => stated,
    }
}

/// The whole statements after one of a book, where its key places it at an instant. One placed at
/// none is not ordered against the others.
fn stated_at(
    stated: Map<Stated>,
    listing: &Agreement,
    protocol: &Protocol,
    shown: Shown,
    at: &Opt<UtcInstant>,
    carrier: Carrier,
) -> Map<Stated> {
    match at {
        Opt::Some { value } => statement_placed(stated, listing, protocol, shown, value, carrier),
        Opt::None => stated,
    }
}

fn statement_placed(
    stated: Map<Stated>,
    listing: &Agreement,
    protocol: &Protocol,
    shown: Shown,
    at: &UtcInstant,
    carrier: Carrier,
) -> Map<Stated> {
    let place = book_place(listing, protocol);
    let Taken { rest, value } = take(stated, &place);
    let book = book_stated(value, listing, protocol, shown, at, carrier);
    put(rest, place, book)
}

/// A book after a statement of it whole: the statement, where no other is held; otherwise as
/// `restated` takes it.
fn book_stated(
    held: Option<Stated>,
    listing: &Agreement,
    protocol: &Protocol,
    shown: Shown,
    at: &UtcInstant,
    carrier: Carrier,
) -> Stated {
    match held {
        Some(book) => restated(book, shown, at, carrier),
        None => Stated {
            listing: listing.clone(),
            protocol: protocol.clone(),
            at: at.clone(),
            shown,
            agreed: true,
            carriers: with_carrier(Vec::new(), carrier),
        },
    }
}

/// A book stated again: by the new statement where it is later than the one held, as held where
/// it is earlier, and at one instant agreed only where both show the same. The path that carried
/// it is among its carriers either way.
fn restated(book: Stated, shown: Shown, at: &UtcInstant, carrier: Carrier) -> Stated {
    let later = book.at.strictly_before(at);
    let earlier = at.strictly_before(&book.at);
    let same = same_showing(&showing_of_shown(&book.shown), &showing_of_shown(&shown));
    let order = falls(later, earlier, same);
    let carried = with_carrier_on(book, carrier);
    stated_by(carried, at.clone(), shown, order)
}

fn falls(later: bool, earlier: bool, same: bool) -> Falls {
    if later {
        Falls::Later
    } else if earlier {
        Falls::Earlier
    } else if same {
        Falls::AtSame
    } else {
        Falls::AtOther
    }
}

fn stated_by(held: Stated, at: UtcInstant, shown: Shown, order: Falls) -> Stated {
    let Stated {
        listing,
        protocol,
        at: held_at,
        shown: held_shown,
        agreed,
        carriers,
    } = held;
    match order {
        Falls::Later => Stated {
            listing,
            protocol,
            at,
            shown,
            agreed: true,
            carriers,
        },
        Falls::Earlier | Falls::AtSame => Stated {
            listing,
            protocol,
            at: held_at,
            shown: held_shown,
            agreed,
            carriers,
        },
        Falls::AtOther => Stated {
            listing,
            protocol,
            at: held_at,
            shown: held_shown,
            agreed: false,
            carriers,
        },
    }
}

fn with_carrier_on(book: Stated, carrier: Carrier) -> Stated {
    let Stated {
        listing,
        protocol,
        at,
        shown,
        agreed,
        carriers,
    } = book;
    Stated {
        listing,
        protocol,
        at,
        shown,
        agreed,
        carriers: with_carrier(carriers, carrier),
    }
}

/// The paths that have carried a book, with this one, once.
fn with_carrier(carriers: Vec<Carrier>, carrier: Carrier) -> Vec<Carrier> {
    let held = path_has_stated(&carriers, &carrier.stream, &carrier.subscription);
    carrier_if(carriers, carrier, held)
}

/// Whether a path is among a book's carriers.
fn path_has_stated(carriers: &[Carrier], stream: &Mag, subscription: &Opt<Mag>) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < carriers.len() {
        found = carried_by(found, &carriers[i], stream, subscription);
        i += 1;
    }
    found
}

fn carried_by(found: bool, carrier: &Carrier, stream: &Mag, subscription: &Opt<Mag>) -> bool {
    let on_stream = carrier.stream == *stream;
    let on_subscription = carrier.subscription == *subscription;
    either(found, both(on_stream, on_subscription))
}

fn carrier_if(carriers: Vec<Carrier>, carrier: Carrier, held: bool) -> Vec<Carrier> {
    if held {
        carriers
    } else {
        with_carrier_pushed(carriers, carrier)
    }
}

fn with_carrier_pushed(carriers: Vec<Carrier>, carrier: Carrier) -> Vec<Carrier> {
    let mut out = carriers;
    out.push(carrier);
    out
}

/// The whole statements after a record at which a stream, a writer's run, or every run before a
/// later one has ended: each book loses the paths among its carriers that ended, and a book none of
/// whose carriers is open goes, since nothing open would state its next change.
fn unstated(stated: Map<Stated>, ended: &PathsEnded) -> Map<Stated> {
    if ends_nothing(ended) {
        stated
    } else {
        carried_after(stated, ended)
    }
}

fn carried_after(stated: Map<Stated>, ended: &PathsEnded) -> Map<Stated> {
    let places = stated_places(&stated, Vec::new());
    let mut out = stated;
    for place in places {
        out = carried_at(out, place, ended);
    }
    out
}

/// The place of every book stated whole.
fn stated_places(map: &Map<Stated>, so_far: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    match map {
        Map::Empty => so_far,
        Map::Node {
            key,
            value: _,
            height: _,
            lower,
            higher,
        } => {
            let below = stated_places(lower, so_far);
            let with_this = with_ended(below, key, true);
            stated_places(higher, with_this)
        }
    }
}

fn carried_at(stated: Map<Stated>, place: Vec<u8>, ended: &PathsEnded) -> Map<Stated> {
    let Taken { rest, value } = take(stated, &place);
    match value {
        Some(book) => kept_if_carried(rest, place, book, ended),
        None => rest,
    }
}

fn kept_if_carried(
    stated: Map<Stated>,
    place: Vec<u8>,
    book: Stated,
    ended: &PathsEnded,
) -> Map<Stated> {
    let Stated {
        listing,
        protocol,
        at,
        shown,
        agreed,
        carriers,
    } = book;
    let open = open_carriers(carriers, ended);
    let carried = !open.is_empty();
    let book = Stated {
        listing,
        protocol,
        at,
        shown,
        agreed,
        carriers: open,
    };
    put_if_carried(stated, place, book, carried)
}

fn put_if_carried(stated: Map<Stated>, place: Vec<u8>, book: Stated, carried: bool) -> Map<Stated> {
    if carried {
        put(stated, place, book)
    } else {
        stated
    }
}

/// The carriers that are still open after a record at which something has ended.
fn open_carriers(carriers: Vec<Carrier>, ended: &PathsEnded) -> Vec<Carrier> {
    let mut out: Vec<Carrier> = Vec::new();
    for carrier in carriers {
        out = open_with(out, carrier, ended);
    }
    out
}

fn open_with(open: Vec<Carrier>, carrier: Carrier, ended: &PathsEnded) -> Vec<Carrier> {
    let gone = path_ended(&carrier.stream, &carrier.writer, ended);
    carrier_kept(open, carrier, gone)
}

fn carrier_kept(open: Vec<Carrier>, carrier: Carrier, gone: bool) -> Vec<Carrier> {
    if gone {
        open
    } else {
        with_carrier_pushed(open, carrier)
    }
}

// The latest delivery on each path, and the clock of the run that holds them.

/// Whether a flow is one the world sends the desk.
fn is_received(flow: &Flow) -> bool {
    match flow {
        Flow::Received { .. } => true,
        Flow::Sent { .. } | Flow::Stated { .. } => false,
    }
}

/// The latest deliveries after a record: where it is a frame received on a stream, it is the
/// latest delivery on the stream, and on each subscription one of its assertions says it was
/// delivered on.
fn delivered_after(delivered: Map<Delivery>, gave: &Gave, arrived: &Arrived) -> Map<Delivery> {
    match arrived.stream() {
        Opt::Some { value } => delivered_if_received(
            delivered,
            gave,
            value,
            &arrived.writer().run,
            &arrived.stamp().monotonic_ns,
            is_received(arrived.flow()),
        ),
        Opt::None => delivered,
    }
}

fn delivered_if_received(
    delivered: Map<Delivery>,
    gave: &Gave,
    stream: &Mag,
    writer: &Mag,
    reading: &Mag,
    received: bool,
) -> Map<Delivery> {
    if received {
        let on_stream = delivered_on(delivered, stream, &Opt::None, writer, reading);
        delivered_by_subscription(on_stream, gave, stream, writer, reading)
    } else {
        delivered
    }
}

fn delivered_by_subscription(
    delivered: Map<Delivery>,
    gave: &Gave,
    stream: &Mag,
    writer: &Mag,
    reading: &Mag,
) -> Map<Delivery> {
    match gave {
        Gave::World { held } => subscriptions_delivered(delivered, held, stream, writer, reading),
        Gave::Instructed { .. }
        | Gave::Tied { .. }
        | Gave::Attempted { .. }
        | Gave::Withheld { .. }
        | Gave::Holding { .. }
        | Gave::Opening { .. }
        | Gave::Word { .. }
        | Gave::Owed { .. } => delivered,
    }
}

fn subscriptions_delivered(
    delivered: Map<Delivery>,
    held: &[Held],
    stream: &Mag,
    writer: &Mag,
    reading: &Mag,
) -> Map<Delivery> {
    let mut out = delivered;
    let mut i: usize = 0;
    while i < held.len() {
        out = subscription_delivered(out, &held[i], stream, writer, reading);
        i += 1;
    }
    out
}

fn subscription_delivered(
    delivered: Map<Delivery>,
    one: &Held,
    stream: &Mag,
    writer: &Mag,
    reading: &Mag,
) -> Map<Delivery> {
    match subscription_of(one.stated.sequence()) {
        Opt::Some { value } => {
            delivered_on(delivered, stream, &Opt::Some { value }, writer, reading)
        }
        Opt::None => delivered,
    }
}

/// The latest deliveries with one more on a path: its reading, or the greater one held where the
/// path is held for the same run.
fn delivered_on(
    delivered: Map<Delivery>,
    stream: &Mag,
    subscription: &Opt<Mag>,
    writer: &Mag,
    reading: &Mag,
) -> Map<Delivery> {
    let place = path_place(stream, subscription);
    let Taken { rest, value } = take(delivered, &place);
    let latest = latest_reading(value, writer, reading);
    put(
        rest,
        place,
        Delivery {
            stream: stream.clone(),
            writer: writer.clone(),
            reading: latest,
        },
    )
}

fn latest_reading(held: Option<Delivery>, writer: &Mag, reading: &Mag) -> Mag {
    match held {
        Some(delivery) => greater_if_same(delivery, writer, reading),
        None => reading.clone(),
    }
}

fn greater_if_same(delivery: Delivery, writer: &Mag, reading: &Mag) -> Mag {
    if delivery.writer == *writer {
        greater(&delivery.reading, reading)
    } else {
        reading.clone()
    }
}

/// The latest deliveries after a record at which something has ended: every path that ended goes.
fn undelivered(delivered: Map<Delivery>, ended: &PathsEnded) -> Map<Delivery> {
    if ends_nothing(ended) {
        delivered
    } else {
        let gone = delivered_ended(&delivered, ended, Vec::new());
        let mut out = delivered;
        for place in gone {
            let Taken { rest, value: _ } = take(out, &place);
            out = rest;
        }
        out
    }
}

fn delivered_ended(map: &Map<Delivery>, ended: &PathsEnded, so_far: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    match map {
        Map::Empty => so_far,
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => {
            let below = delivered_ended(lower, ended, so_far);
            let gone = path_ended(&value.stream, &value.writer, ended);
            let with_this = with_ended(below, key, gone);
            delivered_ended(higher, ended, with_this)
        }
    }
}

/// The run that wrote the latest record, and its clock's greatest reading, after one more record.
fn now_after(now: Opt<Now>, run: &Mag, reading: &Mag) -> Opt<Now> {
    match now {
        Opt::Some { value } => Opt::Some {
            value: now_of_run(value, run, reading),
        },
        Opt::None => Opt::Some {
            value: Now {
                run: run.clone(),
                reading: reading.clone(),
            },
        },
    }
}

fn now_of_run(held: Now, run: &Mag, reading: &Mag) -> Now {
    if held.run == *run {
        Now {
            reading: greater(&held.reading, reading),
            run: held.run,
        }
    } else {
        Now {
            run: run.clone(),
            reading: reading.clone(),
        }
    }
}

/// The book law's holdings at the empty prefix.
fn no_books() -> Books {
    Books {
        sequences: Map::Empty,
        stated: Map::Empty,
        delivered: Map::Empty,
        now: Opt::None,
    }
}

/// The book law's holdings after a record that arrived: a later run's first record ends every path
/// of the runs before it; the run the frame stands in steps; its carried whole statements enter;
/// and it is the latest delivery on its paths.
fn books_after_frame(books: Books, gave: &Gave, arrived: &Arrived) -> Books {
    let Books {
        sequences,
        stated,
        delivered,
        now,
    } = books;
    let run = &arrived.writer().run;
    let began = began_after(&now, run);
    let sequences = with_gave(ended(sequences, &began), gave, run);
    let stated = with_gave_whole(unstated(stated, &began), gave, arrived.stream(), run);
    let delivered = delivered_after(undelivered(delivered, &began), gave, arrived);
    let now = now_after(now, run, &arrived.stamp().monotonic_ns);
    Books {
        sequences,
        stated,
        delivered,
        now,
    }
}

/// The book law's holdings after a record that is no frame: a later run's first record ends every
/// path of the runs before it, and what the record says has ended goes.
fn books_after_unframed(books: Books, unframed: &Unframed) -> Books {
    let Books {
        sequences,
        stated,
        delivered,
        now,
    } = books;
    let run = &unframed.writer().run;
    let began = began_after(&now, run);
    let said = ended_as_said(unframed.ends());
    let sequences = ended(ended(sequences, &began), &said);
    let stated = unstated(unstated(stated, &began), &said);
    let delivered = undelivered(undelivered(delivered, &began), &said);
    let now = now_after(now, run, &unframed.stamp().monotonic_ns);
    Books {
        sequences,
        stated,
        delivered,
        now,
    }
}

/// What a run's fold shows of a book, in the form two folds are compared in: each side's levels in
/// the order of their places, with the extent they reach, or that the venue hides it.
enum Showing {
    Levels {
        bids: Vec<BookLevel>,
        asks: Vec<BookLevel>,
        extent: BookExtent,
    },
    Hidden,
}

fn showing_of(book: &Folded) -> Showing {
    showing_of_shown(&book.shown)
}

/// What a snapshot of a book shows: each side by price, to the extent the venue states.
fn shown_of_snapshot(bids: &[BookLevel], asks: &[BookLevel], extent: BookExtent) -> Shown {
    Shown::Levels {
        sides: BookSides {
            bids: side_of(bids),
            asks: side_of(asks),
        },
        extent,
    }
}

fn showing_of_shown(shown: &Shown) -> Showing {
    match shown {
        Shown::Levels { sides, extent } => Showing::Levels {
            bids: levels_in(&sides.bids, Vec::new()),
            asks: levels_in(&sides.asks, Vec::new()),
            extent: *extent,
        },
        Shown::Hidden => Showing::Hidden,
    }
}

/// What the runs say of one book so far: no run folds it; or the fold through the latest position
/// any run has folded it through, which is the runs' statement of the book, with whether every fold
/// at that position shows the same, and the paths of the runs at it. A run folded through an
/// earlier position is behind, not in disagreement, and carries nothing of the latest.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is carried through one walk of the runs and taken apart at once"
)]
enum Covered {
    NoRun,
    At {
        book: Occurrence,
        showing: Showing,
        through: Opt<Mag>,
        agreed: bool,
        paths: Vec<Path>,
    },
}

/// The path a run comes on.
fn path_of_run(run: &Sequence) -> Path {
    Path {
        stream: run.stream.clone(),
        subscription: run.subscription.clone(),
    }
}

fn with_path(paths: Vec<Path>, path: Path) -> Vec<Path> {
    let mut out = paths;
    out.push(path);
    out
}

/// Where one run's fold of a book stands against the latest held: past it, behind it, or at its
/// position. Folds whose keys state no position are at one: only their agreement fixes the book.
enum Ahead {
    Past,
    Behind,
    Level,
}

fn ahead_of(held: &Opt<Mag>, fold: &Opt<Mag>) -> Ahead {
    match held {
        Opt::Some { value: held } => match fold {
            Opt::Some { value: fold } => ahead_by(held.compare(fold)),
            Opt::None => Ahead::Level,
        },
        Opt::None => Ahead::Level,
    }
}

/// How a fold stands, from how the held position compares with it.
fn ahead_by(held: Cmp) -> Ahead {
    match held {
        Cmp::Less => Ahead::Past,
        Cmp::Greater => Ahead::Behind,
        Cmp::Equal => Ahead::Level,
    }
}

/// What the runs say of a book, with one more run's fold of it.
fn covered_fold(so_far: Covered, fold: &Folded, run: &Sequence) -> Covered {
    let showing = showing_of(fold);
    match so_far {
        Covered::NoRun => Covered::At {
            book: book_occurrence(fold),
            showing,
            through: fold.through.clone(),
            agreed: true,
            paths: with_path(Vec::new(), path_of_run(run)),
        },
        Covered::At {
            book,
            showing: held,
            through,
            agreed,
            paths,
        } => {
            let ahead = ahead_of(&through, &fold.through);
            let same = same_showing(&held, &showing);
            let fresh = Covered::At {
                book: book_occurrence(fold),
                showing,
                through: fold.through.clone(),
                agreed: true,
                paths: with_path(Vec::new(), path_of_run(run)),
            };
            let kept = Covered::At {
                book,
                showing: held,
                through,
                agreed,
                paths,
            };
            covered_after(kept, fresh, ahead, same, path_of_run(run))
        }
    }
}

/// The book after one more fold of it: the fold where it is past the one held, the one held where
/// the fold is behind it, and at one position the one held, agreed only where both show the same,
/// with the fold's path among the paths at it.
fn covered_after(held: Covered, fresh: Covered, ahead: Ahead, same: bool, path: Path) -> Covered {
    match ahead {
        Ahead::Past => fresh,
        Ahead::Behind => held,
        Ahead::Level => agreed_with(held, same, path),
    }
}

fn agreed_with(held: Covered, same: bool, path: Path) -> Covered {
    match held {
        Covered::NoRun => Covered::NoRun,
        Covered::At {
            book,
            showing,
            through,
            agreed,
            paths,
        } => Covered::At {
            book,
            showing,
            through,
            agreed: both(agreed, same),
            paths: with_path(paths, path),
        },
    }
}

/// What the runs say of a book, with one more run's books: its fold of the book, where it folds
/// it.
fn covered_by(so_far: Covered, run: &Sequence, place: &[u8]) -> Covered {
    match get(&run.books, place) {
        Some(fold) => covered_fold(so_far, fold, run),
        None => so_far,
    }
}

/// What every run says of one book, in the order of the runs' places.
fn covered_in(map: &Map<Sequence>, place: &[u8], so_far: Covered) -> Covered {
    match map {
        Map::Empty => so_far,
        Map::Node {
            key: _,
            value,
            height: _,
            lower,
            higher,
        } => {
            let below = covered_in(lower, place, so_far);
            let with_this = covered_by(below, value, place);
            covered_in(higher, place, with_this)
        }
    }
}

/// A side's levels, in the order of their places.
fn levels_in(map: &Map<BookLevel>, so_far: Vec<BookLevel>) -> Vec<BookLevel> {
    match map {
        Map::Empty => so_far,
        Map::Node {
            key: _,
            value,
            height: _,
            lower,
            higher,
        } => {
            let mut below = levels_in(lower, so_far);
            below.push(value.clone());
            levels_in(higher, below)
        }
    }
}

/// Two lists of levels rest the same at every price.
fn same_levels(ours: &[BookLevel], theirs: &[BookLevel]) -> bool {
    let mut same = ours.len() == theirs.len();
    let mut i: usize = 0;
    while both(same, i < ours.len()) {
        same = same_level(&ours[i], &theirs[i]);
        i += 1;
    }
    same
}

fn same_level(one: &BookLevel, other: &BookLevel) -> bool {
    let price = one.price == other.price;
    let qty = one.qty == other.qty;
    both(price, qty)
}

/// Two folds show the same: both that the venue hides the book, or the same levels on both sides
/// to the same extent.
fn same_showing(one: &Showing, other: &Showing) -> bool {
    match one {
        Showing::Levels { bids, asks, extent } => same_levels_as(bids, asks, *extent, other),
        Showing::Hidden => is_hidden(other),
    }
}

fn same_levels_as(
    bids: &[BookLevel],
    asks: &[BookLevel],
    extent: BookExtent,
    other: &Showing,
) -> bool {
    match other {
        Showing::Levels {
            bids: their_bids,
            asks: their_asks,
            extent: theirs,
        } => {
            let same_bids = same_levels(bids, their_bids);
            let same_asks = same_levels(asks, their_asks);
            let same_extent = extent == *theirs;
            both(both(same_bids, same_asks), same_extent)
        }
        Showing::Hidden => false,
    }
}

fn is_hidden(showing: &Showing) -> bool {
    match showing {
        Showing::Levels { .. } => false,
        Showing::Hidden => true,
    }
}

/// The place among levels of the least price not yet taken; the first place, where every level
/// is taken.
fn least_left(levels: &[BookLevel], taken: &[bool]) -> usize {
    let mut least: usize = 0;
    let mut found = false;
    let mut i: usize = 0;
    while i < levels.len() {
        let here = least_here(levels, taken, least, found, i);
        least = place_if(least, i, here);
        found = either(found, here);
        i += 1;
    }
    least
}

/// Whether the level at a place is the least not yet taken of those up to it: it is not taken,
/// and its price is below the least found so far, where one is found.
fn least_here(levels: &[BookLevel], taken: &[bool], least: usize, found: bool, at: usize) -> bool {
    let free = !taken[at];
    let lower = lower_than(levels, at, least, found);
    both(free, lower)
}

fn lower_than(levels: &[BookLevel], at: usize, least: usize, found: bool) -> bool {
    if found {
        below(&levels[at].price, &levels[least].price)
    } else {
        true
    }
}

fn place_if(least: usize, at: usize, here: bool) -> usize {
    if here {
        at
    } else {
        least
    }
}

/// Levels by price, the least first.
fn by_price(levels: Vec<BookLevel>) -> Vec<BookLevel> {
    let mut taken: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < levels.len() {
        taken.push(false);
        i += 1;
    }
    let mut out: Vec<BookLevel> = Vec::new();
    let mut n: usize = 0;
    while n < levels.len() {
        let at = least_left(&levels, &taken);
        out.push(levels[at].clone());
        taken[at] = true;
        n += 1;
    }
    out
}

/// Whether one price is less than another.
fn below(left: &Q, right: &Q) -> bool {
    match left.compare(right) {
        Cmp::Less => true,
        Cmp::Equal | Cmp::Greater => false,
    }
}

/// The key a book is read under in its venue's log: its protocol, in the registry of books, with
/// the instant of the statement it is read from (a statement of the whole, or the last entry a run
/// folded) where it states one, and the sequence number of the last entry folded into it where a
/// run folds it.
fn book_key(protocol: &Protocol, at: &Opt<UtcInstant>, through: &Opt<Mag>) -> EntryKey {
    EntryKey {
        id: Scoped::of(b"book", &with_scoped(Vec::new(), protocol.id())),
        at_utc: at.clone(),
        seq: through.clone(),
    }
}

/// A book a run folded, as the entry it is: a snapshot of it, each side by price to the extent the
/// venue states, or the venue's statement that it hides the book.
fn book_occurrence(book: &Folded) -> Occurrence {
    Occurrence {
        key: book_key(&book.protocol, &book.at, &book.through),
        written: Written::Venue {
            listing: book.listing.clone(),
            entry: shown_entry(&book.protocol, &book.shown),
        },
    }
}

/// What a fold shows, as the venue's own entry of it.
fn shown_entry(protocol: &Protocol, shown: &Shown) -> VenueEntry {
    match shown {
        Shown::Levels { sides, extent } => VenueEntry::BookSnapshot {
            protocol: protocol.clone(),
            bids: by_price(levels_in(&sides.bids, Vec::new())),
            asks: by_price(levels_in(&sides.asks, Vec::new())),
            extent: *extent,
        },
        Shown::Hidden => VenueEntry::BookHidden {
            protocol: protocol.clone(),
        },
    }
}

/// The reply to a read of a book: what the runs say of it and the latest carried statement of its
/// whole, each with the paths that carry it, against the run's clock; the venue's read-back where
/// two statements at one position show it differently; and the venue's log where nothing carries
/// it.
fn book_reply(
    covered: Covered,
    whole: Option<&Stated>,
    read: &Read,
    listing: &Agreement,
    protocol: &Protocol,
    books: &Books,
) -> Reply {
    match &books.now {
        Opt::Some { value } => book_reply_now(
            covered,
            whole,
            read,
            listing,
            protocol,
            &books.delivered,
            &value.reading,
        ),
        Opt::None => wants_coverage(read),
    }
}

fn book_reply_now(
    covered: Covered,
    whole: Option<&Stated>,
    read: &Read,
    listing: &Agreement,
    protocol: &Protocol,
    delivered: &Map<Delivery>,
    now: &Mag,
) -> Reply {
    match covered {
        Covered::NoRun => whole_reply(whole, read, listing, protocol, delivered, now),
        Covered::At {
            book,
            showing,
            through: _,
            agreed,
            paths,
        } => {
            let run_at = book.key.at_utc.clone();
            let run = Carried {
                entry: book,
                delivered: run_deliveries(&paths, delivered),
            };
            let read = run_reply_if_agreed(agreed, run, &run_at, &showing, whole, delivered, now);
            reply_or_read_back(read, listing, protocol)
        }
    }
}

fn reply_or_read_back(reply: Option<Reply>, listing: &Agreement, protocol: &Protocol) -> Reply {
    match reply {
        Some(reply) => reply,
        None => read_back(listing, protocol),
    }
}

fn run_reply_if_agreed(
    agreed: bool,
    run: Carried,
    run_at: &Opt<UtcInstant>,
    showing: &Showing,
    whole: Option<&Stated>,
    delivered: &Map<Delivery>,
    now: &Mag,
) -> Option<Reply> {
    if agreed {
        run_reply(run, run_at, showing, whole, delivered, now)
    } else {
        None
    }
}

/// A read of a book a run folds: the run's statement, with the latest carried statement of the
/// whole where one is held, latest first where their positions compare; none where the two stand at
/// one instant and show the top differently, or the statements of the whole at their instant
/// conflict and the run is not past it, which wants the venue's read-back.
fn run_reply(
    run: Carried,
    run_at: &Opt<UtcInstant>,
    showing: &Showing,
    whole: Option<&Stated>,
    delivered: &Map<Delivery>,
    now: &Mag,
) -> Option<Reply> {
    match whole {
        Some(stated) => {
            let against = against_run(run_at, stated, showing);
            let carried = carried_stated(stated, delivered);
            both_kinds(run, carried, against, stated.agreed, now)
        }
        None => Some(book_of(one_carried(run), now)),
    }
}

/// Where the latest carried statement of a book's whole stands against a run's fold of it: the
/// fold's last change stands at no instant, so the two do not compare; the statement is before it;
/// after it; or at its instant, showing the top as the fold does, or otherwise.
enum Against {
    Apart,
    Before,
    After,
    AtSame,
    AtOther,
}

fn against_run(run_at: &Opt<UtcInstant>, stated: &Stated, showing: &Showing) -> Against {
    match run_at {
        Opt::Some { value } => against_at(value, stated, showing),
        Opt::None => Against::Apart,
    }
}

fn against_at(run_at: &UtcInstant, stated: &Stated, showing: &Showing) -> Against {
    let before = stated.at.strictly_before(run_at);
    let after = run_at.strictly_before(&stated.at);
    let agrees = top_agrees(&stated.shown, showing);
    against_of(before, after, agrees)
}

fn against_of(before: bool, after: bool, agrees: bool) -> Against {
    if before {
        Against::Before
    } else if after {
        Against::After
    } else if agrees {
        Against::AtSame
    } else {
        Against::AtOther
    }
}

/// The two kinds' statements of a book as they stand against each other: latest first where their
/// positions compare; the run's alone where the statements of the whole conflict before it; none
/// where they conflict anywhere else, or the two at one instant show the top differently.
fn both_kinds(
    run: Carried,
    stated: Carried,
    against: Against,
    agreed: bool,
    now: &Mag,
) -> Option<Reply> {
    match against {
        Against::Before => Some(book_of(earlier_kept(run, stated, agreed), now)),
        Against::After => kinds_if_agreed(stated, run, agreed, now),
        Against::Apart | Against::AtSame => kinds_if_agreed(run, stated, agreed, now),
        Against::AtOther => None,
    }
}

/// The run's statement with an earlier statement of the whole, where the statements of the whole
/// at its instant agree; the run's alone where they conflict, since the run is past them.
fn earlier_kept(run: Carried, stated: Carried, agreed: bool) -> Vec<Carried> {
    if agreed {
        two_carried(run, stated)
    } else {
        one_carried(run)
    }
}

/// Two statements in this order, where the statements of the whole agree; none where they
/// conflict.
fn kinds_if_agreed(first: Carried, second: Carried, agreed: bool, now: &Mag) -> Option<Reply> {
    if agreed {
        Some(book_of(two_carried(first, second), now))
    } else {
        None
    }
}

fn book_of(carried: Vec<Carried>, now: &Mag) -> Reply {
    Reply::Book {
        carried,
        now: now.clone(),
    }
}

fn one_carried(only: Carried) -> Vec<Carried> {
    with_carried(Vec::new(), only)
}

fn two_carried(first: Carried, second: Carried) -> Vec<Carried> {
    with_carried(one_carried(first), second)
}

fn with_carried(so_far: Vec<Carried>, one: Carried) -> Vec<Carried> {
    let mut out = so_far;
    out.push(one);
    out
}

fn wants_coverage(read: &Read) -> Reply {
    Reply::NotFixed {
        wants: Wanted::Coverage { of: read.clone() },
    }
}

/// The paths of the runs at a fold's position, each with the greatest reading of a delivery on it.
/// A run sends each change of the book, so none is combined.
fn run_deliveries(paths: &[Path], delivered: &Map<Delivery>) -> Vec<Delivered> {
    let mut out: Vec<Delivered> = Vec::new();
    let mut i: usize = 0;
    while i < paths.len() {
        out = with_delivered(
            out,
            delivered,
            &paths[i].stream,
            &paths[i].subscription,
            &Opt::None,
        );
        i += 1;
    }
    out
}

/// The paths that carry a statement of a book's whole, each with the greatest reading of a
/// delivery on it and the step within which the venue combines the book's changes on it.
fn carrier_deliveries(carriers: &[Carrier], delivered: &Map<Delivery>) -> Vec<Delivered> {
    let mut out: Vec<Delivered> = Vec::new();
    let mut i: usize = 0;
    while i < carriers.len() {
        out = with_delivered(
            out,
            delivered,
            &carriers[i].stream,
            &carriers[i].subscription,
            &carriers[i].conflated,
        );
        i += 1;
    }
    out
}

/// The paths so far, with one more where it is open: a path whose latest delivery is not held has
/// ended, and carries nothing.
fn with_delivered(
    so_far: Vec<Delivered>,
    delivered: &Map<Delivery>,
    stream: &Mag,
    subscription: &Opt<Mag>,
    conflated: &Opt<Precision>,
) -> Vec<Delivered> {
    match get(delivered, &path_place(stream, subscription)) {
        Some(delivery) => {
            let mut out = so_far;
            out.push(Delivered {
                stream: stream.clone(),
                subscription: subscription.clone(),
                reading: delivery.reading.clone(),
                conflated: conflated.clone(),
            });
            out
        }
        None => so_far,
    }
}

/// A statement of a book's whole as it is carried.
fn carried_stated(book: &Stated, delivered: &Map<Delivery>) -> Carried {
    Carried {
        entry: stated_occurrence(book),
        delivered: carrier_deliveries(&book.carriers, delivered),
    }
}

/// Whether a statement of a book's whole shows the top as a run's fold of it does, to the extent
/// the statement states: the same levels on each side where it states the whole; where it states
/// the top, the fold's best levels on each side, as many as the statement states, and none on a
/// side it states with none; or that the venue hides it, both.
fn top_agrees(stated: &Shown, fold: &Showing) -> bool {
    match stated {
        Shown::Levels { sides, extent } => levels_agree(sides, *extent, fold),
        Shown::Hidden => is_hidden(fold),
    }
}

fn levels_agree(sides: &BookSides, extent: BookExtent, fold: &Showing) -> bool {
    match fold {
        Showing::Levels {
            bids,
            asks,
            extent: _,
        } => {
            let stated_bids = by_price(levels_in(&sides.bids, Vec::new()));
            let stated_asks = by_price(levels_in(&sides.asks, Vec::new()));
            let fold_bids = by_price(copied_levels(bids));
            let fold_asks = by_price(copied_levels(asks));
            sides_agree(&stated_bids, &stated_asks, &fold_bids, &fold_asks, extent)
        }
        Showing::Hidden => false,
    }
}

fn sides_agree(
    stated_bids: &[BookLevel],
    stated_asks: &[BookLevel],
    fold_bids: &[BookLevel],
    fold_asks: &[BookLevel],
    extent: BookExtent,
) -> bool {
    match extent {
        BookExtent::Whole => {
            let bids = same_levels(stated_bids, fold_bids);
            let asks = same_levels(stated_asks, fold_asks);
            both(bids, asks)
        }
        BookExtent::Top => {
            let bids = top_side_agrees(stated_bids, fold_bids, true);
            let asks = top_side_agrees(stated_asks, fold_asks, false);
            both(bids, asks)
        }
    }
}

fn copied_levels(levels: &[BookLevel]) -> Vec<BookLevel> {
    let mut out: Vec<BookLevel> = Vec::new();
    let mut i: usize = 0;
    while i < levels.len() {
        out.push(levels[i].clone());
        i += 1;
    }
    out
}

/// Whether a statement of a side's top, by price the least first, is the fold's best levels on that
/// side: the highest prices on the bids, the lowest on the asks, as many as the statement states;
/// a side stated with none is one the fold has none on.
fn top_side_agrees(stated: &[BookLevel], fold: &[BookLevel], highest: bool) -> bool {
    let n = stated.len();
    if n == 0 {
        fold.is_empty()
    } else if n > fold.len() {
        false
    } else {
        let start = top_start(fold.len(), n, highest);
        same_from(stated, fold, start)
    }
}

fn top_start(len: usize, n: usize, highest: bool) -> usize {
    if highest {
        len - n
    } else {
        0
    }
}

fn same_from(stated: &[BookLevel], fold: &[BookLevel], start: usize) -> bool {
    let mut same = true;
    let mut i: usize = 0;
    while i < stated.len() {
        let this = same_level(&stated[i], &fold[start + i]);
        same = both(same, this);
        i += 1;
    }
    same
}

/// The venue's read-back of a book.
fn read_back(listing: &Agreement, protocol: &Protocol) -> Reply {
    Reply::NotFixed {
        wants: Wanted::ReadBack {
            mechanism: Mechanism::Venue {
                listing: listing.clone(),
            },
            key: book_key(protocol, &Opt::None, &Opt::None),
        },
    }
}

/// The reply to a read of a book no run folds: the latest carried statement of its whole, with the
/// paths that carry it, where every statement at its instant shows the same; the venue's read-back
/// where two at that instant show it differently; and the venue's log where none is carried.
fn whole_reply(
    whole: Option<&Stated>,
    read: &Read,
    listing: &Agreement,
    protocol: &Protocol,
    delivered: &Map<Delivery>,
    now: &Mag,
) -> Reply {
    match whole {
        Some(book) => stated_reply(book, listing, protocol, delivered, now),
        None => wants_coverage(read),
    }
}

fn stated_reply(
    book: &Stated,
    listing: &Agreement,
    protocol: &Protocol,
    delivered: &Map<Delivery>,
    now: &Mag,
) -> Reply {
    if book.agreed {
        book_of(one_carried(carried_stated(book, delivered)), now)
    } else {
        read_back(listing, protocol)
    }
}

/// A book read from the latest whole statement of it, as the entry it is: a snapshot of it, each
/// side by price to the extent the venue states, or the venue's statement that it hides it, under
/// the instant of that statement.
fn stated_occurrence(book: &Stated) -> Occurrence {
    Occurrence {
        key: book_key(
            &book.protocol,
            &Opt::Some {
                value: book.at.clone(),
            },
            &Opt::None,
        ),
        written: Written::Venue {
            listing: book.listing.clone(),
            entry: shown_entry(&book.protocol, &book.shown),
        },
    }
}

// The desk's own log: each act by its identity, and each clock its records were read on, with
// what falls due on it.

/// A desk: the channel its instructions are stated on, and the channel its custodian states
/// what became of each act on.
pub struct Desk {
    pub instructs_on: Text,
    pub sends_on: Text,
}

/// What falls due on a clock: an act the log keeps, and the last reading of the clock at which
/// it may be committed.
struct Due {
    last: Mag,
    instruction: Digest,
}

/// A clock the desk's records were read on: its greatest reading applied, whether a reading of
/// another boot of its host has proved it ended, and what falls due on it, filed by when.
struct Seen {
    clock: BootClock,
    passed: Mag,
    ended: bool,
    due: Map<Due>,
}

/// What is the desk's own, as the view holds it: its two channels, each act its log keeps, the
/// clocks its records were read on, the run that wrote the latest record, which is the one run
/// that can still use a right, since a tape's runs are successive, and what that run has stated it
/// carries. A use is written by the run its record makes current, so no earlier run's statements
/// are read again, and a run's statements go with it. And the head of the desk's chain of acts
/// whose effect outlives their sending, which is the tape's, whichever run wrote it: the latest
/// admitted such act, or before the first, the first statement of a word on the tape.
struct Own {
    instructs_on: Text,
    sends_on: Text,
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    current: Opt<Mag>,
    scope: Scope,
    head: Opt<Digest>,
}

/// What a run has stated it carries: each origin, under a key or none; each connection it opens,
/// of a flow of an origin's; and the word it was started on, where it was started to act. A run
/// states its word once: a second statement of one changes nothing.
struct Scope {
    holdings: Vec<Holding>,
    openings: Vec<Opening>,
    word: Opt<Word>,
}

/// The scope of a run that has stated nothing.
fn stated_nothing() -> Scope {
    Scope {
        holdings: Vec::new(),
        openings: Vec::new(),
        word: Opt::None,
    }
}

/// Where an act is filed: its identity's bytes.
fn key_of(instruction: &Digest) -> Vec<u8> {
    let bytes = instruction.bytes();
    let mut key: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < bytes.len() {
        key.push(bytes[i]);
        i += 1;
    }
    key
}

/// Where what falls due is filed on its clock: so that the order of the bytes is the order of
/// the last readings, and of identities after that. A reading's decimal digits come after as
/// many ones as there are digits and a zero, so a reading of fewer digits is before one of
/// more, and two of as many are in the order of their digits.
fn due_key(last: &Mag, instruction: &Digest) -> Vec<u8> {
    let digits = numeral(last);
    let mut key: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    while i < digits.len() {
        key.push(1);
        i += 1;
    }
    key.push(0);
    let mut j: usize = 0;
    while j < digits.len() {
        key.push(digits[j]);
        j += 1;
    }
    let bytes = instruction.bytes();
    let mut k: usize = 0;
    while k < bytes.len() {
        key.push(bytes[k]);
        k += 1;
    }
    key
}

fn mag_under(left: &Mag, right: &Mag) -> bool {
    match left.compare(right) {
        Cmp::Less => true,
        Cmp::Equal | Cmp::Greater => false,
    }
}

fn greater(left: &Mag, right: &Mag) -> Mag {
    match left.compare(right) {
        Cmp::Less => right.clone(),
        Cmp::Equal | Cmp::Greater => left.clone(),
    }
}

/// Whether the beginning of a run on one clock proves another will never be read again: they are
/// clocks of two boots of one host. A tape has one appender at a time, so the other was read by a
/// run of an earlier boot, and a host runs one boot at a time and never returns to one.
fn ends(earlier: &BootClock, later: &BootClock) -> bool {
    let one_host = earlier.host == later.host;
    let one_boot = earlier.boot == later.boot;
    both(one_host, !one_boot)
}

/// A clock with one more reading of a record: its greatest reading, where the record was read
/// on it; ended, where the record begins a run on another boot of its host.
fn advanced_one(seen: Seen, clock: &BootClock, reading: &Mag, begins: bool) -> Seen {
    let Seen {
        clock: of,
        passed,
        ended,
        due,
    } = seen;
    if of == *clock {
        Seen {
            clock: of,
            passed: greater(&passed, reading),
            ended,
            due,
        }
    } else if both(begins, ends(&of, clock)) {
        Seen {
            clock: of,
            passed,
            ended: true,
            due,
        }
    } else {
        Seen {
            clock: of,
            passed,
            ended,
            due,
        }
    }
}

/// The clocks with one more record's reading, and whether that record begins a run.
fn advanced(clocks: Vec<Seen>, clock: &BootClock, reading: &Mag, begins: bool) -> Vec<Seen> {
    let mut found = false;
    let mut out: Vec<Seen> = Vec::new();
    for seen in clocks {
        let same = seen.clock == *clock;
        found = either(found, same);
        out.push(advanced_one(seen, clock, reading, begins));
    }
    if !found {
        out.push(Seen {
            clock: clock.clone(),
            passed: reading.clone(),
            ended: false,
            due: Map::Empty,
        });
    }
    out
}

fn over_on(seen: &Seen, deadline: &Deadline) -> bool {
    if seen.clock == deadline.clock {
        let read_past = mag_under(&deadline.last, &seen.passed);
        either(seen.ended, read_past)
    } else {
        false
    }
}

/// Whether what the prefix proves of time proves a deadline over: its clock read past it, or
/// its clock ended.
fn over_in(clocks: &[Seen], deadline: &Deadline) -> bool {
    let mut over = false;
    let mut i: usize = 0;
    while i < clocks.len() {
        let here = over_on(&clocks[i], deadline);
        over = either(over, here);
        i += 1;
    }
    over
}

fn due_on(seen: Seen, deadline: &Deadline, instruction: &Digest) -> Seen {
    if seen.clock == deadline.clock {
        let Seen {
            clock,
            passed,
            ended,
            due,
        } = seen;
        let filed = put(
            due,
            due_key(&deadline.last, instruction),
            Due {
                last: deadline.last.clone(),
                instruction: instruction.clone(),
            },
        );
        Seen {
            clock,
            passed,
            ended,
            due: filed,
        }
    } else {
        seen
    }
}

/// The clocks with an act falling due on its deadline's clock.
fn with_due(clocks: Vec<Seen>, deadline: &Deadline, instruction: &Digest) -> Vec<Seen> {
    let mut out: Vec<Seen> = Vec::new();
    for seen in clocks {
        out.push(due_on(seen, deadline, instruction));
    }
    out
}

/// Whether an act the log keeps stands so.
fn stands_as(acts: &Map<Instructed>, key: &[u8], standing: Standing) -> bool {
    match get(acts, key) {
        Some(entry) => entry.standing() == standing,
        None => false,
    }
}

fn is_held(acts: &Map<Instructed>, key: &[u8]) -> bool {
    get(acts, key).is_some()
}

/// Whether a run holds the right to send an act the log keeps: the act is eligible, and that run
/// tied it.
fn holds_right(acts: &Map<Instructed>, key: &[u8], run: &Mag) -> bool {
    match get(acts, key) {
        Some(entry) => entry.right_of(run),
        None => false,
    }
}

/// What an act the log keeps asks of its origin, where the log keeps it and its row read that.
fn asked_of(acts: &Map<Instructed>, key: &[u8]) -> Opt<DeskEntry> {
    match get(acts, key) {
        Some(entry) => entry.asks().clone(),
        None => Opt::None,
    }
}

/// Whether an act was tied by the record at a place.
fn tied_there(entry: &Instructed, place: &Mag) -> bool {
    match entry.tied() {
        Opt::Some { value } => value.at == *place,
        Opt::None => false,
    }
}

/// The identity of this node's act where it was tied at the place, or else the one found below it
/// or above it.
fn found_among(
    here: bool,
    key: &[u8],
    below: Option<Digest>,
    above: Option<Digest>,
) -> Option<Digest> {
    if here {
        Digest::from_bytes(key)
    } else {
        match below {
            Some(found) => Some(found),
            None => above,
        }
    }
}

/// The identity of the act the log keeps as tied by the record at a place, where it keeps one: an
/// act is tied at most once, so at most one is.
fn tied_at_in(acts: &Map<Instructed>, place: &Mag) -> Option<Digest> {
    match acts {
        Map::Empty => None,
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => {
            let here = tied_there(value, place);
            let below = tied_at_in(lower, place);
            let above = tied_at_in(higher, place);
            found_among(here, key, below, above)
        }
    }
}

/// Whether a holding is of this origin, under this credential or none as the act names.
fn is_holding(holding: &Holding, origin: &Text, credential: &Opt<Text>) -> bool {
    let of_origin = holding.origin.is(origin.bytes());
    let under_it = holding.credential == *credential;
    both(of_origin, under_it)
}

/// Whether an opening is of the flow an act goes on, and is the connection the act names.
fn is_opening(opening: &Opening, act: &Intent) -> bool {
    let of_origin = opening.origin.is(act.origin.bytes());
    let of_channel = opening.channel.is(act.channel.bytes());
    let the_connection = opening.connection == act.connection;
    both(both(of_origin, of_channel), the_connection)
}

/// Whether a word names a holding of an act's origin, under the credential the act names or under
/// none where it names none, among those that may act.
fn word_names(word: &Opt<Word>, act: &Intent) -> bool {
    match word {
        Opt::Some { value } => {
            let mut named = false;
            let mut i: usize = 0;
            while i < value.acting.len() {
                let this = is_holding(&value.acting[i], &act.origin, &act.credential);
                named = either(named, this);
                i += 1;
            }
            named
        }
        Opt::None => false,
    }
}

/// Whether a run that has stated this scope carries an act: it has stated the act's origin, under
/// the credential the act names, or under none where it names none; it has stated that it opens
/// the connection the act names, of the act's flow; and, where the act's effect outlives its
/// sending, the word it was started on names that holding among those that may act.
fn carries(scope: &Scope, act: &Intent, lasting: bool) -> bool {
    let mut held = false;
    let mut i: usize = 0;
    while i < scope.holdings.len() {
        let this = is_holding(&scope.holdings[i], &act.origin, &act.credential);
        held = either(held, this);
        i += 1;
    }
    let mut opened = false;
    let mut j: usize = 0;
    while j < scope.openings.len() {
        let this = is_opening(&scope.openings[j], act);
        opened = either(opened, this);
        j += 1;
    }
    let under_word = if lasting {
        word_names(&scope.word, act)
    } else {
        true
    };
    both(both(held, opened), under_word)
}

/// A run's holdings, as a list of their own.
fn copied(holdings: &[Holding]) -> Vec<Holding> {
    let mut out: Vec<Holding> = Vec::new();
    let mut i: usize = 0;
    while i < holdings.len() {
        out.push(holdings[i].clone());
        i += 1;
    }
    out
}

/// A run's openings, as a list of their own.
fn copied_openings(openings: &[Opening]) -> Vec<Opening> {
    let mut out: Vec<Opening> = Vec::new();
    let mut i: usize = 0;
    while i < openings.len() {
        out.push(openings[i].clone());
        i += 1;
    }
    out
}

/// The current run's scope after what a record gave: one more holding where the record is its
/// statement that it carries an origin under a key or none, one more opening where it is its
/// statement that it opens a connection, and its word where it is the run's first statement of
/// the word it was started on.
fn scope_after(scope: Scope, gave: &Gave) -> Scope {
    let Scope {
        holdings,
        openings,
        word,
    } = scope;
    match gave {
        Gave::Holding { holding } => {
            let mut more = holdings;
            more.push(holding.clone());
            Scope {
                holdings: more,
                openings,
                word,
            }
        }
        Gave::Opening { opening } => {
            let mut more = openings;
            more.push(opening.clone());
            Scope {
                holdings,
                openings: more,
                word,
            }
        }
        Gave::Word { word: stated } => {
            let kept = match word {
                Opt::Some { value } => Opt::Some { value },
                Opt::None => Opt::Some {
                    value: stated.clone(),
                },
            };
            Scope {
                holdings,
                openings,
                word: kept,
            }
        }
        Gave::World { held: _ }
        | Gave::Instructed {
            instruction: _,
            judged: _,
        }
        | Gave::Tied { tie: _, verdict: _ }
        | Gave::Attempted {
            attempt: _,
            used: _,
            asks: _,
        }
        | Gave::Withheld {
            withhold: _,
            used: _,
        }
        | Gave::Owed { owed: _ } => Scope {
            holdings,
            openings,
            word,
        },
    }
}

/// Whether an act's effect is open: it may have reached the venue, which has not settled it.
fn is_open(standing: Standing) -> bool {
    match standing {
        Standing::Eligible | Standing::Attempted => true,
        Standing::Admitted
        | Standing::Refused
        | Standing::Spent
        | Standing::Withheld
        | Standing::Settled => false,
    }
}

/// Whether a law still reads an act once its deadline is over: its effect is open, and either it
/// outlives its sending or the run that tied it is the current one, which can still state its use.
/// `Act.lean`'s `done`, the other way round.
fn still_read(entry: &Instructed, current: &Opt<Mag>) -> bool {
    let open = is_open(entry.standing());
    let awaited = either(entry.lasting(), entry.tied_by(current));
    both(open, awaited)
}

fn kept_open(acts: &Map<Instructed>, key: &[u8], current: &Opt<Mag>) -> bool {
    match get(acts, key) {
        Some(entry) => still_read(entry, current),
        None => false,
    }
}

/// The acts, and those expired so far, once the tape proves an act's deadline over: expired
/// where it awaited a tie, gone where its effect is closed, kept where it is open.
struct Overdue {
    acts: Map<Instructed>,
    expired: Vec<Digest>,
}

fn overdue(
    acts: Map<Instructed>,
    instruction: &Digest,
    expired: Vec<Digest>,
    current: &Opt<Mag>,
) -> Overdue {
    let key = key_of(instruction);
    let open = kept_open(&acts, &key, current);
    if open {
        Overdue { acts, expired }
    } else {
        let Taken { rest, value } = take(acts, &key);
        let awaited = match value {
            Some(entry) => entry.standing() == Standing::Admitted,
            None => false,
        };
        if awaited {
            let mut out = expired;
            out.push(instruction.clone());
            Overdue {
                acts: rest,
                expired: out,
            }
        } else {
            Overdue {
                acts: rest,
                expired,
            }
        }
    }
}

/// Whether what falls due first on a clock is over.
fn first_over(seen: &Seen) -> bool {
    match first(&seen.due) {
        Some(due) => {
            let read_past = mag_under(&due.last, &seen.passed);
            either(seen.ended, read_past)
        }
        None => false,
    }
}

/// A clock with nothing due on it that it proves over, the acts, and those expired so far.
struct Cleared {
    seen: Seen,
    acts: Map<Instructed>,
    expired: Vec<Digest>,
}

fn cleared(seen: Seen, acts: Map<Instructed>, expired: Vec<Digest>, current: &Opt<Mag>) -> Cleared {
    let over_now = first_over(&seen);
    if over_now {
        let Seen {
            clock,
            passed,
            ended,
            due,
        } = seen;
        let Taken { rest, value } = take_first(due);
        let seen = Seen {
            clock,
            passed,
            ended,
            due: rest,
        };
        match value {
            Some(found) => {
                let Overdue { acts, expired } = overdue(acts, &found.instruction, expired, current);
                cleared(seen, acts, expired, current)
            }
            None => Cleared {
                seen,
                acts,
                expired,
            },
        }
    } else {
        Cleared {
            seen,
            acts,
            expired,
        }
    }
}

/// The clocks and the acts once every act whose deadline the tape proves over is expired or
/// gone, and those expired.
struct Swept {
    clocks: Vec<Seen>,
    acts: Map<Instructed>,
    expired: Vec<Digest>,
}

fn swept(clocks: Vec<Seen>, acts: Map<Instructed>, current: &Opt<Mag>) -> Swept {
    let mut held = acts;
    let mut expired: Vec<Digest> = Vec::new();
    let mut out: Vec<Seen> = Vec::new();
    for seen in clocks {
        let Cleared {
            seen,
            acts,
            expired: so_far,
        } = cleared(seen, held, expired, current);
        held = acts;
        expired = so_far;
        out.push(seen);
    }
    Swept {
        clocks: out,
        acts: held,
        expired,
    }
}

/// Whether a run is the current one.
fn is_current(current: &Opt<Mag>, run: &Mag) -> bool {
    match current {
        Opt::Some { value } => *value == *run,
        Opt::None => false,
    }
}

/// Whether an act goes once another run writes: its effect is open but no law reads it any more,
/// since it does not outlive its sending and the run that tied it is not the current one, and the
/// tape proves its deadline over.
fn gone_with_its_run(entry: &Instructed, clocks: &[Seen], current: &Opt<Mag>) -> bool {
    let open = is_open(entry.standing());
    let read = still_read(entry, current);
    let over = over_in(clocks, entry.deadline());
    both(both(open, !read), over)
}

/// The places found so far, and this one after them where its act goes.
fn with_departed(so_far: Vec<Vec<u8>>, key: &[u8], gone: bool) -> Vec<Vec<u8>> {
    if gone {
        let mut place: Vec<u8> = Vec::new();
        let mut i: usize = 0;
        while i < key.len() {
            place.push(key[i]);
            i += 1;
        }
        let mut out = so_far;
        out.push(place);
        out
    } else {
        so_far
    }
}

/// The places of the acts that go once another run writes, after those found so far, in order.
fn departed_of(
    acts: &Map<Instructed>,
    clocks: &[Seen],
    current: &Opt<Mag>,
    so_far: Vec<Vec<u8>>,
) -> Vec<Vec<u8>> {
    match acts {
        Map::Empty => so_far,
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => {
            let below = departed_of(lower, clocks, current, so_far);
            let gone = gone_with_its_run(value, clocks, current);
            let with_this = with_departed(below, key, gone);
            departed_of(higher, clocks, current, with_this)
        }
    }
}

/// The acts once another run writes: each whose effect does not outlive its sending, tied by a
/// run that is now over, goes where the tape proves its deadline over. A run that died between its
/// tie and its statement of the use leaves nothing behind.
fn departed(acts: Map<Instructed>, clocks: &[Seen], current: &Opt<Mag>) -> Map<Instructed> {
    let gone = departed_of(&acts, clocks, current, Vec::new());
    let mut out = acts;
    for key in gone {
        let Taken { rest, value: _ } = take(out, &key);
        out = rest;
    }
    out
}

/// Whether these frames are the statements made on a channel.
fn is_stated_on(channel: &Text, flow: &Flow) -> bool {
    match flow {
        Flow::Stated { channel: of } => of.is(channel.bytes()),
        Flow::Received {
            origin: _,
            channel: _,
        }
        | Flow::Sent {
            origin: _,
            channel: _,
        } => false,
    }
}

/// The repair owed for a record on one of the desk's own channels whose frame is not that
/// channel's form.
fn owing(arrived: &Arrived, of: Reading) -> Owed {
    Owed {
        position: arrived.position().clone(),
        flow: arrived.flow().clone(),
        reading: of,
        place: Vec::new(),
    }
}

/// What a record on one of the desk's own channels comes to: the acts, the clocks, and what
/// the record gave.
struct Judging {
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    gave: Gave,
}

/// What a record on the desk's channel of instructions says: an instruction and what it is
/// called, or nothing, with the description its frame was read against.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and folded at once"
)]
enum HeardInstruction {
    Instruction {
        instruction: Instruction,
        identity: Digest,
    },
    Nothing {
        of: Reading,
    },
}

fn named(instruction: Instruction, identity: &Opt<Digest>) -> HeardInstruction {
    match identity {
        Opt::Some { value } => HeardInstruction::Instruction {
            instruction,
            identity: value.clone(),
        },
        Opt::None => HeardInstruction::Nothing {
            of: Reading::Statement,
        },
    }
}

fn heard_instruction(arrived: &Arrived) -> HeardInstruction {
    match arrived.frame() {
        Projected::NotOfItsGrammar => HeardInstruction::Nothing { of: Reading::Codec },
        Projected::Tree { root } => match instruction_from(root) {
            Some(instruction) => named(instruction, arrived.identity()),
            None => HeardInstruction::Nothing {
                of: Reading::Statement,
            },
        },
    }
}

// Admission of an act whose effect outlives its sending: the chain it follows, and the funding
// law over what the view keeps.
//
// An act whose effect outlives its sending (a create, a cancel, a quote, an answer to a request for
// quotes) is judged first by the chain: its instruction must follow the head, the latest admitted
// such act on the tape, or before the first, the first statement of a word on it. So no two
// admitted acts follow one instruction, an order named by what it follows and its place is named
// once, an act decided on a view that lacks an earlier one is refused and decided again, and two
// desks on one tape resolve as compare-and-swap. A read exposes nothing and needs no name unique at
// a venue, so reads are outside the chain.
//
// Then by the funding law. Its worst debit is the most it can take from its pool's buying power
// however it fills (`funding::order_debit`): the venue's stated draw of a fill that opens a
// position on its side and the most the terms charge a fill on its listing in any role, at its
// limit, over its least fills, on the account's balance grid. It is admitted where the account's
// attested buying power covers every open act's reserve on the account and its own (Lean's
// `reserves_funded`), and where the reserves of every open act on the tape, with its own, are at
// most the most the word's acts may lose. A reserve is the most an act can take however it fills,
// and so the most it can lose in any world the terms allow, since a contract pays no less than
// nothing: a review that pays every leg nothing is the worst case of every take, and it is the
// reserve. Until the venue's statements release a reserve (the order law's terminal state, its
// fills read through the alias), every reserve stays spent of the bound, which never overstates
// what the word allows. Nothing is assumed: a word, an order, a draw, a charge, a grid or a base
// the view does not show refuses the act, with what it lacks.

/// Why an instruction is refused.
#[derive(Clone, PartialEq, Eq)]
pub enum Refusal {
    /// Its claim's law does not hold of what its act asks, or no row reads what its act asks: a
    /// read the terms do not fix as free, or an act that outlives its sending under the law of
    /// information.
    Unlawful,
    /// Its act outlives its sending, and its instruction follows another than the head of the
    /// desk's chain of such acts on the tape. The head it had to follow is stated, so the desk can
    /// decide again from it.
    Fork { head: Opt<Digest> },
    /// The pool the act draws on cannot cover its worst debit beside every open act's reserve on
    /// its account: short by this much.
    Short { by: Q },
    /// The reserves of every open act on the tape, with this act's worst debit, exceed the most the
    /// word's acts may lose by this much.
    OverBound { by: Q },
    /// What the funding law reads of it is not shown.
    Unshown { lacks: Lacks },
}

/// What the funding law reads of an act that the view does not show.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Lacks {
    /// The word its run acts under: a run that states none may lose nothing.
    Word,
    /// The act's order: its side, its account or its listing, or the quantity and the limit its
    /// step's order statement names.
    Order,
    /// Its worst debit: the terms state no draw of a fill that opens a position on its side, or fix
    /// no charge of a fill on its listing in some role, or its quantity is no whole number of least
    /// fills.
    Debit,
    /// The word's bound in the asset the act draws on: the bound is in another.
    Asset,
    /// The precision the account's balance is held to under its protocol's agreement, as the terms
    /// state it.
    Grid,
    /// The account's buying power, as its keeper attests it.
    Base,
}

/// Whether these bytes begin with the prefix.
fn begins_with(bytes: &[u8], prefix: &[u8]) -> bool {
    let mut same = bytes.len() >= prefix.len();
    let mut i: usize = 0;
    while both(same, i < prefix.len()) {
        same = bytes[i] == prefix[i];
        i += 1;
    }
    same
}

fn shorter_of(left: usize, right: usize) -> usize {
    if left < right {
        left
    } else {
        right
    }
}

fn step_unless(at: usize, found: bool) -> usize {
    if found {
        at
    } else {
        at + 1
    }
}

/// The first place two runs of bytes differ, or the shorter's length where neither differs from
/// the other as far as it goes.
fn first_difference(left: &[u8], right: &[u8]) -> usize {
    let shorter = shorter_of(left.len(), right.len());
    let mut at: usize = 0;
    let mut found = false;
    while both(!found, at < shorter) {
        found = left[at] != right[at];
        at = step_unless(at, found);
    }
    at
}

/// Whether one run of bytes is before another in the order of places: at the first place they
/// differ, the lesser byte; where neither differs from the other as far as it goes, the shorter.
fn bytes_before(left: &[u8], right: &[u8]) -> bool {
    let at = first_difference(left, right);
    let within_both = both(at < left.len(), at < right.len());
    if within_both {
        left[at] < right[at]
    } else {
        left.len() < right.len()
    }
}

/// Where a place in the record of obligations lies against a log's prefix: before every place of
/// the log, among them, or after them all. Every part of a place ends its run, so no place of
/// another log begins with a log's prefix, and a place that neither begins with it nor is before
/// it is after every place that does.
enum Lies {
    Before,
    Among,
    After,
}

fn lies_where(among: bool, before: bool) -> Lies {
    if among {
        Lies::Among
    } else if before {
        Lies::Before
    } else {
        Lies::After
    }
}

fn lies(place: &[u8], prefix: &[u8]) -> Lies {
    let among = begins_with(place, prefix);
    let before = bytes_before(place, prefix);
    lies_where(among, before)
}

/// What a log holds as the view keeps it: each entry stated under its key once, in the order of
/// their places, with the record each stands as of (`records`, one for each entry), and whether
/// two statements disagree under some key of it.
struct Logged {
    entries: Vec<Occurrence>,
    records: Vec<Mag>,
    disagree: bool,
}

fn with_record(so_far: Vec<Mag>, record: &Mag) -> Vec<Mag> {
    let mut out = so_far;
    out.push(record.clone());
    out
}

fn logged_with(so_far: Logged, stated: &Entered) -> Logged {
    let Logged {
        entries,
        records,
        disagree,
    } = so_far;
    match stated {
        Entered::One { entry, record, .. } => Logged {
            entries: with_entry(entries, entry.clone()),
            records: with_record(records, record),
            disagree,
        },
        Entered::Two { .. } => Logged {
            entries,
            records,
            disagree: true,
        },
    }
}

/// What the record of obligations holds under the places that begin with a prefix, after what was
/// found so far, walking only the subtrees that can hold such a place.
fn logged_in(kept: &Map<Entered>, prefix: &[u8], so_far: Logged) -> Logged {
    match kept {
        Map::Empty => so_far,
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => match lies(key, prefix) {
            Lies::Before => logged_in(higher, prefix, so_far),
            Lies::After => logged_in(lower, prefix, so_far),
            Lies::Among => {
                let below = logged_in(lower, prefix, so_far);
                let with_this = logged_with(below, value);
                logged_in(higher, prefix, with_this)
            }
        },
    }
}

/// What a mechanism's log holds, as the view keeps it.
fn log_of(kept: &Map<Entered>, mechanism: &Mechanism) -> Logged {
    let prefix = with_mechanism(Vec::new(), mechanism);
    logged_in(
        kept,
        &prefix,
        Logged {
            entries: Vec::new(),
            records: Vec::new(),
            disagree: false,
        },
    )
}

fn declared_by(stated: &Entered) -> Option<ListingMark> {
    match stated {
        Entered::One { entry, record, .. } => named_listing(entry, record),
        Entered::Two { listing, .. } => listing.clone(),
    }
}

fn add_cash(found: &mut CashMovement, stated: &Entered, asset: &Code, window: &CashWindow) {
    match stated {
        Entered::One { entry, valid, .. } => {
            if let Written::Keeper {
                entry:
                    KeeperEntry::Posting {
                        asset: posted_in,
                        target: PostingTarget::Balance,
                        amount,
                        ..
                    },
                ..
            } = &entry.written
            {
                if names_code(posted_in.id(), asset) {
                    match window.place(valid) {
                        InCashWindow::In => {
                            found.total = found.total.add(amount);
                            found.postings += 1;
                        }
                        InCashWindow::Out => {}
                        InCashWindow::Unplaced => found.unplaced.push(entry.key.clone()),
                    }
                }
            }
        }
        Entered::Two { key, .. } => found.disputed.push(key.clone()),
    }
}

fn with_attestation(out: Vec<Occurrence>, state: &Entered) -> Vec<Occurrence> {
    match state {
        Entered::One { entry, .. } => {
            if is_current_state(&entry.written) {
                with_entry(out, entry.clone())
            } else {
                out
            }
        }
        Entered::Two { .. } => out,
    }
}

fn collect_attestations(
    kept: &Map<Entered>,
    prefix: &[u8],
    out: Vec<Occurrence>,
) -> Vec<Occurrence> {
    match kept {
        Map::Empty => out,
        Map::Node { key, value, lower, higher, .. } => match lies(key, prefix) {
            Lies::Before => collect_attestations(higher, prefix, out),
            Lies::After => collect_attestations(lower, prefix, out),
            Lies::Among => {
                let below = collect_attestations(lower, prefix, out);
                collect_attestations(higher, prefix, with_attestation(below, value))
            }
        },
    }
}

fn cash_in(
    kept: &Map<Entered>,
    prefix: &[u8],
    asset: &Code,
    window: &CashWindow,
    found: &mut CashMovement,
) {
    match kept {
        Map::Empty => {}
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => match lies(key, prefix) {
            Lies::Before => cash_in(higher, prefix, asset, window, found),
            Lies::After => cash_in(lower, prefix, asset, window, found),
            Lies::Among => {
                cash_in(lower, prefix, asset, window, found);
                add_cash(found, value, asset, window);
                cash_in(higher, prefix, asset, window, found);
            }
        },
    }
}

fn include_listing(mut found: Vec<ListingMark>, entry: &Entered) -> Vec<ListingMark> {
    let Some(mark) = declared_by(entry) else {
        return found;
    };
    if !found.is_empty() {
        let last = found.len() - 1;
        if found[last].agreement == mark.agreement {
            if mark.record.compare(&found[last].record) == Cmp::Less {
                found[last] = mark;
            }
            return found;
        }
    }
    found.push(mark);
    found
}

/// Obligations of one venue subject are contiguous in the tree. Read their declarations in
/// order, retaining the first usable record for each listing.
fn listings_in(kept: &Map<Entered>, prefix: &[u8], found: Vec<ListingMark>) -> Vec<ListingMark> {
    match kept {
        Map::Empty => found,
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => match lies(key, prefix) {
            Lies::Before => listings_in(higher, prefix, found),
            Lies::After => listings_in(lower, prefix, found),
            Lies::Among => {
                let below = listings_in(lower, prefix, found);
                let with_here = include_listing(below, value);
                listings_in(higher, prefix, with_here)
            }
        },
    }
}

/// Where an instant stands against the latest held: later, earlier, or at it. An instant not
/// stated is before every stated one, and at every other not stated.
enum Placed {
    Later,
    Earlier,
    Same,
}

fn placed_by(later: bool, earlier: bool) -> Placed {
    if later {
        Placed::Later
    } else if earlier {
        Placed::Earlier
    } else {
        Placed::Same
    }
}

fn placed_between(held: &UtcInstant, at: &UtcInstant) -> Placed {
    let later = held.strictly_before(at);
    let earlier = at.strictly_before(held);
    placed_by(later, earlier)
}

fn placed(held: &Opt<UtcInstant>, at: &Opt<UtcInstant>) -> Placed {
    match held {
        Opt::None => match at {
            Opt::None => Placed::Same,
            Opt::Some { value: _ } => Placed::Later,
        },
        Opt::Some { value: held } => match at {
            Opt::None => Placed::Earlier,
            Opt::Some { value } => placed_between(held, value),
        },
    }
}

/// Parameters, as a list of their own.
fn copied_params(params: &[Param]) -> Vec<Param> {
    let mut out: Vec<Param> = Vec::new();
    let mut i: usize = 0;
    while i < params.len() {
        out.push(params[i].clone());
        i += 1;
    }
    out
}

/// Two lists of parameters are the same, one by one.
fn same_params(left: &[Param], right: &[Param]) -> bool {
    let mut same = left.len() == right.len();
    let mut i: usize = 0;
    while both(same, i < left.len()) {
        same = left[i] == right[i];
        i += 1;
    }
    same
}

/// The latest of a listing's terms found so far: none, or the parameters its venue stated at the
/// latest instant, and whether every statement at that instant said the same.
enum LatestTerms {
    Unstated,
    At {
        at: Opt<UtcInstant>,
        params: Vec<Param>,
        records: Vec<Mag>,
        agreed: bool,
    },
}

fn latest_terms_with(
    so_far: LatestTerms,
    at: &Opt<UtcInstant>,
    params: &[Param],
    record: &Mag,
) -> LatestTerms {
    match so_far {
        LatestTerms::Unstated => LatestTerms::At {
            at: at.clone(),
            params: copied_params(params),
            records: with_record(Vec::new(), record),
            agreed: true,
        },
        LatestTerms::At {
            at: held,
            params: held_params,
            records,
            agreed,
        } => match placed(&held, at) {
            Placed::Later => LatestTerms::At {
                at: at.clone(),
                params: copied_params(params),
                records: with_record(Vec::new(), record),
                agreed: true,
            },
            Placed::Earlier => LatestTerms::At {
                at: held,
                params: held_params,
                records,
                agreed,
            },
            Placed::Same => {
                let same = same_params(&held_params, params);
                LatestTerms::At {
                    at: held,
                    params: held_params,
                    records: with_record(records, record),
                    agreed: both(agreed, same),
                }
            }
        },
    }
}

/// The latest terms found so far, with one more entry of a listing's log, where it is the venue's
/// statement of the listing's terms.
fn terms_entry_with(so_far: LatestTerms, occurrence: &Occurrence, record: &Mag) -> LatestTerms {
    match &occurrence.written {
        Written::Venue { listing: _, entry } => match entry {
            VenueEntry::ListingTerms {
                params,
                legs: _,
                trading_state: _,
            }
            | VenueEntry::AgreementTerms { params } => {
                latest_terms_with(so_far, &occurrence.key.at_utc, params, record)
            }
            VenueEntry::BookSnapshot { .. }
            | VenueEntry::BookHidden { .. }
            | VenueEntry::LevelNow { .. }
            | VenueEntry::LevelChange { .. }
            | VenueEntry::RowInserted { .. }
            | VenueEntry::RowUpdated { .. }
            | VenueEntry::RowDeleted { .. }
            | VenueEntry::RowsReset { .. }
            | VenueEntry::Trade { .. }
            | VenueEntry::Fill { .. }
            | VenueEntry::InterestStep { .. }
            | VenueEntry::InterestState { .. }
            | VenueEntry::Refusal { .. }
            | VenueEntry::Alias { .. }
            | VenueEntry::Attestation { .. } => so_far,
        },
        Written::Publisher { .. }
        | Written::Power { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => so_far,
    }
}

struct StatedTerms {
    params: Vec<Param>,
    records: Vec<Mag>,
}

fn terms_if_agreed(latest: LatestTerms, disagree: bool) -> Opt<StatedTerms> {
    match latest {
        LatestTerms::Unstated => Opt::None,
        LatestTerms::At {
            at: _,
            params,
            records,
            agreed,
        } => {
            if both(agreed, !disagree) {
                Opt::Some {
                    value: StatedTerms { params, records },
                }
            } else {
                Opt::None
            }
        }
    }
}

/// A listing's terms as the latest of its venue's statements of them says, where every statement
/// at the latest instant says the same and no two statements under one key of its log disagree.
fn latest_terms(kept: &Map<Entered>, listing: &Agreement) -> Opt<StatedTerms> {
    let logged = log_of(
        kept,
        &Mechanism::Venue {
            listing: listing.clone(),
        },
    );
    let mut latest = LatestTerms::Unstated;
    let mut i: usize = 0;
    while i < logged.entries.len() {
        latest = terms_entry_with(latest, &logged.entries[i], &logged.records[i]);
        i += 1;
    }
    terms_if_agreed(latest, logged.disagree)
}

/// A term as one agreement a listing is under states it: the agreement, and the term.
struct StatedBy {
    by: Agreement,
    param: Param,
}

/// The statements gathered so far, with one more.
fn with_stated(so_far: Vec<StatedBy>, by: &Agreement, param: &Param) -> Vec<StatedBy> {
    let mut out = so_far;
    out.push(StatedBy {
        by: by.clone(),
        param: param.clone(),
    });
    out
}

/// The statements gathered so far, with each of an agreement's terms.
fn stated_by_with(so_far: Vec<StatedBy>, by: &Agreement, params: &[Param]) -> Vec<StatedBy> {
    let mut out = so_far;
    let mut i: usize = 0;
    while i < params.len() {
        out = with_stated(out, by, &params[i]);
        i += 1;
    }
    out
}

/// Whether an agreement is among these.
fn is_among(agreements: &[Agreement], agreement: &Agreement) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < agreements.len() {
        let same = agreements[i] == *agreement;
        found = either(found, same);
        i += 1;
    }
    found
}

/// These agreements, with one more after them.
fn with_agreement(so_far: Vec<Agreement>, agreement: &Agreement) -> Vec<Agreement> {
    let mut out = so_far;
    out.push(agreement.clone());
    out
}

/// The agreements gathered or waiting so far, and those whose terms come next.
struct Named {
    seen: Vec<Agreement>,
    next: Vec<Agreement>,
}

/// What is named so far, with the agreement a term names, where it names one not seen yet.
fn named_with(so_far: Named, param: &Param) -> Named {
    match &param.value {
        ParamValue::Agreement { agreement } => {
            let known = is_among(&so_far.seen, agreement);
            if known {
                so_far
            } else {
                let Named { seen, next } = so_far;
                Named {
                    seen: with_agreement(seen, agreement),
                    next: with_agreement(next, agreement),
                }
            }
        }
        ParamValue::Scalar { value: _ }
        | ParamValue::Instant { value: _ }
        | ParamValue::Asset { asset: _ }
        | ParamValue::Quantity { quantity: _ }
        | ParamValue::Flag { value: _ }
        | ParamValue::Legs { items: _ }
        | ParamValue::Source { source: _ }
        | ParamValue::Inline { source: _, text: _ } => so_far,
    }
}

fn named_in(so_far: Named, params: &[Param]) -> Named {
    let mut out = so_far;
    let mut i: usize = 0;
    while i < params.len() {
        out = named_with(out, &params[i]);
        i += 1;
    }
    out
}

/// One round of gathering a listing's terms: the statements so far, the agreements seen, and
/// those named for the next round.
struct Round {
    stated: Vec<StatedBy>,
    seen: Vec<Agreement>,
    next: Vec<Agreement>,
    records: Vec<Mag>,
    wants: Vec<Wanted>,
}

/// A round with one more agreement's terms: what its venue's latest statement of them gives, and
/// the agreements they name that are not seen yet.
fn round_with(kept: &Map<Entered>, mut so_far: Round, agreement: &Agreement) -> Round {
    match latest_terms(kept, agreement) {
        Opt::None => {
            so_far.wants.push(Wanted::Terms {
                agreement: agreement.clone(),
            });
            so_far
        }
        Opt::Some { value } => {
            let named = named_in(
                Named {
                    seen: so_far.seen,
                    next: so_far.next,
                },
                &value.params,
            );
            so_far.stated = stated_by_with(so_far.stated, agreement, &value.params);
            so_far.seen = named.seen;
            so_far.next = named.next;
            for record in value.records {
                if !so_far.records.contains(&record) {
                    so_far.records.push(record);
                }
            }
            so_far
        }
    }
}

fn round_of(kept: &Map<Entered>, so_far: Round, frontier: &[Agreement]) -> Round {
    let mut out = so_far;
    let mut i: usize = 0;
    while i < frontier.len() {
        out = round_with(kept, out, &frontier[i]);
        i += 1;
    }
    out
}

/// Every statement of a term by an agreement a listing is under: its own terms, then those of
/// each agreement they name (the event a market is listed in), then of each agreement those name
/// (its series), and so on until no agreement is named that was not gathered, each agreement once.
/// It ends: each round gathers only agreements no earlier round did, and the view holds the terms
/// of finitely many.
fn gathered(kept: &Map<Entered>, listing: &Agreement) -> Round {
    let mut round = Round {
        stated: Vec::new(),
        seen: with_agreement(Vec::new(), listing),
        next: Vec::new(),
        records: Vec::new(),
        wants: Vec::new(),
    };
    let mut frontier = with_agreement(Vec::new(), listing);
    while !frontier.is_empty() {
        round = round_of(kept, round, &frontier);
        frontier = core::mem::take(&mut round.next);
    }
    round
}

/// Whether a statement before this place is of this term.
fn term_stated_before(all: &[StatedBy], before: usize, quantity: &Quantity) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = all[j].param.quantity == *quantity;
        found = either(found, same);
        j += 1;
    }
    found
}

/// Whether another statement leaves a candidate standing: it is of another term, it says the
/// same, or the terms put the candidate's agreement over its own for the term.
fn leaves_standing(candidate: &StatedBy, other: &StatedBy, stated: &Terms) -> bool {
    let other_term = other.param.quantity != candidate.param.quantity;
    let agrees = other.param.value == candidate.param.value;
    if either(other_term, agrees) {
        true
    } else {
        stated.stands_over(
            &candidate.param.quantity,
            candidate.by.id().registry(),
            other.by.id().registry(),
        )
    }
}

/// Whether a statement stands over every statement of its term that says otherwise.
fn stands_over_every(candidate: &StatedBy, all: &[StatedBy], stated: &Terms) -> bool {
    let mut stands = true;
    let mut j: usize = 0;
    while j < all.len() {
        let left = leaves_standing(candidate, &all[j], stated);
        stands = both(stands, left);
        j += 1;
    }
    stands
}

fn standing_with(
    so_far: Opt<Param>,
    candidate: &StatedBy,
    all: &[StatedBy],
    of: &Quantity,
    stated: &Terms,
) -> Opt<Param> {
    match so_far {
        Opt::Some { value } => Opt::Some { value },
        Opt::None => {
            let of_it = candidate.param.quantity == *of;
            let stands = stands_over_every(candidate, all, stated);
            if both(of_it, stands) {
                Opt::Some {
                    value: candidate.param.clone(),
                }
            } else {
                Opt::None
            }
        }
    }
}

/// The statement of a term that stands, where one does: one that every other statement of the
/// term agrees with or yields to by a precedence the terms state.
fn standing(all: &[StatedBy], of: &Quantity, stated: &Terms) -> Opt<Param> {
    let mut found: Opt<Param> = Opt::None;
    let mut j: usize = 0;
    while j < all.len() {
        found = standing_with(found, &all[j], all, of, stated);
        j += 1;
    }
    found
}

/// The terms in force for a listing: every term the agreements it is under state (`gathered`),
/// each once, in the order first stated. A term every statement of which agrees is in force. A
/// term two agreements state differently is in force only where the terms state a precedence under
/// which one statement stands over every other that differs (Kalshi's event's fee formula over its
/// series'); otherwise no source says which it is, and it is not in force.
fn listing_params(kept: &Map<Entered>, stated: &Terms, listing: &Agreement) -> Vec<Param> {
    terms_of(kept, stated, listing).terms
}

fn terms_of(kept: &Map<Entered>, stated: &Terms, listing: &Agreement) -> Listing {
    let Round {
        stated: all,
        seen: _,
        next: _,
        records,
        mut wants,
    } = gathered(kept, listing);
    let mut terms = Vec::new();
    let mut at: usize = 0;
    while at < all.len() {
        let quantity = &all[at].param.quantity;
        if !term_stated_before(&all, at, quantity) {
            match standing(&all, quantity, stated) {
                Opt::Some { value } => terms.push(value),
                Opt::None => wants.push(Wanted::TermPrecedence {
                    listing: listing.clone(),
                    quantity: quantity.clone(),
                }),
            }
        }
        at += 1;
    }
    Listing {
        agreement: listing.clone(),
        terms,
        records,
        wants,
    }
}

fn read_listing(kept: &Map<Entered>, stated: &Terms, mark: &ListingMark) -> Listing {
    let mut listing = terms_of(kept, stated, &mark.agreement);
    if !listing.records.contains(&mark.record) {
        listing.records.push(mark.record.clone());
    }
    listing
}

/// Whether a name is the one a description's code writes: one registry and one code.
fn names_code(id: &Scoped, code: &Code) -> bool {
    let of_registry = code.registry.is(id.registry());
    let of_code = code.code.is(id.code());
    both(of_registry, of_code)
}

/// An asset as the name a description's code writes.
fn asset_named(code: &Code) -> Asset {
    Asset::of(Scoped::of(code.registry.bytes(), code.code.bytes()))
}

/// The latest of a keeper's attestations of an account's buying power found so far: none, or
/// the value at the latest instant, the record it stands as of, and whether every attestation at
/// that instant agrees.
enum LatestValue {
    Unstated,
    At {
        at: Opt<UtcInstant>,
        value: Q,
        record: Mag,
        agreed: bool,
    },
}

/// The later of two records.
fn later_record(held: Mag, other: &Mag) -> Mag {
    match held.compare(other) {
        Cmp::Less => other.clone(),
        Cmp::Equal | Cmp::Greater => held,
    }
}

fn value_with(so_far: LatestValue, at: &Opt<UtcInstant>, value: &Q, record: &Mag) -> LatestValue {
    match so_far {
        LatestValue::Unstated => LatestValue::At {
            at: at.clone(),
            value: value.clone(),
            record: record.clone(),
            agreed: true,
        },
        LatestValue::At {
            at: held,
            value: held_value,
            record: held_record,
            agreed,
        } => match placed(&held, at) {
            Placed::Later => LatestValue::At {
                at: at.clone(),
                value: value.clone(),
                record: record.clone(),
                agreed: true,
            },
            Placed::Earlier => LatestValue::At {
                at: held,
                value: held_value,
                record: held_record,
                agreed,
            },
            Placed::Same => {
                let same = held_value == *value;
                LatestValue::At {
                    at: held,
                    value: held_value,
                    record: later_record(held_record, record),
                    agreed: both(agreed, same),
                }
            }
        },
    }
}

fn base_if(
    so_far: LatestValue,
    at: &Opt<UtcInstant>,
    value: &Q,
    record: &Mag,
    of_it: bool,
) -> LatestValue {
    if of_it {
        value_with(so_far, at, value, record)
    } else {
        so_far
    }
}

/// The attestations found so far, with one more entry of a keeper's log, where it attests the
/// buying power a draw is on: its asset, in the projection the draw names.
fn base_entry_with(
    so_far: LatestValue,
    occurrence: &Occurrence,
    record: &Mag,
    on: &DrawnOn,
) -> LatestValue {
    match &occurrence.written {
        Written::Keeper { account: _, entry } => match entry {
            KeeperEntry::Attestation {
                projection,
                asset,
                valuation_basis: _,
                value,
                unit: _,
                prospective_act,
            } => {
                let of_projection = names_code(projection.id(), &on.projection);
                let of_asset = names_code(asset.id(), &on.asset);
                let of_it = both(
                    both(of_projection, of_asset),
                    matches!(prospective_act, Opt::None),
                );
                base_if(so_far, &occurrence.key.at_utc, value, record, of_it)
            }
            KeeperEntry::Posting { .. } | KeeperEntry::Entitlement { .. } => so_far,
        },
        Written::Publisher { .. }
        | Written::Power { .. }
        | Written::Venue { .. }
        | Written::Rail { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => so_far,
    }
}

/// An account's buying power as its keeper attests it, and the record the attestation stands as
/// of: the latest record that states it, since a later read of a keeper's current state is its
/// state as it served it.
struct Attested {
    value: Q,
    record: Mag,
}

/// An account's buying power, in the asset and projection a draw is on, as its keeper attests it:
/// the attestation at the latest instant, where every one at it agrees and no two statements under
/// one key of the keeper's log disagree.
fn attested(kept: &Map<Entered>, account: &Agreement, on: &DrawnOn) -> Opt<Attested> {
    let logged = log_of(
        kept,
        &Mechanism::Keeper {
            account: account.clone(),
        },
    );
    let mut latest = LatestValue::Unstated;
    let mut i: usize = 0;
    while i < logged.entries.len() {
        latest = base_entry_with(latest, &logged.entries[i], &logged.records[i], on);
        i += 1;
    }
    match latest {
        LatestValue::Unstated => Opt::None,
        LatestValue::At {
            at: _,
            value,
            record,
            agreed,
        } => {
            if both(agreed, !logged.disagree) {
                Opt::Some {
                    value: Attested { value, record },
                }
            } else {
                Opt::None
            }
        }
    }
}

/// Whether an act's reserve still counts: it awaits a tie, is eligible, or was attempted, so it
/// may yet reach its venue or may have. A refused, spent, withheld or settled act takes nothing.
fn holds_reserve(standing: Standing) -> bool {
    match standing {
        Standing::Admitted | Standing::Eligible | Standing::Attempted => true,
        Standing::Refused | Standing::Spent | Standing::Withheld | Standing::Settled => false,
    }
}

/// Whether what an act asks is for this account.
fn asked_for(asked: &Opt<DeskEntry>, account: &Agreement) -> bool {
    match asked {
        Opt::Some { value } => match value {
            DeskEntry::Requested {
                protocol: _,
                step: _,
                interest: _,
                account: of,
                listing: _,
                side: _,
                fields: _,
                terms: _,
            } => match of {
                Opt::Some { value: of } => *of == *account,
                Opt::None => false,
            },
        },
        Opt::None => false,
    }
}

// Reserves and their release. An act's admission reserved the most its order can take however it
// fills. The venue's own statements release it: once the venue states where the order stands in a
// state its protocol makes terminal, no fill follows, and what it still holds is what its filled
// quantity can take. Against the account's buying power, even that is held only until the keeper
// attests the account at a later record, since a later read of the keeper's current state is the
// state as it served it, every fill before it in. Against the word's bound, a filled order's worst
// case stays what it can have cost, since a unit held may be paid nothing, until the venue's power
// fixes its listing's payout finally: from then it holds what it can have cost less what its fills
// are paid, the word's cash outcome of it, below zero where the position made money. Each act's
// fills stand alone against the word: a venue that may void one fill and not another (Kalshi's
// trade cancellations) leaves no world in which two acts' fills on one listing must net. A status
// of the reply alone releases nothing: it is about the request, and what the venue changed only
// its statements say.

/// What an open act holds back: against the buying power of its account, and against the word's
/// bound.
struct HeldBack {
    funding: Q,
    bound: Q,
}

fn holding(funding: Q, bound: Q) -> HeldBack {
    HeldBack { funding, bound }
}

fn nothing_held() -> HeldBack {
    holding(Q::zero(), Q::zero())
}

fn added(left: HeldBack, right: HeldBack) -> HeldBack {
    holding(
        left.funding.add(&right.funding),
        left.bound.add(&right.bound),
    )
}

/// An act's whole reserve, held against both.
fn whole(reserve: &Opt<Q>) -> HeldBack {
    match reserve {
        Opt::Some { value } => holding(value.clone(), value.clone()),
        Opt::None => nothing_held(),
    }
}

/// The interest an act opens and the listing it is on, as what it asks names them.
struct Opened {
    listing: Agreement,
    interest: Interest,
}

fn opened_by(asked: &DeskEntry) -> Opt<Opened> {
    match asked {
        DeskEntry::Requested {
            protocol: _,
            step: _,
            interest,
            account: _,
            listing,
            side: _,
            fields: _,
            terms: _,
        } => match interest {
            Opt::None => Opt::None,
            Opt::Some { value: interest } => match listing {
                Opt::None => Opt::None,
                Opt::Some { value: listing } => Opt::Some {
                    value: Opened {
                        listing: listing.clone(),
                        interest: interest.clone(),
                    },
                },
            },
        },
    }
}

/// The venue's names found so far for the desk's name of an interest, with the one an entry
/// states, where it is the venue's statement that the two are one interest's and the name is new.
fn alias_with(
    so_far: Vec<Interest>,
    occurrence: &Occurrence,
    interest: &Interest,
) -> Vec<Interest> {
    match &occurrence.written {
        Written::Venue { listing: _, entry } => match entry {
            VenueEntry::Alias {
                interest: named,
                alias,
            } => {
                let of_it = *named == *interest;
                let new = !is_interest_among(&so_far, alias);
                if both(of_it, new) {
                    let mut out = so_far;
                    out.push(alias.clone());
                    out
                } else {
                    so_far
                }
            }
            VenueEntry::BookSnapshot { .. }
            | VenueEntry::BookHidden { .. }
            | VenueEntry::LevelNow { .. }
            | VenueEntry::LevelChange { .. }
            | VenueEntry::RowInserted { .. }
            | VenueEntry::RowUpdated { .. }
            | VenueEntry::RowDeleted { .. }
            | VenueEntry::RowsReset { .. }
            | VenueEntry::Trade { .. }
            | VenueEntry::Fill { .. }
            | VenueEntry::InterestStep { .. }
            | VenueEntry::InterestState { .. }
            | VenueEntry::Refusal { .. }
            | VenueEntry::ListingTerms { .. }
            | VenueEntry::AgreementTerms { .. }
            | VenueEntry::Attestation { .. } => so_far,
        },
        Written::Publisher { .. }
        | Written::Power { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => so_far,
    }
}

fn is_interest_among(interests: &[Interest], interest: &Interest) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < interests.len() {
        let same = interests[i] == *interest;
        found = either(found, same);
        i += 1;
    }
    found
}

/// Every name the venue states for the desk's name of an interest in a listing's log.
fn aliases_in(logged: &Logged, interest: &Interest) -> Vec<Interest> {
    let mut out: Vec<Interest> = Vec::new();
    let mut i: usize = 0;
    while i < logged.entries.len() {
        out = alias_with(out, &logged.entries[i], interest);
        i += 1;
    }
    out
}

/// Whether a statement names the act's interest: by the desk's own name, or by the one name the
/// venue states for it. Where the venue states two names for it, they disagree, and only the
/// desk's own name joins.
fn names_the_order(named: &Interest, interest: &Interest, aliases: &[Interest]) -> bool {
    let own = *named == *interest;
    let one_alias = aliases.len() == 1;
    let by_alias = both(one_alias, is_interest_among(aliases, named));
    either(own, by_alias)
}

/// The latest statement found so far of where an act's order stands: its state and the numbers
/// stated of it, at its instant, the record it stands as of, and whether every statement at that
/// instant agrees.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made while one act's order is read and taken apart at once"
)]
enum LatestState {
    Unstated,
    At {
        at: Opt<UtcInstant>,
        state: State,
        fields: Vec<NamedNumber>,
        record: Mag,
        agreed: bool,
    },
}

fn state_at(
    at: &Opt<UtcInstant>,
    state: &State,
    fields: &[NamedNumber],
    record: &Mag,
) -> LatestState {
    LatestState::At {
        at: at.clone(),
        state: state.clone(),
        fields: copied_numbers(fields),
        record: record.clone(),
        agreed: true,
    }
}

fn copied_numbers(fields: &[NamedNumber]) -> Vec<NamedNumber> {
    let mut out: Vec<NamedNumber> = Vec::new();
    let mut i: usize = 0;
    while i < fields.len() {
        out.push(fields[i].clone());
        i += 1;
    }
    out
}

fn latest_state_with(
    so_far: LatestState,
    at: &Opt<UtcInstant>,
    state: &State,
    fields: &[NamedNumber],
    record: &Mag,
) -> LatestState {
    match so_far {
        LatestState::Unstated => state_at(at, state, fields, record),
        LatestState::At {
            at: held,
            state: held_state,
            fields: held_fields,
            record: held_record,
            agreed,
        } => match placed(&held, at) {
            Placed::Later => state_at(at, state, fields, record),
            Placed::Earlier => LatestState::At {
                at: held,
                state: held_state,
                fields: held_fields,
                record: held_record,
                agreed,
            },
            Placed::Same => {
                let same_state = held_state == *state;
                let same_fields = held_fields.as_slice() == fields;
                LatestState::At {
                    at: held,
                    state: held_state,
                    fields: held_fields,
                    record: held_record,
                    agreed: both(agreed, both(same_state, same_fields)),
                }
            }
        },
    }
}

/// The latest statements found so far, with one more entry of the listing's log, where it states
/// where the act's order stands under its protocol.
fn order_state_with(
    so_far: LatestState,
    occurrence: &Occurrence,
    record: &Mag,
    protocol: &Protocol,
    interest: &Interest,
    aliases: &[Interest],
) -> LatestState {
    match &occurrence.written {
        Written::Venue { listing: _, entry } => match entry {
            VenueEntry::InterestState {
                interest: named,
                protocol: of,
                state,
                account: _,
                fields,
            } => {
                let of_order = names_the_order(named, interest, aliases);
                let of_protocol = *of == *protocol;
                if both(of_order, of_protocol) {
                    latest_state_with(so_far, &occurrence.key.at_utc, state, fields, record)
                } else {
                    so_far
                }
            }
            VenueEntry::BookSnapshot { .. }
            | VenueEntry::BookHidden { .. }
            | VenueEntry::LevelNow { .. }
            | VenueEntry::LevelChange { .. }
            | VenueEntry::RowInserted { .. }
            | VenueEntry::RowUpdated { .. }
            | VenueEntry::RowDeleted { .. }
            | VenueEntry::RowsReset { .. }
            | VenueEntry::Trade { .. }
            | VenueEntry::Fill { .. }
            | VenueEntry::InterestStep { .. }
            | VenueEntry::Alias { .. }
            | VenueEntry::Refusal { .. }
            | VenueEntry::ListingTerms { .. }
            | VenueEntry::AgreementTerms { .. }
            | VenueEntry::Attestation { .. } => so_far,
        },
        Written::Publisher { .. }
        | Written::Power { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => so_far,
    }
}

/// The venue's statement that an act's order ended: the quantity it states filled, and the record
/// the statement stands as of.
struct Ended {
    filled: Q,
    record: Mag,
}

fn ended_if(stated: &Terms, protocol: &Protocol, latest: LatestState) -> Opt<Ended> {
    match latest {
        LatestState::Unstated => Opt::None,
        LatestState::At {
            at: _,
            state,
            fields,
            record,
            agreed,
        } => {
            let terminal = stated.terminal(protocol, &state) == Opt::Some { value: true };
            if both(agreed, terminal) {
                match stated.filled(protocol, &fields) {
                    Opt::Some { value } => Opt::Some {
                        value: Ended {
                            filled: value,
                            record,
                        },
                    },
                    Opt::None => Opt::None,
                }
            } else {
                Opt::None
            }
        }
    }
}

/// Where the venue's latest statement of an act's order puts it in a state its protocol makes
/// terminal, the quantity it states filled and the record it stands as of. Not shown where the
/// listing's log states no such statement, two disagree at the latest instant, or the terms name
/// no filled number the statement says once.
fn ended_of(
    kept: &Map<Entered>,
    stated: &Terms,
    protocol: &Protocol,
    opened: &Opened,
) -> Opt<Ended> {
    let logged = log_of(
        kept,
        &Mechanism::Venue {
            listing: opened.listing.clone(),
        },
    );
    let aliases = aliases_in(&logged, &opened.interest);
    let mut latest = LatestState::Unstated;
    let mut i: usize = 0;
    while i < logged.entries.len() {
        latest = order_state_with(
            latest,
            &logged.entries[i],
            &logged.records[i],
            protocol,
            &opened.interest,
            &aliases,
        );
        i += 1;
    }
    ended_if(stated, protocol, latest)
}

/// Whether the keeper attests the account's buying power at a later record than this one.
fn attested_after(kept: &Map<Entered>, account: &Agreement, on: &DrawnOn, record: &Mag) -> bool {
    match attested(kept, account, on) {
        Opt::Some { value } => value.record.compare(record) == Cmp::Greater,
        Opt::None => false,
    }
}

/// What an order that ended still holds, from the most its filled quantity can take: against its
/// account until the keeper attests the account at a later record than the statement that ended it,
/// and against the word's bound until the venue fixes its listing's payout finally, then that less
/// what the filled quantity is paid (`against_word`). Where the venue states more filled than the
/// order asked, or what the filled quantity can take is not shown, the whole reserve.
fn ended_holds(
    order: &OrderAsked,
    ended: &Ended,
    reserve: &Opt<Q>,
    kept: &Map<Entered>,
    stated: &Terms,
    listing: &Agreement,
) -> HeldBack {
    let beyond = order.ordered.quantity.sub(&ended.filled).is_negative();
    let below = ended.filled.is_negative();
    if either(beyond, below) {
        return whole(reserve);
    }
    let filled = Ordered {
        quantity: ended.filled.clone(),
        limit: order.ordered.limit.clone(),
        least: order.ordered.least.clone(),
    };
    match stated.drawn_on(&order.protocol, order.side, true) {
        Opt::None => whole(reserve),
        Opt::Some { value: on } => {
            match stated.balance_precision(&order.protocol, &asset_named(&on.asset)) {
                Opt::None => whole(reserve),
                Opt::Some { value: grid } => match order_debit(
                    stated,
                    &order.protocol,
                    order.side,
                    &filled,
                    &order.params,
                    &grid,
                ) {
                    Opt::None => whole(reserve),
                    Opt::Some { value: debit } => {
                        let covered = attested_after(kept, &order.account, &on, &ended.record);
                        let word =
                            against_word(kept, stated, order, listing, &on, &ended.filled, &debit);
                        holding(held_against_account(covered, &debit), word)
                    }
                },
            }
        }
    }
}

/// What an ended order still holds against its account: nothing once a later attestation holds
/// its fills, what its filled quantity can take until then.
fn held_against_account(covered: bool, debit: &Q) -> Q {
    if covered {
        Q::zero()
    } else {
        debit.clone()
    }
}

/// The latest fix found so far of a listing's payout under a provision: none, or the value at the
/// latest instant, its unit, whether the fix says it is preliminary, and whether every fix at that
/// instant agrees.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made while one listing's fixes are read and taken apart at once"
)]
enum LatestFix {
    Unstated,
    At {
        at: Opt<UtcInstant>,
        value: Q,
        unit: UnitSpec,
        preliminary: Opt<bool>,
        agreed: bool,
    },
}

fn fix_at(at: &Opt<UtcInstant>, value: &Q, unit: &UnitSpec, preliminary: &Opt<bool>) -> LatestFix {
    LatestFix::At {
        at: at.clone(),
        value: value.clone(),
        unit: unit.clone(),
        preliminary: preliminary.clone(),
        agreed: true,
    }
}

fn latest_fix_with(
    so_far: LatestFix,
    at: &Opt<UtcInstant>,
    value: &Q,
    unit: &UnitSpec,
    preliminary: &Opt<bool>,
) -> LatestFix {
    match so_far {
        LatestFix::Unstated => fix_at(at, value, unit, preliminary),
        LatestFix::At {
            at: held,
            value: held_value,
            unit: held_unit,
            preliminary: held_preliminary,
            agreed,
        } => match placed(&held, at) {
            Placed::Later => fix_at(at, value, unit, preliminary),
            Placed::Earlier => LatestFix::At {
                at: held,
                value: held_value,
                unit: held_unit,
                preliminary: held_preliminary,
                agreed,
            },
            Placed::Same => {
                let same_value = held_value == *value;
                let same_unit = held_unit == *unit;
                let same_preliminary = held_preliminary == *preliminary;
                let same = both(same_value, both(same_unit, same_preliminary));
                LatestFix::At {
                    at: held,
                    value: held_value,
                    unit: held_unit,
                    preliminary: held_preliminary,
                    agreed: both(agreed, same),
                }
            }
        },
    }
}

/// What the final fixes found so far say, whatever their instants: none, one value in one unit, or
/// values that differ. A payout made final is one payout, so two final fixes of it that differ fix
/// nothing, though they are filed under two keys at two instants (Kalshi's market at its
/// `settlement_ts` and its settlement record at its `settled_time`).
enum FinalSaid {
    Unsaid,
    One { value: Q, unit: UnitSpec },
    Differ,
}

/// What the final fixes say, with one value held, where it is the same value in the same unit.
fn final_kept(value: Q, unit: UnitSpec, same: bool) -> FinalSaid {
    if same {
        FinalSaid::One { value, unit }
    } else {
        FinalSaid::Differ
    }
}

/// What the final fixes say so far, with one more fix, where it says it is not preliminary.
fn final_said_with(
    so_far: FinalSaid,
    value: &Q,
    unit: &UnitSpec,
    preliminary: &Opt<bool>,
) -> FinalSaid {
    let is_final = *preliminary == Opt::Some { value: false };
    if is_final {
        match so_far {
            FinalSaid::Unsaid => FinalSaid::One {
                value: value.clone(),
                unit: unit.clone(),
            },
            FinalSaid::One {
                value: held,
                unit: held_unit,
            } => {
                let same = both(held == *value, held_unit == *unit);
                final_kept(held, held_unit, same)
            }
            FinalSaid::Differ => FinalSaid::Differ,
        }
    } else {
        so_far
    }
}

/// The fixes of a listing's payout under a provision found so far: the latest, and what every
/// final one says.
struct Fixes {
    latest: LatestFix,
    finals: FinalSaid,
}

/// Whether a provision is the one a payout term names: its source of the registry named, and the
/// issuer's locator as named.
fn is_fixed_under(provision: &ProvisionId, under: &FixedUnder) -> bool {
    let of_source = under.source.is(provision.source.id().registry());
    let of_locator = under.locator.is(provision.locator.bytes());
    both(of_source, of_locator)
}

/// The fixes found so far, with one more exercise of a power, where it is a fix.
fn fix_entry_with(so_far: Fixes, at: &Opt<UtcInstant>, entry: &ExerciseEntry) -> Fixes {
    match entry {
        ExerciseEntry::Fix {
            value,
            unit,
            basis: _,
            preliminary,
            revises: _,
            result_label: _,
        } => Fixes {
            latest: latest_fix_with(so_far.latest, at, value, unit, preliminary),
            finals: final_said_with(so_far.finals, value, unit, preliminary),
        },
        ExerciseEntry::Convert { .. }
        | ExerciseEntry::Halt { .. }
        | ExerciseEntry::Bust { .. }
        | ExerciseEntry::Liquidate { .. }
        | ExerciseEntry::Amend { .. }
        | ExerciseEntry::Terminate { .. } => so_far,
    }
}

/// The fixes found so far, with one more entry of a power's log on the listing, where the power
/// writes it under the provision named.
fn fix_with(so_far: Fixes, occurrence: &Occurrence, under: &FixedUnder) -> Fixes {
    match &occurrence.written {
        Written::Power {
            agreement: _,
            provision,
            entry,
        } => {
            if is_fixed_under(provision, under) {
                fix_entry_with(so_far, &occurrence.key.at_utc, entry)
            } else {
                so_far
            }
        }
        Written::Publisher { .. }
        | Written::Venue { .. }
        | Written::Rail { .. }
        | Written::Keeper { .. }
        | Written::Issuer { .. }
        | Written::Parties { .. } => so_far,
    }
}

/// Whether a unit is an amount of this asset per contract counted, as an order's quantity counts
/// its contracts.
fn per_contract_of(unit: &UnitSpec, asset: &Code) -> bool {
    let of_asset = match unit.numerator() {
        Dimension::Asset { asset: named } => *named == asset_named(asset),
        Dimension::Nanoseconds | Dimension::Ratio | Dimension::Probability | Dimension::Count => {
            false
        }
    };
    let per_count = match unit.denominator() {
        Denominator::One => false,
        Denominator::Of { dimension } => match dimension {
            Dimension::Count => true,
            Dimension::Asset { asset: _ }
            | Dimension::Nanoseconds
            | Dimension::Ratio
            | Dimension::Probability => false,
        },
    };
    both(of_asset, per_count)
}

/// Whether the latest fix found says it is not preliminary, and every fix at its instant agrees.
fn latest_is_final(latest: &LatestFix) -> bool {
    match latest {
        LatestFix::Unstated => false,
        LatestFix::At {
            at: _,
            value: _,
            unit: _,
            preliminary,
            agreed,
        } => {
            let not_preliminary = *preliminary == Opt::Some { value: false };
            both(*agreed, not_preliminary)
        }
    }
}

/// The payout the fixes found make final: where the latest says it is not preliminary and every
/// fix at its instant agrees, every final fix says one value in one unit, no two statements under
/// one key of the logs disagree, and the unit is an amount of this asset per contract; the value
/// at its unit's scale. None otherwise: a fix still preliminary, or not said to be final, may yet
/// change, and final fixes that differ fix nothing.
fn final_value(fixes: Fixes, disagree: bool, asset: &Code) -> Opt<Q> {
    let latest_final = latest_is_final(&fixes.latest);
    match fixes.finals {
        FinalSaid::One { value, unit } => {
            let consistent = both(latest_final, !disagree);
            let per_contract = per_contract_of(&unit, asset);
            if both(consistent, per_contract) {
                Opt::Some {
                    value: unit.quantity(&value),
                }
            } else {
                Opt::None
            }
        }
        FinalSaid::Unsaid | FinalSaid::Differ => Opt::None,
    }
}

/// The prefix of the places of every log of a power on an agreement, whatever its provision.
fn powers_on(agreement: &Agreement) -> Vec<u8> {
    with_scoped(pushed(Vec::new(), 1), agreement.id())
}

/// A listing's payout as a power on it fixed it under the provision named, finally, in this asset
/// per contract (`final_value`).
fn final_fix(kept: &Map<Entered>, listing: &Agreement, under: &FixedUnder, asset: &Code) -> Opt<Q> {
    let logged = logged_in(
        kept,
        &powers_on(listing),
        Logged {
            entries: Vec::new(),
            records: Vec::new(),
            disagree: false,
        },
    );
    let mut found = Fixes {
        latest: LatestFix::Unstated,
        finals: FinalSaid::Unsaid,
    };
    let mut i: usize = 0;
    while i < logged.entries.len() {
        found = fix_with(found, &logged.entries[i], under);
        i += 1;
    }
    final_value(found, logged.disagree, asset)
}

/// What a debit holds once its filled quantity is paid this much a unit: the debit less the filled
/// quantity's payout; the debit where no payout is stated.
fn paid_against(per_unit: Opt<Q>, filled: &Q, debit: &Q) -> Q {
    match per_unit {
        Opt::None => debit.clone(),
        Opt::Some { value } => debit.sub(&filled.mul(&value)),
    }
}

/// What an ended order holds against the word: what its filled quantity can take, less what the
/// filled quantity is paid where the venue's power has fixed the listing's payout finally under the
/// provision the terms name for the order's side, in the asset of the pool it drew on per contract;
/// what its filled quantity can take otherwise, since until then a unit held may be paid nothing.
/// Below zero, it is cash the word has made, and it offsets what the word's other acts hold.
fn against_word(
    kept: &Map<Entered>,
    stated: &Terms,
    order: &OrderAsked,
    listing: &Agreement,
    on: &DrawnOn,
    filled: &Q,
    debit: &Q,
) -> Q {
    match stated.fixed_under(&order.protocol, order.side) {
        Opt::None => debit.clone(),
        Opt::Some { value: under } => match final_fix(kept, listing, &under, &on.asset) {
            Opt::None => debit.clone(),
            Opt::Some { value: fixed } => {
                let per_unit = stated.paid(&order.protocol, order.side, &fixed, &order.params);
                paid_against(per_unit, filled, debit)
            }
        },
    }
}

/// What an open act holds back now, by the venue's own statements of its order.
fn holds_of(entry: &Instructed, kept: &Map<Entered>, stated: &Terms) -> HeldBack {
    match entry.asks() {
        Opt::None => whole(entry.reserve()),
        Opt::Some { value: asked } => match order_asked(asked, stated, kept) {
            Opt::None => whole(entry.reserve()),
            Opt::Some { value: order } => match opened_by(asked) {
                Opt::None => whole(entry.reserve()),
                Opt::Some { value: opened } => {
                    match ended_of(kept, stated, &order.protocol, &opened) {
                        Opt::None => whole(entry.reserve()),
                        Opt::Some { value: ended } => ended_holds(
                            &order,
                            &ended,
                            entry.reserve(),
                            kept,
                            stated,
                            &opened.listing,
                        ),
                    }
                }
            },
        },
    }
}

/// What an act the log keeps holds back: what it holds now where it is open and of the account,
/// where an account is given; nothing otherwise.
fn held_by(
    entry: &Instructed,
    account: &Opt<Agreement>,
    kept: &Map<Entered>,
    stated: &Terms,
) -> HeldBack {
    let open = holds_reserve(entry.standing());
    let of_it = match account {
        Opt::None => true,
        Opt::Some { value } => asked_for(entry.asks(), value),
    };
    if both(open, of_it) {
        holds_of(entry, kept, stated)
    } else {
        nothing_held()
    }
}

/// What the open acts the log keeps hold back, of an account where one is given, after what was
/// summed so far. The log keeps every act whose effect is open, whichever run tied it, so the sum
/// is the tape's.
fn reserved_in(
    acts: &Map<Instructed>,
    account: &Opt<Agreement>,
    kept: &Map<Entered>,
    stated: &Terms,
    so_far: HeldBack,
) -> HeldBack {
    match acts {
        Map::Empty => so_far,
        Map::Node {
            key: _,
            value,
            height: _,
            lower,
            higher,
        } => {
            let below = reserved_in(lower, account, kept, stated, so_far);
            let with_this = added(below, held_by(value, account, kept, stated));
            reserved_in(higher, account, kept, stated, with_this)
        }
    }
}

/// What admission says of an act whose effect outlives its sending, under the funding law.
enum Admission {
    Admits { reserve: Q },
    Refuses { why: Refusal },
}

fn unshown(lacks: Lacks) -> Admission {
    Admission::Refuses {
        why: Refusal::Unshown { lacks },
    }
}

/// An act's order, as what it asks states it: its protocol, the side of its listing's book, its
/// account, its listing's terms in force, and its quantity, limit and least fill.
struct OrderAsked {
    protocol: Protocol,
    side: Side,
    account: Agreement,
    params: Vec<Param>,
    ordered: Ordered,
}

fn order_if(
    protocol: &Protocol,
    side: &Opt<Side>,
    account: &Opt<Agreement>,
    params: Vec<Param>,
    ordered: Opt<Ordered>,
) -> Opt<OrderAsked> {
    match side {
        Opt::None => Opt::None,
        Opt::Some { value: side } => match account {
            Opt::None => Opt::None,
            Opt::Some { value: account } => match ordered {
                Opt::None => Opt::None,
                Opt::Some { value: ordered } => Opt::Some {
                    value: OrderAsked {
                        protocol: protocol.clone(),
                        side: *side,
                        account: account.clone(),
                        params,
                        ordered,
                    },
                },
            },
        },
    }
}

/// The order an act asks for, where it states its side, its account, its listing, and the
/// quantity and limit its step's order statement names, with the least fill its protocol states
/// for the listing: under the listing's terms in force (`listing_params`).
fn order_asked(asked: &DeskEntry, stated: &Terms, kept: &Map<Entered>) -> Opt<OrderAsked> {
    match asked {
        DeskEntry::Requested {
            protocol,
            step,
            interest: _,
            account,
            listing,
            side,
            fields,
            terms: _,
        } => match listing {
            Opt::None => Opt::None,
            Opt::Some { value: listing } => {
                let params = listing_params(kept, stated, listing);
                let ordered = stated.order(protocol, step, fields, &params);
                order_if(protocol, side, account, params, ordered)
            }
        },
    }
}

/// Reserves with one more after them. Pushed onto a list it is given, since `vec!` with elements
/// reaches Aeneas through `MaybeUninit`, a type the model has no definition of.
fn reserves_with(so_far: Vec<Opt<Q>>, reserve: Opt<Q>) -> Vec<Opt<Q>> {
    let mut out = so_far;
    out.push(reserve);
    out
}

fn within_room(room: Q, debit: Q) -> Admission {
    if room.is_negative() {
        Admission::Refuses {
            why: Refusal::OverBound { by: room.neg() },
        }
    } else {
        Admission::Admits { reserve: debit }
    }
}

fn admitted_if(pool: Funded, room: Q, debit: Q) -> Admission {
    match pool {
        Funded::Unshown => unshown(Lacks::Base),
        Funded::Short { by } => Admission::Refuses {
            why: Refusal::Short { by },
        },
        Funded::Admits { left: _ } => within_room(room, debit),
    }
}

/// Admission of an act's worst debit: funded where its pool's attested buying power covers what
/// every open act on its account still holds against it and its own (`funding::funded`), and
/// within the word's bound where what every open act on the tape still holds against the bound,
/// with its own, is at most the most the word's acts may lose.
#[allow(
    clippy::too_many_arguments,
    reason = "the law reads the act's debit, its pool's base and account, the word, and what the \
              view keeps of the acts, the obligations and the terms; each is its own input"
)]
fn admission_within(
    debit: Q,
    base: Q,
    account: &Agreement,
    word: &Word,
    acts: &Map<Instructed>,
    kept: &Map<Entered>,
    stated: &Terms,
) -> Admission {
    let on_account = reserved_in(
        acts,
        &Opt::Some {
            value: account.clone(),
        },
        kept,
        stated,
        nothing_held(),
    );
    let reserves = reserves_with(
        Vec::new(),
        Opt::Some {
            value: on_account.funding,
        },
    );
    let pool = funded(
        &Opt::Some { value: base },
        &reserves,
        &Opt::Some {
            value: debit.clone(),
        },
    );
    let spent = reserved_in(acts, &Opt::None, kept, stated, nothing_held());
    let room = word.bound.loss.to_q().sub(&spent.bound).sub(&debit);
    admitted_if(pool, room, debit)
}

/// Admission of an order whose draw is on this buying power: the precision its account's balance
/// is held to, the order's worst debit, and the account's attested buying power, each where it is
/// shown.
fn admission_on(
    order: &OrderAsked,
    on: &DrawnOn,
    stated: &Terms,
    kept: &Map<Entered>,
    word: &Word,
    acts: &Map<Instructed>,
) -> Admission {
    match stated.balance_precision(&order.protocol, &asset_named(&on.asset)) {
        Opt::None => unshown(Lacks::Grid),
        Opt::Some { value: grid } => {
            let debit = order_debit(
                stated,
                &order.protocol,
                order.side,
                &order.ordered,
                &order.params,
                &grid,
            );
            match debit {
                Opt::None => unshown(Lacks::Debit),
                Opt::Some { value: debit } => match attested(kept, &order.account, on) {
                    Opt::None => unshown(Lacks::Base),
                    Opt::Some { value: base } => admission_within(
                        debit,
                        base.value,
                        &order.account,
                        word,
                        acts,
                        kept,
                        stated,
                    ),
                },
            }
        }
    }
}

/// Admission of an order under a word: what its side's opening draw is on, in the asset of the
/// word's bound.
fn admission_of(
    order: &OrderAsked,
    stated: &Terms,
    kept: &Map<Entered>,
    word: &Word,
    acts: &Map<Instructed>,
) -> Admission {
    match stated.drawn_on(&order.protocol, order.side, true) {
        Opt::None => unshown(Lacks::Debit),
        Opt::Some { value: on } => {
            let same_asset = on.asset == word.bound.asset;
            if same_asset {
                admission_on(order, &on, stated, kept, word, acts)
            } else {
                unshown(Lacks::Asset)
            }
        }
    }
}

/// The funding law, of what an act asks: under the word its run acts under, its order.
fn funded_admission(
    asked: &DeskEntry,
    stated: &Terms,
    kept: &Map<Entered>,
    word: &Opt<Word>,
    acts: &Map<Instructed>,
) -> Admission {
    match word {
        Opt::None => unshown(Lacks::Word),
        Opt::Some { value } => match order_asked(asked, stated, kept) {
            Opt::None => unshown(Lacks::Order),
            Opt::Some { value: order } => admission_of(&order, stated, kept, value, acts),
        },
    }
}

/// How the fold judged an instruction, with what the act's log keeps of it: where it stands,
/// whether its effect outlives its sending, and its reserve.
struct Decided {
    standing: Standing,
    judged: Judged,
    lasting: bool,
    reserve: Opt<Q>,
}

fn refused(lasting: bool, why: Refusal) -> Decided {
    Decided {
        standing: Standing::Refused,
        judged: Judged::Refused { why },
        lasting,
        reserve: Opt::None,
    }
}

fn admitted_with(lasting: bool, reserve: Opt<Q>) -> Decided {
    Decided {
        standing: Standing::Admitted,
        judged: Judged::Admitted,
        lasting,
        reserve,
    }
}

/// An act that only informs: admitted where its claim's law holds of what it asks.
fn informing(
    request: &DeskEntry,
    claim: &Claim,
    terms_in_force: &Terms,
    credentialed: bool,
) -> Decided {
    if admits(request, claim, terms_in_force, credentialed) {
        admitted_with(false, Opt::None)
    } else {
        refused(false, Refusal::Unlawful)
    }
}

/// An act whose effect outlives its sending, which follows the head: admitted under the funding
/// law where it holds, with its worst debit reserved. The law of information holds of no such act.
fn funded_decided(
    request: &DeskEntry,
    claim: &Claim,
    terms_in_force: &Terms,
    kept: &Map<Entered>,
    word: &Opt<Word>,
    acts: &Map<Instructed>,
) -> Decided {
    match claim {
        Claim::Informs => refused(true, Refusal::Unlawful),
        Claim::Funded => match funded_admission(request, terms_in_force, kept, word, acts) {
            Admission::Admits { reserve } => admitted_with(true, Opt::Some { value: reserve }),
            Admission::Refuses { why } => refused(true, why),
        },
    }
}

/// How an instruction is judged from what its act asks: refused where no row reads it; an act that
/// only informs by the law of information; an act whose effect outlives its sending first by the
/// chain, then by the funding law.
#[allow(
    clippy::too_many_arguments,
    reason = "the law reads the act, its claim and place in the chain, and what the view keeps of \
              the terms, the obligations, the word and the acts; each is its own input"
)]
fn decided_on(
    asked: &Option<DeskEntry>,
    claim: &Claim,
    follows: &Opt<Digest>,
    head: &Opt<Digest>,
    terms_in_force: &Terms,
    kept: &Map<Entered>,
    word: &Opt<Word>,
    acts: &Map<Instructed>,
    credentialed: bool,
) -> Decided {
    match asked {
        None => refused(true, Refusal::Unlawful),
        Some(request) => {
            let lasting = lasts(request, terms_in_force);
            let follows_head = *follows == *head;
            if !lasting {
                informing(request, claim, terms_in_force, credentialed)
            } else if !follows_head {
                refused(true, Refusal::Fork { head: head.clone() })
            } else {
                funded_decided(request, claim, terms_in_force, kept, word, acts)
            }
        }
    }
}

fn is_admitted(judged: &Judged) -> bool {
    match judged {
        Judged::Admitted => true,
        Judged::Refused { why: _ } | Judged::Unmeetable | Judged::Again => false,
    }
}

/// Whether the log keeps an act whose effect outlives its sending under this identity.
fn lasting_kept(acts: &Map<Instructed>, instruction: &Digest) -> bool {
    match get(acts, &key_of(instruction)) {
        Some(entry) => entry.lasting(),
        None => false,
    }
}

fn head_if(head: Opt<Digest>, instruction: &Digest, moves: bool) -> Opt<Digest> {
    if moves {
        Opt::Some {
            value: instruction.clone(),
        }
    } else {
        head
    }
}

/// The head, or where the chain has none yet, the statement that roots it.
fn rooted(head: Opt<Digest>, identity: &Opt<Digest>) -> Opt<Digest> {
    match head {
        Opt::None => identity.clone(),
        Opt::Some { value } => Opt::Some { value },
    }
}

/// The head of the desk's chain of lasting acts after what a record gave: an admitted instruction
/// whose act outlives its sending is the new head; the first statement of a word, on a tape whose
/// chain has no head yet, roots it; nothing else moves it.
fn head_after(
    head: Opt<Digest>,
    gave: &Gave,
    acts: &Map<Instructed>,
    identity: &Opt<Digest>,
) -> Opt<Digest> {
    match gave {
        Gave::Instructed {
            instruction,
            judged,
        } => {
            let admitted = is_admitted(judged);
            let lasting = lasting_kept(acts, instruction);
            head_if(head, instruction, both(admitted, lasting))
        }
        Gave::Word { word: _ } => rooted(head, identity),
        Gave::World { held: _ }
        | Gave::Tied { tie: _, verdict: _ }
        | Gave::Attempted {
            attempt: _,
            used: _,
            asks: _,
        }
        | Gave::Withheld {
            withhold: _,
            used: _,
        }
        | Gave::Holding { holding: _ }
        | Gave::Opening { opening: _ }
        | Gave::Owed { owed: _ } => head,
    }
}

/// An instruction judged at its record, which was read on this clock: by what its act's frame
/// asks, as the row of what the desk sends on its flow reads it, under the terms in force; and, for
/// an act whose effect outlives its sending, by the chain and the funding law over what the view
/// keeps (`decided_on`).
#[allow(
    clippy::too_many_arguments,
    reason = "the fold hands the judgment its acts, its clocks and the record, and what the view \
              keeps that the law reads; each is its own input"
)]
fn judged_instruction(
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    instruction: Instruction,
    identity: Digest,
    clock: &BootClock,
    descriptions: &Descriptions,
    terms_in_force: &Terms,
    kept: &Map<Entered>,
    word: &Opt<Word>,
    head: &Opt<Digest>,
) -> Judging {
    let key = key_of(&identity);
    let held = is_held(&acts, &key);
    if held {
        return Judging {
            acts,
            clocks,
            gave: Gave::Instructed {
                instruction: identity,
                judged: Judged::Again,
            },
        };
    }
    let on_its_clock = instruction.deadline.clock == *clock;
    let over = over_in(&clocks, &instruction.deadline);
    if either(!on_its_clock, over) {
        return Judging {
            acts,
            clocks,
            gave: Gave::Instructed {
                instruction: identity,
                judged: Judged::Unmeetable,
            },
        };
    }
    let Instruction {
        follows,
        act,
        claim,
        deadline,
    } = instruction;
    let sent_on = Flow::Sent {
        origin: act.origin.clone(),
        channel: act.channel.clone(),
    };
    let asked = asks(descriptions, &sent_on, &act.credential, &act.frame);
    let decided = decided_on(
        &asked,
        &claim,
        &follows,
        head,
        terms_in_force,
        kept,
        word,
        &acts,
        matches!(act.credential, Opt::Some { .. }),
    );
    let what_it_asks = match asked {
        Some(request) => Opt::Some { value: request },
        None => Opt::None,
    };
    let clocks = with_due(clocks, &deadline, &identity);
    let Decided {
        standing,
        judged,
        lasting,
        reserve,
    } = decided;
    Judging {
        acts: put(
            acts,
            key,
            Instructed::of(act, what_it_asks, deadline, standing, lasting, reserve),
        ),
        clocks,
        gave: Gave::Instructed {
            instruction: identity,
            judged,
        },
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the judgment of an instruction reads what the view keeps beside the record; each is \
              its own input"
)]
fn instructed(
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    arrived: &Arrived,
    descriptions: &Descriptions,
    terms_in_force: &Terms,
    kept: &Map<Entered>,
    word: &Opt<Word>,
    head: &Opt<Digest>,
) -> Judging {
    match heard_instruction(arrived) {
        HeardInstruction::Nothing { of } => Judging {
            acts,
            clocks,
            gave: Gave::Owed {
                owed: owing(arrived, of),
            },
        },
        HeardInstruction::Instruction {
            instruction,
            identity,
        } => judged_instruction(
            acts,
            clocks,
            instruction,
            identity,
            &arrived.writer().clock,
            descriptions,
            terms_in_force,
            kept,
            word,
            head,
        ),
    }
}

/// A tie judged at its place, where the record was written by this run at this reading of its
/// clock. Either way the act is bound to that run and to the tie's key.
fn tied(
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    tie: Tie,
    writer: &Writer,
    reading: &Mag,
    place: &Mag,
) -> Judging {
    let key = key_of(&tie.instruction);
    let awaiting = stands_as(&acts, &key, Standing::Admitted);
    if !awaiting {
        return Judging {
            acts,
            clocks,
            gave: Gave::Tied {
                tie,
                verdict: Verdict::NotAwaited,
            },
        };
    }
    let bound = TiedBy {
        run: writer.run.clone(),
        key: tie.key.clone(),
        at: place.clone(),
        reading: reading.clone(),
    };
    let Taken { rest, value } = take(acts, &key);
    match value {
        Some(entry) => {
            let in_time = within(entry.deadline(), &writer.clock, reading);
            if in_time {
                let deadline = entry.deadline().clone();
                Judging {
                    acts: put(rest, key, entry.tied_so(Standing::Eligible, bound)),
                    clocks,
                    gave: Gave::Tied {
                        tie,
                        verdict: Verdict::Eligible { deadline },
                    },
                }
            } else {
                Judging {
                    acts: put(rest, key, entry.tied_so(Standing::Spent, bound)),
                    clocks,
                    gave: Gave::Tied {
                        tie,
                        verdict: Verdict::Late,
                    },
                }
            }
        }
        None => Judging {
            acts: rest,
            clocks,
            gave: Gave::Tied {
                tie,
                verdict: Verdict::NotAwaited,
            },
        },
    }
}

/// Whether a reading is at or after the reading of the tie that bound an act, where a tie bound
/// it: the tie was durable before the right existed, and the right existed before the reading its
/// use was judged at.
fn read_after_its_tie(tied: &Opt<TiedBy>, reading: &Mag) -> bool {
    match tied {
        Opt::Some { value } => !mag_under(reading, &value.reading),
        Opt::None => false,
    }
}

/// An attempt judged at its place, where the record was written by this run. Only the run that
/// tied the act holds the right it uses. The use leaves open an act whose effect outlives its
/// sending, and settles one whose effect does not, which then goes where its deadline is over
/// already.
fn attempted(
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    attempt: Attempt,
    writer: &Writer,
    scope: &Scope,
    at: &Mag,
) -> Judging {
    let key = key_of(&attempt.instruction);
    let right = holds_right(&acts, &key, &writer.run);
    if !right {
        let asked = asked_of(&acts, &key);
        return Judging {
            acts,
            clocks,
            gave: Gave::Attempted {
                attempt,
                used: Used::NoRight,
                asks: asked,
            },
        };
    }
    let Taken { rest, value } = take(acts, &key);
    match value {
        Some(entry) => {
            let on_time = within(entry.deadline(), &writer.clock, &attempt.before);
            let after_its_tie = read_after_its_tie(entry.tied(), &attempt.before);
            let in_its_scope = carries(scope, entry.act(), entry.lasting());
            let permitted = both(both(on_time, after_its_tie), in_its_scope);
            let used = if permitted {
                Used::Permitted
            } else {
                Used::NotPermitted
            };
            let asked = entry.asks().clone();
            let lasting = entry.lasting();
            let standing = if lasting {
                Standing::Attempted
            } else {
                Standing::Settled
            };
            let over = over_in(&clocks, entry.deadline());
            let wrote = match &attempt.returned {
                Returned::Whole { after: _ } => Wrote::Whole {
                    stream: attempt.stream.clone(),
                    at: at.clone(),
                },
                Returned::Failed { reason: _ } => Wrote::Failed { at: at.clone() },
            };
            let kept = if both(over, !lasting) {
                rest
            } else {
                put(rest, key, entry.wrote_so(standing, wrote))
            };
            Judging {
                acts: kept,
                clocks,
                gave: Gave::Attempted {
                    attempt,
                    used,
                    asks: asked,
                },
            }
        }
        None => Judging {
            acts: rest,
            clocks,
            gave: Gave::Attempted {
                attempt,
                used: Used::NoRight,
                asks: Opt::None,
            },
        },
    }
}

/// Whether a withhold is the use the right permits: one as late is, where its reading was past
/// the deadline; one for the transport is, since the right was not judged at a reading; and one
/// for the run's scope is, where the run has not stated that it carries the act's origin under
/// the credential the act names, or that it opens the connection the act names, or, for an act
/// whose effect outlives its sending, that it was started on a word naming that holding.
fn withhold_used(why: &Why, deadline: &Deadline, clock: &BootClock, carried: bool) -> Used {
    match why {
        Why::Late { before } => {
            if within(deadline, clock, before) {
                Used::NotPermitted
            } else {
                Used::Permitted
            }
        }
        Why::Unready { reason: _ } => Used::Permitted,
        Why::OutOfScope => {
            if carried {
                Used::NotPermitted
            } else {
                Used::Permitted
            }
        }
    }
}

/// A withhold judged at its place, where the record was written by this run. Only the run that
/// tied the act holds the right it uses: another run's statement that nothing was sent is no
/// evidence of what became of the tying run's write. A withheld act's effect is closed, so where
/// its deadline is over already no law reads it, and it goes.
fn withheld(
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    withhold: Withhold,
    writer: &Writer,
    scope: &Scope,
) -> Judging {
    let key = key_of(&withhold.instruction);
    let right = holds_right(&acts, &key, &writer.run);
    if !right {
        return Judging {
            acts,
            clocks,
            gave: Gave::Withheld {
                withhold,
                used: Used::NoRight,
            },
        };
    }
    let Taken { rest, value } = take(acts, &key);
    match value {
        Some(entry) => {
            let carried = carries(scope, entry.act(), entry.lasting());
            let used = withhold_used(&withhold.why, entry.deadline(), &writer.clock, carried);
            let over = over_in(&clocks, entry.deadline());
            let kept = if over {
                rest
            } else {
                put(rest, key, entry.standing_so(Standing::Withheld))
            };
            Judging {
                acts: kept,
                clocks,
                gave: Gave::Withheld { withhold, used },
            }
        }
        None => Judging {
            acts: rest,
            clocks,
            gave: Gave::Withheld {
                withhold,
                used: Used::NoRight,
            },
        },
    }
}

/// What a record on the custodian's channel says: a statement, or nothing, with the
/// description its frame was read against.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and folded at once"
)]
enum HeardCustody {
    Statement { custody: Custody },
    Nothing { of: Reading },
}

fn heard_custody(arrived: &Arrived) -> HeardCustody {
    match arrived.frame() {
        Projected::NotOfItsGrammar => HeardCustody::Nothing { of: Reading::Codec },
        Projected::Tree { root } => match custody_from(root) {
            Some(custody) => HeardCustody::Statement { custody },
            None => HeardCustody::Nothing {
                of: Reading::Statement,
            },
        },
    }
}

fn custodied(
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    scope: &Scope,
    arrived: &Arrived,
) -> Judging {
    match heard_custody(arrived) {
        HeardCustody::Nothing { of } => Judging {
            acts,
            clocks,
            gave: Gave::Owed {
                owed: owing(arrived, of),
            },
        },
        HeardCustody::Statement { custody } => match custody {
            Custody::Tie { tie } => tied(
                acts,
                clocks,
                tie,
                arrived.writer(),
                &arrived.stamp().monotonic_ns,
                arrived.position(),
            ),
            Custody::Attempt { attempt } => attempted(
                acts,
                clocks,
                attempt,
                arrived.writer(),
                scope,
                arrived.position(),
            ),
            Custody::Withhold { withhold } => {
                withheld(acts, clocks, withhold, arrived.writer(), scope)
            }
            Custody::Holding { holding } => Judging {
                acts,
                clocks,
                gave: Gave::Holding { holding },
            },
            Custody::Opening { opening } => Judging {
                acts,
                clocks,
                gave: Gave::Opening { opening },
            },
            Custody::Word { word } => Judging {
                acts,
                clocks,
                gave: Gave::Word { word },
            },
        },
    }
}

/// What the desk keeps at a cut.
pub struct View {
    descriptions: Descriptions,
    known: Writers,
    terms_in_force: Terms,
    own: Opt<Own>,
    next: Mag,
    kept: Map<Entered>,
    books: Books,
    /// Every page of a paged list, as its reply read as described states it, in the order the
    /// replies were taken: the chains a list's Coverage is derived from.
    pages: Vec<Page>,
}

/// A traversal of a publisher's selected list to its stated end. The records say which pages
/// arrived. The publisher's consistency guarantees determine what point in time they describe.
#[derive(Clone, PartialEq, Eq)]
pub struct Coverage {
    pub scope: PageSelection,
    pub first: Mag,
    pub at: Mag,
    pub records: Vec<Mag>,
    party: Party,
}

/// The pages, with one more where a record gave one.
fn filed(pages: Vec<Page>, page: Option<Page>) -> Vec<Page> {
    let mut out = pages;
    if let Some(page) = page {
        out.push(page);
    }
    out
}

/// A traversal in hand and the cursor or offset its latest page supplies.
#[derive(Clone, PartialEq, Eq)]
struct InHand {
    records: Vec<Mag>,
    party: Party,
    next: Opt<Text>,
}

struct Chained {
    chain: Option<InHand>,
    found: Option<Coverage>,
}

/// Follow one list from its first page to each stated continuation, retaining the most recent
/// completed traversal even where the next one has begun.
fn chained(pages: &[Page], scope: &PageSelection) -> Chained {
    let mut traversal = Chained {
        chain: None,
        found: None,
    };
    let mut at = 0;
    while at < pages.len() {
        traversal = with_page(traversal, &pages[at], scope);
        at += 1;
    }
    traversal
}

fn with_page(traversal: Chained, page: &Page, scope: &PageSelection) -> Chained {
    if page.scope != *scope {
        return traversal;
    }
    let Chained { chain, found } = traversal;
    let mut hand = if page.first {
        InHand {
            records: Vec::new(),
            party: page.party.clone(),
            next: Opt::None,
        }
    } else if let Some(hand) = chain {
        hand
    } else {
        return Chained { chain: None, found };
    };
    let continues = both(
        hand.party == page.party,
        both(
            matches!(page.asked, Opt::Some { .. }),
            page.asked == hand.next,
        ),
    );
    if !either(page.first, continues) {
        return Chained {
            chain: Some(hand),
            found,
        };
    }
    hand.records.push(page.at.clone());
    if page.ended {
        Chained {
            chain: None,
            found: Some(Coverage {
                scope: scope.clone(),
                first: hand.records[0].clone(),
                at: page.at.clone(),
                records: hand.records,
                party: hand.party,
            }),
        }
    } else {
        hand.next = page.returned.clone();
        Chained {
            chain: Some(hand),
            found,
        }
    }
}

/// For the visited keys, retain the reader's first obligation or the distinct entries resolved so far.
enum PageEntries {
    Reading {
        seen: Map<bool>,
        entries: Vec<Occurrence>,
    },
    Disputed {
        key: EntryKey,
    },
    Missing,
}

fn read_page_entry(
    reading: PageEntries,
    kept: &Map<Entered>,
    place: &[u8],
    prefix: &[u8],
    through: &Opt<UtcInstant>,
) -> PageEntries {
    let PageEntries::Reading {
        mut seen,
        mut entries,
    } = reading
    else {
        return reading;
    };
    if matches!(lies(place, prefix), Lies::Among) && get(&seen, place).is_none() {
        seen = put(seen, place.to_vec(), true);
        match get(kept, place) {
            Some(Entered::One { entry, .. }) => {
                if at_most(&entry.key, through) {
                    entries.push(entry.clone());
                }
            }
            Some(Entered::Two { key, .. }) => {
                if at_most(key, through) {
                    return PageEntries::Disputed { key: key.clone() };
                }
            }
            None => return PageEntries::Missing,
        }
    }
    PageEntries::Reading { seen, entries }
}

fn read_page(
    mut reading: PageEntries,
    kept: &Map<Entered>,
    page: &Page,
    prefix: &[u8],
    through: &Opt<UtcInstant>,
) -> PageEntries {
    let mut at = 0;
    while at < page.places.len() {
        reading = read_page_entry(reading, kept, &page.places[at], prefix, through);
        at += 1;
    }
    reading
}

/// What came of an act, as the fold's own facts say it: the fact it asked obtained, at the record
/// of the answer that gave it; its request refused, by its answer's status, which is about the
/// request alone (what the venue changed, or did not, only its own statements say); or lapsed
/// without its fact.
#[derive(Clone, PartialEq, Eq)]
pub enum Outcome {
    Obtained { record: Mag },
    Refused { record: Mag, status: Mag },
    Lapsed { lapse: Lapse },
}

/// How an act lapsed without its fact: its answer gave none (a status that has the request asked
/// again, or a success whose reply does not hold the page its request asked), with the wait it
/// states; the stream its write went on ended before an answer; its right was used without a
/// write; or its write failed.
#[derive(Clone, PartialEq, Eq)]
pub enum Lapse {
    Answered { answered: Answered },
    StreamEnded { record: Mag },
    Withheld,
    WriteFailed { record: Mag },
}

/// What an object holds under a key, once: none where it is no object, holds the key nowhere, or
/// holds it twice.
fn member_named<'a>(node: &'a Node, key: &[u8]) -> Option<&'a Node> {
    match node {
        Node::Object { members } => match held_under(members, key) {
            Holds::Once { value } => Some(value),
            Holds::Never | Holds::Twice => None,
        },
        Node::Array { items: _ }
        | Node::Text { bytes: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => None,
    }
}

/// The natural number decimal digits write, from `from` on: none where a byte is no digit.
fn digits_from(bytes: &[u8], from: usize, so_far: Mag) -> Option<Mag> {
    if from < bytes.len() {
        let byte = bytes[from];
        let at_least_zero = byte >= 48;
        let at_most_nine = byte <= 57;
        if both(at_least_zero, at_most_nine) {
            let next = so_far
                .mul(&Mag::from_u64(10))
                .add(&Mag::from_u64(u64::from(byte - 48)));
            digits_from(bytes, from + 1, next)
        } else {
            None
        }
    } else {
        Some(so_far)
    }
}

/// The natural number a run of one or more decimal digits writes.
fn natural_of(bytes: &[u8]) -> Option<Mag> {
    if bytes.is_empty() {
        None
    } else {
        digits_from(bytes, 0, Mag::zero())
    }
}

/// The natural number a member of an object writes in decimal digits, as a number or a text.
fn number_under(members: &[Member], key: &[u8]) -> Option<Mag> {
    match held_under(members, key) {
        Holds::Once { value } => match value {
            Node::Number { bytes } | Node::Text { bytes } => natural_of(bytes.bytes()),
            Node::Object { members: _ } | Node::Array { items: _ } | Node::Flag { value: _ } => {
                None
            }
            Node::Null => None,
        },
        Holds::Never | Holds::Twice => None,
    }
}

/// The first instant of a year, in nanoseconds from the epoch.
fn new_year(year: &Mag) -> Option<Int> {
    civil(
        &Date {
            year: year.clone(),
            month: Mag::one(),
            day: Mag::one(),
        },
        &Time::StartOfDay,
        &Offset::Universal,
    )
}

/// The year a reading of the UTC scale falls in, counting on from a year at or before it.
fn year_from(at: &Int, year: Mag) -> Option<Mag> {
    let next = year.add(&Mag::one());
    match new_year(&next) {
        Some(start) => match start.compare(at) {
            Cmp::Less | Cmp::Equal => year_from(at, next),
            Cmp::Greater => Some(year),
        },
        None => None,
    }
}

/// The year a reading of a wall clock on the UTC scale falls in, nanoseconds from the epoch:
/// counted on from the year its nanoseconds reach at 366 days a year, which is never after it.
fn year_of(wall_ns: &Mag) -> Option<Mag> {
    match PosMag::from_u64(366 * 86_400 * 1_000_000_000) {
        Some(longest_year) => {
            let since = wall_ns.div_rem(&longest_year).quot;
            year_from(
                &Int::of(Sign::Pos, wall_ns.clone()),
                since.add(&Mag::from_u64(1970)),
            )
        }
        None => None,
    }
}

/// The year a two-digit year names, as RFC 9110 section 5.6.7 has a recipient read it in the
/// year `now`: the year of `now`'s century with those last two digits, or the one a century
/// before it where that would be more than fifty years in the future.
fn year_of_two_digits(two_digits: &Mag, now: &Mag) -> Option<Mag> {
    match PosMag::from_u64(100) {
        Some(century) => {
            let named = now
                .div_rem(&century)
                .quot
                .mul(&Mag::from_u64(100))
                .add(two_digits);
            match named.minus(now) {
                Some(ahead) => match ahead.compare(&Mag::from_u64(50)) {
                    Cmp::Greater => named.minus(&Mag::from_u64(100)),
                    Cmp::Less | Cmp::Equal => Some(named),
                },
                None => Some(named),
            }
        }
        None => None,
    }
}

/// The year an HTTP-date's fields name: four digits, or two read in the year of `written`.
fn year_named(members: &[Member], written: &Mag) -> Option<Mag> {
    match number_under(members, b"year") {
        Some(year) => Some(year),
        None => match number_under(members, b"twoDigitYear") {
            Some(two_digits) => match year_of(written) {
                Some(now) => year_of_two_digits(&two_digits, &now),
                None => None,
            },
            None => None,
        },
    }
}

/// The numbers of a date and a time of day a codec sliced.
struct Fields {
    year: Mag,
    month: Mag,
    day: Mag,
    hour: Mag,
    minute: Mag,
    second: Mag,
}

/// The numbers an HTTP-date's fields hold, where each is there.
fn fields_of(members: &[Member], written: &Mag) -> Option<Fields> {
    let year = match year_named(members, written) {
        Some(year) => year,
        None => return None,
    };
    let month = match number_under(members, b"month") {
        Some(month) => month,
        None => return None,
    };
    let day = match number_under(members, b"day") {
        Some(day) => day,
        None => return None,
    };
    let hour = match number_under(members, b"hour") {
        Some(hour) => hour,
        None => return None,
    };
    let minute = match number_under(members, b"minute") {
        Some(minute) => minute,
        None => return None,
    };
    match number_under(members, b"second") {
        Some(second) => Some(Fields {
            year,
            month,
            day,
            hour,
            minute,
            second,
        }),
        None => None,
    }
}

/// The instant an HTTP-date names, as a codec sliced it into fields, on the replying origin's
/// clock to the whole second: a four-digit year, or a two-digit one read in the year the record
/// was written (RFC 9110 section 5.6.7); a month, a day, an hour, a minute and a second, of
/// universal time.
fn instant_of_date(members: &[Member], origin: &Text, written: &Mag) -> Option<UtcInstant> {
    let Fields {
        year,
        month,
        day,
        hour,
        minute,
        second,
    } = match fields_of(members, written) {
        Some(fields) => fields,
        None => return None,
    };
    let read = civil(
        &Date { year, month, day },
        &Time::At {
            time: TimeOfDay {
                hour,
                minute,
                second: Q::from_ratio(Sign::Pos, second, PosMag::one()),
            },
        },
        &Offset::Universal,
    );
    match read {
        Some(ns) => match PosMag::from_u64(1_000_000_000) {
            Some(second_ns) => Some(UtcInstant::on(
                Clock::of(Scoped::of(b"clock", origin.bytes())),
                ns,
                Precision::of(second_ns),
            )),
            None => None,
        },
        None => None,
    }
}

/// The wait a reply's Retry-After states (RFC 9110 section 10.2.3): none where it has none; a
/// delay where it is delay-seconds; an instant where a codec sliced an HTTP-date from it; and a
/// wait that cannot be read where it is in neither form, or held twice.
fn wait_of(field: Option<&Node>, origin: &Text, written: &Mag) -> Wait {
    match field {
        None => Wait::Unstated,
        Some(Node::Text { bytes }) => match natural_of(bytes.bytes()) {
            Some(seconds) => Wait::Delay { seconds },
            None => Wait::Unread,
        },
        Some(Node::Object { members }) => match instant_of_date(members, origin, written) {
            Some(instant) => Wait::Until { instant },
            None => Wait::Unread,
        },
        Some(
            Node::Array { items: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null,
        ) => Wait::Unread,
    }
}

/// The origin a flow is of: its channel, for the desk's own.
fn origin_of(flow: &Flow) -> Text {
    match flow {
        Flow::Received { origin, channel: _ } | Flow::Sent { origin, channel: _ } => origin.clone(),
        Flow::Stated { channel } => channel.clone(),
    }
}

/// The HTTP status a member holds: a number of decimal digits.
fn status_held(held: Option<&Node>) -> Option<Mag> {
    match held {
        Some(Node::Number { bytes }) => natural_of(bytes.bytes()),
        Some(
            Node::Object { members: _ }
            | Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null,
        )
        | None => None,
    }
}

/// The Retry-After field an exchange's headers hold, where they hold one.
fn retry_after(root: &Node) -> Option<&Node> {
    match member_named(root, b"headers") {
        Some(headers) => member_named(headers, b"retry-after"),
        None => None,
    }
}

/// The answer of a status, with the wait the exchange's Retry-After states.
fn answered_with(status: Mag, root: &Node, arrived: &Arrived) -> Answered {
    Answered {
        status,
        wait: wait_of(
            retry_after(root),
            &origin_of(arrived.flow()),
            &arrived.stamp().wall_ns,
        ),
        record: arrived.position().clone(),
    }
}

/// The answer a reply's exchange states: its HTTP status, and the wait its Retry-After states;
/// none where the frame holds no status.
fn answer_of(root: &Node, arrived: &Arrived) -> Option<Answered> {
    match status_held(member_named(root, b"status")) {
        Some(status) => Some(answered_with(status, root, arrived)),
        None => None,
    }
}

/// The record of the use of an act written whole on a stream, where nothing has come back to it.
fn awaiting_at(entry: &Instructed, stream: &Mag) -> Option<Mag> {
    match entry.answer() {
        Came::Awaited => match entry.wrote() {
            Opt::Some { value } => match value {
                Wrote::Whole {
                    stream: written_on,
                    at,
                } => {
                    if *written_on == *stream {
                        Some(at.clone())
                    } else {
                        None
                    }
                }
                Wrote::Failed { at: _ } => None,
            },
            Opt::None => None,
        },
        Came::Given { answered: _ } | Came::StreamEnded { record: _ } => None,
    }
}

/// An act written on a stream, nothing having come back to it: its key and the record of its use.
struct Earliest {
    key: Vec<u8>,
    at: Mag,
}

/// Of an act used at `at` and the earliest so far, the earlier.
fn keep_earlier(key: &[u8], at: Mag, held: Earliest) -> Earliest {
    if mag_under(&at, &held.at) {
        Earliest {
            key: key.to_vec(),
            at,
        }
    } else {
        held
    }
}

/// Of an act used at `at` and the earliest so far, where there is one, the earlier.
fn earlier_of(key: &[u8], at: Mag, best: Opt<Earliest>) -> Opt<Earliest> {
    match best {
        Opt::Some { value } => Opt::Some {
            value: keep_earlier(key, at, value),
        },
        Opt::None => Opt::Some {
            value: Earliest {
                key: key.to_vec(),
                at,
            },
        },
    }
}

/// The earliest so far, with an act where it was written on the stream and nothing has come back
/// to it.
fn with_earliest(
    key: &[u8],
    entry: &Instructed,
    stream: &Mag,
    best: Opt<Earliest>,
) -> Opt<Earliest> {
    match awaiting_at(entry, stream) {
        Some(at) => earlier_of(key, at, best),
        None => best,
    }
}

/// The act written on a stream earliest, of those nothing has come back to: its key and the
/// record of its use.
fn earliest_awaiting(acts: &Map<Instructed>, stream: &Mag, best: Opt<Earliest>) -> Opt<Earliest> {
    match acts {
        Map::Empty => best,
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => {
            let best = earliest_awaiting(lower, stream, best);
            let best = with_earliest(key, value, stream, best);
            earliest_awaiting(higher, stream, best)
        }
    }
}

/// The acts with the answer a frame gives: a frame of a flow whose frames answer requests, which
/// states an HTTP status, answers the act written earliest on its stream of those nothing has
/// come back to, since a connection carries one exchange at a time.
fn answered_on(
    acts: Map<Instructed>,
    descriptions: &Descriptions,
    arrived: &Arrived,
) -> Map<Instructed> {
    if !descriptions.answers(arrived.flow()) {
        return acts;
    }
    let stream = match arrived.stream() {
        Opt::Some { value } => value.clone(),
        Opt::None => return acts,
    };
    let answered = match arrived.frame() {
        Projected::Tree { root } => answer_of(root, arrived),
        Projected::NotOfItsGrammar => None,
    };
    match answered {
        Some(answered) => match earliest_awaiting(&acts, &stream, Opt::None) {
            Opt::Some { value } => {
                let key = value.key;
                let Taken { rest, value } = take(acts, &key);
                match value {
                    Some(entry) => put(rest, key, entry.answered_so(Came::Given { answered })),
                    None => rest,
                }
            }
            Opt::None => acts,
        },
        None => acts,
    }
}

/// Whether what a record ends ends the stream an act was written on, nothing having come back to
/// it: its stream, or every stream of the run that tied it.
fn ends_its_write(entry: &Instructed, ends: &Ends) -> bool {
    match ends {
        Ends::Nothing => false,
        Ends::Stream { stream } => awaiting_at(entry, stream).is_some(),
        Ends::Run { run } => {
            let awaiting = match entry.answer() {
                Came::Awaited => match entry.wrote() {
                    Opt::Some { value } => match value {
                        Wrote::Whole { stream: _, at: _ } => true,
                        Wrote::Failed { at: _ } => false,
                    },
                    Opt::None => false,
                },
                Came::Given { answered: _ } | Came::StreamEnded { record: _ } => false,
            };
            let of_the_run = match entry.tied() {
                Opt::Some { value } => value.run == *run,
                Opt::None => false,
            };
            both(awaiting, of_the_run)
        }
    }
}

/// The keys so far, with one more where `ends`.
fn with_key_where(so_far: Vec<Vec<u8>>, key: &[u8], ends: bool) -> Vec<Vec<u8>> {
    if ends {
        let mut out = so_far;
        out.push(key.to_vec());
        out
    } else {
        so_far
    }
}

/// The keys of the acts whose write's stream a record ends, nothing having come back to them.
fn ended_keys(acts: &Map<Instructed>, ends: &Ends, so_far: Vec<Vec<u8>>) -> Vec<Vec<u8>> {
    match acts {
        Map::Empty => so_far,
        Map::Node {
            key,
            value,
            height: _,
            lower,
            higher,
        } => {
            let so_far = ended_keys(lower, ends, so_far);
            let so_far = with_key_where(so_far, key, ends_its_write(value, ends));
            ended_keys(higher, ends, so_far)
        }
    }
}

/// The acts, each of these keys with the end of its write's stream come back to it, from `from`
/// on.
fn streams_ended(
    acts: Map<Instructed>,
    keys: &[Vec<u8>],
    from: usize,
    record: &Mag,
) -> Map<Instructed> {
    if from < keys.len() {
        let Taken { rest, value } = take(acts, &keys[from]);
        let acts = match value {
            Some(entry) => put(
                rest,
                keys[from].clone(),
                entry.answered_so(Came::StreamEnded {
                    record: record.clone(),
                }),
            ),
            None => rest,
        };
        streams_ended(acts, keys, from + 1, record)
    } else {
        acts
    }
}

/// The acts with the end of their write's stream come back to each one that record ends before
/// any answer.
fn unanswered_ended(acts: Map<Instructed>, ends: &Ends, record: &Mag) -> Map<Instructed> {
    let keys = ended_keys(&acts, ends, Vec::new());
    streams_ended(acts, &keys, 0, record)
}

/// Whether a status is within a class of statuses, from `low` to `high`.
fn status_within(status: &Mag, low: u64, high: u64) -> bool {
    let from_low = match status.compare(&Mag::from_u64(low)) {
        Cmp::Less => false,
        Cmp::Equal | Cmp::Greater => true,
    };
    let to_high = match status.compare(&Mag::from_u64(high)) {
        Cmp::Greater => false,
        Cmp::Less | Cmp::Equal => true,
    };
    both(from_low, to_high)
}

/// Whether a status refuses its request as the client's error, not to be repeated unmodified
/// (RFC 9110 section 15.5): a 4xx other than 408, Request Timeout, and 429, Too Many Requests,
/// which ask the request again.
fn refuses(status: &Mag) -> bool {
    let client_error = status_within(status, 400, 499);
    let timed_out = *status == Mag::from_u64(408);
    let too_many = *status == Mag::from_u64(429);
    both(client_error, both(!timed_out, !too_many))
}

/// Whether a page of a reply row asking a cursor was filed at a record, from `from` on.
fn page_filed(pages: &[Page], row: usize, cursor: &Opt<Text>, record: &Mag, from: usize) -> bool {
    if from < pages.len() {
        let page = &pages[from];
        let of_the_row = page.scope.row == row;
        let asking_it = page.asked == *cursor;
        let at_the_record = page.at == *record;
        if both(of_the_row, both(asking_it, at_the_record)) {
            true
        } else {
            page_filed(pages, row, cursor, record, from + 1)
        }
    } else {
        false
    }
}

/// Whether a success answered an act with the fact it asked: for a request of a page of a paged
/// list, the page it asked, filed at the answer's record; for any other request, the success
/// itself.
fn obtained(
    entry: &Instructed,
    answered: &Answered,
    descriptions: &Descriptions,
    pages: &[Page],
) -> bool {
    let act = entry.act();
    let flow = Flow::Sent {
        origin: act.origin.clone(),
        channel: act.channel.clone(),
    };
    match descriptions.sent_row(&flow, &act.frame) {
        Some(row) => match descriptions.paging_asked_by(row) {
            Some(paged) => match cursor_asked(&paged.pages, &act.frame) {
                Some(cursor) => page_filed(pages, paged.row, &cursor, &answered.record, 0),
                None => false,
            },
            None => true,
        },
        None => true,
    }
}

/// What an answer made of an act: obtained, refused or lapsed.
fn given(
    entry: &Instructed,
    answered: &Answered,
    descriptions: &Descriptions,
    pages: &[Page],
) -> Outcome {
    if status_within(&answered.status, 200, 299) {
        if obtained(entry, answered, descriptions, pages) {
            Outcome::Obtained {
                record: answered.record.clone(),
            }
        } else {
            Outcome::Lapsed {
                lapse: Lapse::Answered {
                    answered: answered.clone(),
                },
            }
        }
    } else if refuses(&answered.status) {
        Outcome::Refused {
            record: answered.record.clone(),
            status: answered.status.clone(),
        }
    } else {
        Outcome::Lapsed {
            lapse: Lapse::Answered {
                answered: answered.clone(),
            },
        }
    }
}

/// What came of an act, where its facts say: none until its right is used and something comes
/// back to its write.
fn outcome_of(entry: &Instructed, descriptions: &Descriptions, pages: &[Page]) -> Option<Outcome> {
    match entry.standing() {
        Standing::Withheld => Some(Outcome::Lapsed {
            lapse: Lapse::Withheld,
        }),
        Standing::Admitted
        | Standing::Refused
        | Standing::Spent
        | Standing::Eligible
        | Standing::Attempted
        | Standing::Settled => match entry.wrote() {
            Opt::None => None,
            Opt::Some { value } => match value {
                Wrote::Failed { at } => Some(Outcome::Lapsed {
                    lapse: Lapse::WriteFailed { record: at.clone() },
                }),
                Wrote::Whole { stream: _, at: _ } => match entry.answer() {
                    Came::Awaited => None,
                    Came::StreamEnded { record } => Some(Outcome::Lapsed {
                        lapse: Lapse::StreamEnded {
                            record: record.clone(),
                        },
                    }),
                    Came::Given { answered } => Some(given(entry, answered, descriptions, pages)),
                },
            },
        },
    }
}

/// What one record gave the view.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Gave {
    /// A frame of the world as described: each assertion it established, with its force.
    World { held: Vec<Held> },
    /// An instruction on the desk's channel, by its identity, as the fold judged it at its
    /// record.
    Instructed { instruction: Digest, judged: Judged },
    /// A tie of the custodian's, as the fold judged it at its place.
    Tied { tie: Tie, verdict: Verdict },
    /// The custodian's record of a write entered, as the fold judged the use; and what the act it
    /// names asks of its origin, where the view holds that act, whatever the verdict: a write
    /// entered may have reached the venue whether or not the right permitted it.
    Attempted {
        attempt: Attempt,
        used: Used,
        asks: Opt<DeskEntry>,
    },
    /// The custodian's statement of a right used without a write, as the fold judged the use.
    Withheld { withhold: Withhold, used: Used },
    /// The custodian's statement that its run carries acts to an origin, under a key or none.
    Holding { holding: Holding },
    /// The custodian's statement that its run opens a connection to a flow of an origin's.
    Opening { opening: Opening },
    /// The custodian's statement of the word its run was started on to act.
    Word { word: Word },
    /// A frame not as described: the repair owed.
    Owed { owed: Owed },
}

/// How the fold judged an instruction at its record.
pub enum Judged {
    /// Its claim's law holds of its act: it awaits a tie, until its deadline.
    Admitted,
    /// Its claim's law does not hold of its act, or its act outlives its sending and does not follow
    /// the head of the desk's chain; why is stated. Nothing of it is ever sent.
    Refused { why: Refusal },
    /// Its deadline is of another clock than its record's, or the tape already proves it over:
    /// it can never be committed, and no one keeps it.
    Unmeetable,
    /// The same bytes again: the instruction is the one held, and nothing changes.
    Again,
}

/// How the fold judged a tie at its place.
pub enum Verdict {
    /// The act awaited a tie, and the tie's reading is within its deadline: the custodian that
    /// holds this tie's durable witness may use the right to send the act once, judging it at
    /// a reading against this deadline.
    Eligible { deadline: Deadline },
    /// The act awaited a tie, and the tie's reading is not within its deadline: the tie spends
    /// it, and nothing is sent.
    Late,
    /// The act named awaited no tie here (tied already, refused, expired, or never kept): the
    /// tie changes nothing, and nothing is sent.
    NotAwaited,
}

/// How the fold judged a use of the right to send an act.
pub enum Used {
    /// The act was eligible, and the use was the one the right permits.
    Permitted,
    /// The act was eligible, and the use was not the one the right permits: an attempt judged
    /// at a reading past the deadline or before its own tie's, or under a scope its run has not
    /// stated it carries; a withhold as late at a reading within the deadline, or for the run's
    /// scope within it. That is the custodian's defect. The act stands as the use says all the
    /// same, since what was done was done.
    NotPermitted,
    /// The act named was not eligible here, so no right of it was held, and nothing changes.
    NoRight,
}

/// A view extended by a record, with what the record gave and each act its reading expired;
/// or the view as it was, where the record is not the next one.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Applied {
    After {
        now: View,
        gave: Gave,
        expired: Vec<Digest>,
    },
    /// The record is at or before one applied.
    NotAfter { as_it_was: View },
    /// The record is past the cut: records before it were not applied.
    Ahead { as_it_was: View },
}

/// A view extended by a record that is no frame, with each act its reading expired; or the view
/// as it was, where the record is not the next one.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Advanced {
    After {
        now: View,
        expired: Vec<Digest>,
    },
    /// The record is at or before one applied.
    NotAfter {
        as_it_was: View,
    },
    /// The record is past the cut: records before it were not applied.
    Ahead {
        as_it_was: View,
    },
}

/// A view extended by a record, what the record gave, and each act its reading expired.
struct Extended {
    now: View,
    gave: Gave,
    expired: Vec<Digest>,
}

/// Each assertion a record established, with its force.
fn forced(assertions: Vec<Assertion>, known: &Writers) -> Vec<Held> {
    let mut held: Vec<Held> = Vec::new();
    for stated in assertions {
        let force = force_of(known, &stated);
        held.push(Held { stated, force });
    }
    held
}

/// What a record that is a frame of a described flow, or of none, gave, with the record of
/// obligations.
struct OfWorld {
    kept: Map<Entered>,
    gave: Gave,
    page: Option<Page>,
}

fn of_world(
    descriptions: &Descriptions,
    known: &Writers,
    kept: Map<Entered>,
    arrived: &Arrived,
) -> OfWorld {
    match establishes(descriptions, arrived) {
        Establishes::What { assertions } => {
            let held = forced(assertions, known);
            let page = page_with(descriptions.page_of(arrived), &held);
            OfWorld {
                kept: with_obligations(kept, &held),
                gave: Gave::World { held },
                page,
            }
        }
        Establishes::NotAsDescribed { of, place } => OfWorld {
            kept,
            page: None,
            gave: Gave::Owed {
                owed: Owed {
                    position: arrived.position().clone(),
                    flow: arrived.flow().clone(),
                    reading: of,
                    place,
                },
            },
        },
    }
}

/// The covered list names the same canonical keys as the obligation fold.
fn page_with(page: Option<Page>, held: &[Held]) -> Option<Page> {
    let Some(mut page) = page else {
        return None;
    };
    let mut at = 0;
    while at < held.len() {
        if let Some(place) = obligation_place(&held[at]) {
            page.places.push(place);
        }
        at += 1;
    }
    Some(page)
}

/// A desk's state after a record judged, before its reading closes anything.
struct Stepped {
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    kept: Map<Entered>,
    gave: Gave,
    page: Option<Page>,
}

/// The view with one more record, which is after every record it has applied.
fn extended(before: View, arrived: Arrived) -> Extended {
    let View {
        descriptions,
        known,
        terms_in_force,
        own,
        next: _,
        kept,
        books,
        pages,
    } = before;
    let after = arrived.position().add(&Mag::one());
    match own {
        Opt::None => {
            let OfWorld { kept, gave, page } = of_world(&descriptions, &known, kept, &arrived);
            let books = books_after_frame(books, &gave, &arrived);
            Extended {
                now: View {
                    descriptions,
                    known,
                    terms_in_force,
                    own: Opt::None,
                    next: after,
                    kept,
                    books,
                    pages: filed(pages, page),
                },
                gave,
                expired: Vec::new(),
            }
        }
        Opt::Some { value } => {
            let Own {
                instructs_on,
                sends_on,
                acts,
                clocks,
                current,
                scope,
                head,
            } = value;
            let writer_run = arrived.writer().run.clone();
            let moved_on = !is_current(&current, &writer_run);
            let scope = if moved_on { stated_nothing() } else { scope };
            let current = Opt::Some { value: writer_run };
            let clocks = advanced(
                clocks,
                &arrived.writer().clock,
                &arrived.stamp().monotonic_ns,
                false,
            );
            let on_instructions = is_stated_on(&instructs_on, arrived.flow());
            let on_custody = is_stated_on(&sends_on, arrived.flow());
            let Stepped {
                acts,
                clocks,
                kept,
                gave,
                page,
            } = if on_instructions {
                let Judging { acts, clocks, gave } = instructed(
                    acts,
                    clocks,
                    &arrived,
                    &descriptions,
                    &terms_in_force,
                    &kept,
                    &scope.word,
                    &head,
                );
                Stepped {
                    acts,
                    clocks,
                    kept,
                    gave,
                    page: None,
                }
            } else if on_custody {
                let Judging { acts, clocks, gave } = custodied(acts, clocks, &scope, &arrived);
                Stepped {
                    acts,
                    clocks,
                    kept,
                    gave,
                    page: None,
                }
            } else {
                let OfWorld { kept, gave, page } = of_world(&descriptions, &known, kept, &arrived);
                Stepped {
                    acts: answered_on(acts, &descriptions, &arrived),
                    clocks,
                    kept,
                    gave,
                    page,
                }
            };
            let head = head_after(head, &gave, &acts, arrived.identity());
            let Swept {
                clocks,
                acts,
                expired,
            } = swept(clocks, acts, &current);
            let acts = if moved_on {
                departed(acts, &clocks, &current)
            } else {
                acts
            };
            let scope = scope_after(scope, &gave);
            let books = books_after_frame(books, &gave, &arrived);
            Extended {
                now: View {
                    descriptions,
                    known,
                    terms_in_force,
                    own: Opt::Some {
                        value: Own {
                            instructs_on,
                            sends_on,
                            acts,
                            clocks,
                            current,
                            scope,
                            head,
                        },
                    },
                    next: after,
                    kept,
                    books,
                    pages: filed(pages, page),
                },
                gave,
                expired,
            }
        }
    }
}

fn with_entry(so_far: Vec<Occurrence>, entry: Occurrence) -> Vec<Occurrence> {
    let mut entries = so_far;
    entries.push(entry);
    entries
}

fn with_awaiting(so_far: Vec<Digest>, acts: &Map<Instructed>, instruction: &Digest) -> Vec<Digest> {
    if stands_as(acts, &key_of(instruction), Standing::Admitted) {
        let mut out = so_far;
        out.push(instruction.clone());
        out
    } else {
        so_far
    }
}

/// These acts, and those due on a clock that still await a tie, in the order they fall due.
fn awaiting_on(due: &Map<Due>, acts: &Map<Instructed>, so_far: Vec<Digest>) -> Vec<Digest> {
    match due {
        Map::Empty => so_far,
        Map::Node {
            key: _,
            value,
            height: _,
            lower,
            higher,
        } => {
            let below = awaiting_on(lower, acts, so_far);
            let with_this = with_awaiting(below, acts, &value.instruction);
            awaiting_on(higher, acts, with_this)
        }
    }
}

fn range_prefix(mechanism: &Mechanism, registry: &Opt<Text>) -> Vec<u8> {
    let prefix = with_mechanism(Vec::new(), mechanism);
    match registry {
        Opt::Some { value } => with_run(prefix, value.bytes()),
        Opt::None => prefix,
    }
}

fn read_selected_page(
    reading: PageEntries,
    kept: &Map<Entered>,
    page: &Page,
    prefix: &[u8],
    through: &Opt<UtcInstant>,
    expected: &Mag,
    index: usize,
) -> (PageEntries, usize) {
    if &page.at == expected {
        (read_page(reading, kept, page, prefix, through), index + 1)
    } else {
        (reading, index)
    }
}

impl View {
    fn covered_reply(&self, read: &Read, mechanism: &Mechanism, range: &Range) -> Reply {
        let Opt::Some { value: list } = &range.list else {
            return wants_coverage(read);
        };
        let Opt::Some { value: coverage } = self.coverage(list) else {
            return wants_coverage(read);
        };
        if force_where(writer_of(&self.known, mechanism), &coverage.party) != Force::Constitutive {
            return wants_coverage(read);
        }
        let prefix = range_prefix(mechanism, &range.registry);
        let mut reading = PageEntries::Reading {
            seen: Map::Empty,
            entries: Vec::new(),
        };
        let mut index = 0;
        let mut at = 0;
        while both(at < self.pages.len(), index < coverage.records.len()) {
            (reading, index) = read_selected_page(
                reading,
                &self.kept,
                &self.pages[at],
                &prefix,
                &range.through,
                &coverage.records[index],
                index,
            );
            at += 1;
        }
        match reading {
            PageEntries::Reading { entries, .. } => Reply::Fixed { entries },
            PageEntries::Disputed { key } => Reply::NotFixed {
                wants: Wanted::ReadBack {
                    mechanism: mechanism.clone(),
                    key,
                },
            },
            PageEntries::Missing => wants_coverage(read),
        }
    }

    /// The view of the empty prefix, under these descriptions, these writers and these terms.
    pub fn under(descriptions: Descriptions, known: Writers, terms_in_force: Terms) -> View {
        View {
            descriptions,
            known,
            terms_in_force,
            own: Opt::None,
            next: Mag::zero(),
            kept: Map::Empty,
            books: no_books(),
            pages: Vec::new(),
        }
    }

    /// Every page of a paged list the view holds, in the order their replies were taken.
    pub fn pages(&self) -> &[Page] {
        &self.pages
    }

    /// One read per book named by a path the view keeps, with duplicate deliveries sharing a read.
    pub fn book_reads(&self) -> Vec<Read> {
        let stated = name_stated(&self.books.stated, Map::Empty);
        list_book_reads(name_sequences(&self.books.sequences, stated), Vec::new())
    }

    /// The authoritative terms used by this cut, including by order admission.
    pub fn terms(&self) -> &Terms {
        &self.terms_in_force
    }

    /// The keeper assertions used to read balances, with their account, unit and projection.
    pub fn keeper_attestations(&self) -> Vec<Occurrence> {
        collect_attestations(&self.kept, &pushed(Vec::new(), 4), Vec::new())
    }

    /// The keeper's attested buying power less the reserves of the desk's outstanding acts.
    pub fn free_buying_power(&self, account: &Agreement, on: &DrawnOn) -> Opt<Q> {
        match attested(&self.kept, account, on) {
            Opt::None => Opt::None,
            Opt::Some { value } => Opt::Some {
                value: value.value.sub(&self.reserved_buying_power(account)),
            },
        }
    }

    fn reserved_buying_power(&self, account: &Agreement) -> Q {
        match &self.own {
            Opt::Some { value } => reserved_in(
                &value.acts,
                &Opt::Some { value: account.clone() },
                &self.kept,
                &self.terms_in_force,
                nothing_held(),
            )
            .funding,
            Opt::None => Q::zero(),
        }
    }

    /// How much of the recorded word's loss bound remains after unsettled and realized acts.
    pub fn loss_room(&self) -> Opt<Q> {
        let Opt::Some { value: own } = &self.own else {
            return Opt::None;
        };
        let Opt::Some { value: word } = &own.scope.word else {
            return Opt::None;
        };
        let spent = reserved_in(
            &own.acts,
            &Opt::None,
            &self.kept,
            &self.terms_in_force,
            nothing_held(),
        );
        Opt::Some { value: word.bound.loss.to_q().sub(&spent.bound) }
    }

    /// Every listing its venue has declared by this cut, including those that have no book.
    pub fn listings(&self) -> Vec<Listing> {
        let declared = listings_in(&self.kept, &venue_prefix(Vec::new()), Vec::new());
        let mut listings = Vec::new();
        let mut i = 0;
        while i < declared.len() {
            listings.push(read_listing(&self.kept, &self.terms_in_force, &declared[i]));
            i += 1;
        }
        listings
    }

    /// The terms read of one listing, when its venue has declared it by this cut.
    pub fn listing(&self, agreement: &Agreement) -> Option<Listing> {
        let prefix = with_scoped(venue_prefix(Vec::new()), agreement.id());
        let declared = listings_in(&self.kept, &prefix, Vec::new());
        if declared.is_empty() {
            None
        } else {
            Some(read_listing(&self.kept, &self.terms_in_force, &declared[0]))
        }
    }

    /// Resolve a publisher's listing name only where the venue has declared it.
    pub fn listing_named(&self, code: &Code) -> Option<Listing> {
        self.listing(&Agreement::of(Scoped::of(code.registry.bytes(), code.code.bytes())))
    }

    /// A power's final payout for a listing under the governing provision, in asset per unit.
    pub fn payout_fix(&self, listing: &Agreement, under: &FixedUnder, asset: &Code) -> Opt<Q> {
        final_fix(&self.kept, listing, under, asset)
    }

    /// Read a fix by the authority's scoped listing name, including a fix recorded before its
    /// venue's listing declaration was acquired.
    pub fn payout_fix_named(&self, listing: &Code, under: &FixedUnder, asset: &Code) -> Opt<Q> {
        self.payout_fix(
            &Agreement::of(Scoped::of(listing.registry.bytes(), listing.code.bytes())),
            under,
            asset,
        )
    }

    /// Sum the keeper's constitutive balance postings by their effective times, once per key.
    pub fn cash_movement(
        &self,
        account: &Agreement,
        asset: &Code,
        window: &CashWindow,
    ) -> CashMovement {
        let selection = Mechanism::Keeper {
            account: account.clone(),
        };
        let mut found = CashMovement {
            total: Q::zero(),
            postings: 0,
            unplaced: Vec::new(),
            disputed: Vec::new(),
        };
        cash_in(
            &self.kept,
            &with_mechanism(Vec::new(), &selection),
            asset,
            window,
            &mut found,
        );
        found
    }

    /// The keeper's latest actual balance for the specified asset and projection.
    pub fn cash_attestation(&self, account: &Agreement, on: &DrawnOn) -> Opt<CashAttestation> {
        match attested(&self.kept, account, on) {
            Opt::Some { value } => Opt::Some {
                value: CashAttestation {
                    value: value.value,
                    record: value.record,
                },
            },
            Opt::None => Opt::None,
        }
    }

    /// The latest traversal of this exact request and credential which reached its stated end.
    pub fn coverage(&self, scope: &PageSelection) -> Opt<Coverage> {
        match chained(&self.pages, scope).found {
            Some(value) => Opt::Some { value },
            None => Opt::None,
        }
    }

    /// The cursor or offset supplied by the most recent unfinished traversal.
    pub fn going_on(&self, scope: &PageSelection) -> Opt<Text> {
        match chained(&self.pages, scope).chain {
            Some(value) => value.next,
            None => Opt::None,
        }
    }

    /// The answer a reply gave to the request of an act the log keeps, where one has come back to
    /// its write.
    pub fn answer(&self, instruction: &Digest) -> Opt<Answered> {
        match self.act(instruction) {
            Some(entry) => match entry.answer() {
                Came::Given { answered } => Opt::Some {
                    value: answered.clone(),
                },
                Came::Awaited | Came::StreamEnded { record: _ } => Opt::None,
            },
            None => Opt::None,
        }
    }

    /// What came of an act the log keeps, derived from the fold's own facts and never filed: none
    /// until its right is used and something comes back to its write.
    pub fn outcome(&self, instruction: &Digest) -> Opt<Outcome> {
        match self.act(instruction) {
            Some(entry) => match outcome_of(entry, &self.descriptions, &self.pages) {
                Some(value) => Opt::Some { value },
                None => Opt::None,
            },
            None => Opt::None,
        }
    }

    /// The view of the empty prefix of a desk: under these descriptions, writers and terms, with
    /// the desk's two channels, on which nothing has been stated. None where a description is of
    /// either (each has one reading, the kernel's own), or where the two are one channel.
    pub fn of_desk(
        descriptions: Descriptions,
        known: Writers,
        terms_in_force: Terms,
        desk: Desk,
    ) -> Option<View> {
        let Desk {
            instructs_on,
            sends_on,
        } = desk;
        let instructions_described = descriptions.describes(&Flow::Stated {
            channel: instructs_on.clone(),
        });
        let custody_described = descriptions.describes(&Flow::Stated {
            channel: sends_on.clone(),
        });
        let one_channel = instructs_on.is(sends_on.bytes());
        let described = either(instructions_described, custody_described);
        if either(described, one_channel) {
            None
        } else {
            Some(View {
                descriptions,
                known,
                terms_in_force,
                own: Opt::Some {
                    value: Own {
                        instructs_on,
                        sends_on,
                        acts: Map::Empty,
                        clocks: Vec::new(),
                        current: Opt::None,
                        scope: stated_nothing(),
                        head: Opt::None,
                    },
                },
                next: Mag::zero(),
                kept: Map::Empty,
                books: no_books(),
                pages: Vec::new(),
            })
        }
    }

    /// What the run that wrote the latest record has stated it carries: each origin, under a key or
    /// none. The desk names a credential only where it is found here.
    pub fn holdings(&self) -> Vec<Holding> {
        match &self.own {
            Opt::Some { value } => copied(&value.scope.holdings),
            Opt::None => Vec::new(),
        }
    }

    /// What the run that wrote the latest record has stated it opens: each connection, of a flow
    /// of an origin's. The desk names a connection only where it is found here.
    pub fn openings(&self) -> Vec<Opening> {
        match &self.own {
            Opt::Some { value } => copied_openings(&value.scope.openings),
            Opt::None => Vec::new(),
        }
    }

    /// The word the run that wrote the latest record was started on to act, where it states one:
    /// whose bound the funding law reads, and whose holdings are the only ones an act whose effect
    /// outlives its sending goes under.
    pub fn word(&self) -> Opt<Word> {
        match &self.own {
            Opt::Some { value } => value.scope.word.clone(),
            Opt::None => Opt::None,
        }
    }

    /// The instruction an act whose effect outlives its sending must follow to be admitted: the
    /// latest admitted such act on the tape, or before the first, the first statement of a word on
    /// it; none on a tape with neither. What the desk sets `follows` to, at the cut it decides from.
    pub fn head(&self) -> Opt<Digest> {
        match &self.own {
            Opt::Some { value } => value.head.clone(),
            Opt::None => Opt::None,
        }
    }

    /// The identity of the act the desk's log keeps as tied by the record at a place, where it
    /// keeps one: what binds the custodian's right to the act its tie made eligible.
    pub fn tied_at(&self, place: &Mag) -> Option<Digest> {
        match &self.own {
            Opt::Some { value } => tied_at_in(&value.acts, place),
            Opt::None => None,
        }
    }

    /// The act the desk's log keeps under an identity, where it keeps one.
    pub fn act(&self, instruction: &Digest) -> Option<&Instructed> {
        match &self.own {
            Opt::Some { value } => get(&value.acts, &key_of(instruction)),
            Opt::None => None,
        }
    }

    /// Every act that awaits a tie, clock by clock in the order they fall due: what a
    /// custodian that comes back may still tie, each within its deadline.
    pub fn awaiting(&self) -> Vec<Digest> {
        match &self.own {
            Opt::Some { value } => {
                let mut out: Vec<Digest> = Vec::new();
                let mut i: usize = 0;
                while i < value.clocks.len() {
                    out = awaiting_on(&value.clocks[i].due, &value.acts, out);
                    i += 1;
                }
                out
            }
            Opt::None => Vec::new(),
        }
    }

    /// Whether the custodian may still tie an act at this reading of this clock: it awaits a
    /// tie, and the reading is within its deadline. Whether a tie does make it eligible is the
    /// fold's at the tie's place, by the tie's own reading.
    pub fn may_still_send(&self, instruction: &Digest, clock: &BootClock, reading: &Mag) -> bool {
        match self.act(instruction) {
            Some(entry) => {
                let awaits = entry.standing() == Standing::Admitted;
                let in_time = within(entry.deadline(), clock, reading);
                both(awaits, in_time)
            }
            None => false,
        }
    }

    /// The cut: every record before this position has been applied or passed.
    pub fn next(&self) -> &Mag {
        &self.next
    }

    /// The view with this record, what the record gave and each act its reading expired, where
    /// the record is the next one, at the cut. A record at or before one applied, or past the cut,
    /// does not extend the prefix, and the view is given back as it was.
    pub fn apply(self, arrived: Arrived) -> Applied {
        match arrived.position().compare(&self.next) {
            Cmp::Less => Applied::NotAfter { as_it_was: self },
            Cmp::Greater => Applied::Ahead { as_it_was: self },
            Cmp::Equal => {
                let Extended { now, gave, expired } = extended(self, arrived);
                Applied::After { now, gave, expired }
            }
        }
    }

    /// The view with a record that is no frame of a flow, and each act its reading expired, where
    /// the record is after every record applied. A part of a unit, the tape's own custody, a run's
    /// beginning and its stop establish nothing of the world, and each still moves the cut and
    /// time past it, so an act expires at the very record that proves its deadline over, whatever
    /// that record is. A record at or before one applied, or past the cut, gives the view back as
    /// it was.
    pub fn advance(self, unframed: Unframed) -> Advanced {
        match unframed.position().compare(&self.next) {
            Cmp::Less => Advanced::NotAfter { as_it_was: self },
            Cmp::Greater => Advanced::Ahead { as_it_was: self },
            Cmp::Equal => {
                let View {
                    descriptions,
                    known,
                    terms_in_force,
                    own,
                    next: _,
                    kept,
                    books,
                    pages,
                } = self;
                let after = unframed.position().add(&Mag::one());
                let books = books_after_unframed(books, &unframed);
                match own {
                    Opt::None => Advanced::After {
                        now: View {
                            descriptions,
                            known,
                            terms_in_force,
                            own: Opt::None,
                            next: after,
                            kept,
                            books,
                            pages,
                        },
                        expired: Vec::new(),
                    },
                    Opt::Some { value } => {
                        let Own {
                            instructs_on,
                            sends_on,
                            acts,
                            clocks,
                            current,
                            scope,
                            head,
                        } = value;
                        let writer_run = unframed.writer().run.clone();
                        let moved_on = !is_current(&current, &writer_run);
                        let scope = if moved_on { stated_nothing() } else { scope };
                        let current = Opt::Some { value: writer_run };
                        let clocks = advanced(
                            clocks,
                            &unframed.writer().clock,
                            &unframed.stamp().monotonic_ns,
                            unframed.begins(),
                        );
                        let Swept {
                            clocks,
                            acts,
                            expired,
                        } = swept(clocks, acts, &current);
                        let acts = if moved_on {
                            departed(acts, &clocks, &current)
                        } else {
                            acts
                        };
                        let acts = unanswered_ended(acts, unframed.ends(), unframed.position());
                        Advanced::After {
                            now: View {
                                descriptions,
                                known,
                                terms_in_force,
                                own: Opt::Some {
                                    value: Own {
                                        instructs_on,
                                        sends_on,
                                        acts,
                                        clocks,
                                        current,
                                        scope,
                                        head,
                                    },
                                },
                                next: after,
                                kept,
                                books,
                                pages,
                            },
                            expired,
                        }
                    }
                }
            }
        }
    }

    /// The reply to a read.
    pub fn reply(&self, read: &Read) -> Reply {
        match read {
            Read::Some { mechanism, key } => {
                let place = place_of(mechanism, key);
                match under_place(&self.kept, &place) {
                    Under::One { entry } => Reply::Fixed {
                        entries: with_entry(Vec::new(), entry),
                    },
                    Under::Two => Reply::NotFixed {
                        wants: Wanted::ReadBack {
                            mechanism: mechanism.clone(),
                            key: key.clone(),
                        },
                    },
                    Under::Nothing => Reply::NotFixed {
                        wants: Wanted::Coverage { of: read.clone() },
                    },
                }
            }
            Read::Whole { mechanism, range } => self.covered_reply(read, mechanism, range),
            Read::Book { listing, protocol } => {
                let place = book_place(listing, protocol);
                let covered = covered_in(&self.books.sequences, &place, Covered::NoRun);
                let whole = get(&self.books.stated, &place);
                book_reply(covered, whole, read, listing, protocol, &self.books)
            }
        }
    }
}

fn at_most(key: &EntryKey, through: &Opt<UtcInstant>) -> bool {
    match through {
        Opt::None => true,
        Opt::Some { value: end } => match &key.at_utc {
            Opt::None => false,
            Opt::Some { value: at } => either(at == end, at.strictly_before(end)),
        },
    }
}

#[cfg(test)]
mod answer_tests {
    //! The answer a reply states: its status's class, and the wait its Retry-After states in either
    //! of RFC 9110's forms, none, or one that cannot be read.

    use super::{refuses, status_within, wait_of};
    use crate::instant::{civil, Date, Offset, Time, TimeOfDay};
    use crate::instruct::Wait;
    use crate::num::{Int, Mag, PosMag, Sign, Q};
    use crate::text::Text;
    use crate::tree::{Member, Node};

    fn text(written: &str) -> Node {
        Node::Text {
            bytes: Text::from_bytes(written.as_bytes()),
        }
    }

    fn number(written: &str) -> Node {
        Node::Number {
            bytes: Text::from_bytes(written.as_bytes()),
        }
    }

    /// An HTTP-date's fields as a codec slices them: 6 November, 08:49:37, of this year.
    fn date(year_key: &str, year: &str) -> Node {
        let field = |key: &str, value: &str| Member {
            key: Text::from_bytes(key.as_bytes()),
            value: number(value),
        };
        Node::Object {
            members: vec![
                field(year_key, year),
                field("month", "11"),
                field("day", "06"),
                field("hour", "08"),
                field("minute", "49"),
                field("second", "37"),
            ],
        }
    }

    /// Nanoseconds from the epoch of 6 November of a year at 08:49:37 UTC.
    fn the_sixth_of_november(year: u64) -> Int {
        civil(
            &Date {
                year: Mag::from_u64(year),
                month: Mag::from_u64(11),
                day: Mag::from_u64(6),
            },
            &Time::At {
                time: TimeOfDay {
                    hour: Mag::from_u64(8),
                    minute: Mag::from_u64(49),
                    second: Q::from_ratio(Sign::Pos, Mag::from_u64(37), PosMag::one()),
                },
            },
            &Offset::Universal,
        )
        .expect("a date")
    }

    fn until(wait: &Wait) -> Int {
        match wait {
            Wait::Until { instant } => instant.ticks_ns().clone(),
            Wait::Unstated | Wait::Delay { seconds: _ } | Wait::Unread => {
                panic!("a wait until an instant")
            }
        }
    }

    /// A reply states no wait, a delay in seconds, or an instant, in any of the three forms of
    /// HTTP-date a recipient accepts (a two-digit year read in the year the record was written,
    /// a century back where it would be more than fifty years ahead); a field in neither form, or
    /// written twice, is a wait that cannot be read, never no wait.
    #[test]
    fn a_reply_states_a_wait_in_either_form_or_none_or_one_that_cannot_be_read() {
        let origin = Text::from_bytes(b"a venue");
        let written = match the_sixth_of_november(2026) {
            Int::Of { sign: _, mag } => mag.into_mag(),
            Int::Zero => panic!("after the epoch"),
        };
        assert!(wait_of(None, &origin, &written) == Wait::Unstated);
        assert!(
            wait_of(Some(&text("120")), &origin, &written)
                == Wait::Delay {
                    seconds: Mag::from_u64(120)
                }
        );
        let four = wait_of(Some(&date("year", "1994")), &origin, &written);
        assert!(until(&four) == the_sixth_of_november(1994));
        let past = wait_of(Some(&date("twoDigitYear", "94")), &origin, &written);
        assert!(
            until(&past) == the_sixth_of_november(1994),
            "2094 would be more than fifty years ahead of 2026"
        );
        let ahead = wait_of(Some(&date("twoDigitYear", "30")), &origin, &written);
        assert!(until(&ahead) == the_sixth_of_november(2030));
        assert!(wait_of(Some(&text("soon")), &origin, &written) == Wait::Unread);
        let twice = Node::Array {
            items: vec![text("1"), text("2")],
        };
        assert!(wait_of(Some(&twice), &origin, &written) == Wait::Unread);
    }

    /// A client error refuses its request, except a timeout and too many requests, which ask it
    /// again; a success and a server error refuse nothing.
    #[test]
    fn a_client_error_refuses_its_request_save_a_timeout_and_too_many() {
        assert!(refuses(&Mag::from_u64(400)));
        assert!(refuses(&Mag::from_u64(404)));
        assert!(!refuses(&Mag::from_u64(408)));
        assert!(!refuses(&Mag::from_u64(429)));
        assert!(!refuses(&Mag::from_u64(503)));
        assert!(!refuses(&Mag::from_u64(200)));
        assert!(status_within(&Mag::from_u64(204), 200, 299));
        assert!(!status_within(&Mag::from_u64(300), 200, 299));
    }
}

#[cfg(test)]
mod tests {
    //! Claims about what each record gives, what the view keeps and replies, and the desk's own
    //! acts, on records as they arrive. The desk's are `Act.lean`'s theorems, each on the
    //! records that would break it.

    use super::{
        kept_with, place_of, under_place, writers, Advanced, Applied, Desk, Entered, Force, Gave,
        Held, Judged, LogKind, Owed, Range, Read, Reply, Under, Used, Verdict, View, Wanted,
        Writes,
    };
    use crate::amount::ScalarExpr;
    use crate::decimal::Exponents;
    use crate::description::{
        Additional, Binding, Changes, Citation, Code, CodeSlot, Condition, Coordinate, CountAt,
        Description, ExtentSlot, Form, Group, Instant, InstantAt, Key, KeyAt, LevelSlots, Levels,
        Made, Measure, NameSlot, NumberAt, NumberSlot, Output, Part, Presence, Request,
        SequenceSlot, Shape, SideSlot, StatedDimension, Telling, Template, TextAt, TextSlot,
        VenueTemplate, Written,
    };
    use crate::evidence::{
        in_force, Arrived, BootClock, Channel, Descriptions, Ends, Flow, Projected, Reading, Stamp,
        Unframed, Writer,
    };
    use crate::history::{
        BookExtent, EntryKey, Mechanism, Occurrence, Side, VenueEntry, Written as Entry,
    };
    use crate::instant::Precision;
    use crate::instruct::{
        custody_to, instruction_to, Attempt, Bound, Claim, Connection, Custody, Deadline, Holding,
        Instruction, Intent, Opening, Returned, Standing, Tie, Why, Withhold, Word,
    };
    use crate::name::{Agreement, Protocol, Scoped};
    use crate::num::{Mag, PosMag, PosQ, Q};
    use crate::opt::Opt;
    use crate::ordered::{height_of, Map};
    use crate::schema::{ByteSpan, Digest};
    use crate::terms::{
        PayWritten, ProtocolWritten, ScheduleWritten, StateWritten, StepEffect, StepWritten, Terms,
    };
    use crate::text::Text;
    use crate::tree::{Member, Node};

    fn held(text: &str) -> Text {
        Text::from_bytes(text.as_bytes())
    }

    fn code(registry: &str, code: &str) -> Code {
        Code {
            registry: held(registry),
            code: held(code),
        }
    }

    fn passage() -> Citation {
        Citation {
            source: code("sources", "a venue's rulebook"),
            version: Digest::from_bytes(&[7u8; 32]).expect("32 bytes are a digest"),
            span: ByteSpan::of(Mag::from_u64(1), Mag::from_u64(9)).expect("a span"),
        }
    }

    fn token(read: Binding) -> Shape {
        Shape::Token {
            read,
            also: Vec::new(),
            unsaid: Opt::None,
        }
    }

    fn number(measure: Measure) -> Shape {
        token(Binding::Number {
            written: Written::Text,
            exponents: Exponents::None,
            scale: PosQ::one(),
            measure,
            unbound_text: false,
        })
    }

    fn key_of(registry: &str) -> Shape {
        token(Binding::Key {
            registry: held(registry),
            written: Written::Text,
        })
    }

    fn always(key: &str, shape: Shape) -> Part {
        Part::Of {
            key: held(key),
            presence: Presence::Always,
            shape,
        }
    }

    fn the_number(at: usize) -> NumberSlot {
        NumberSlot {
            inputs: vec![NumberAt { out: 0, at }],
            expr: ScalarExpr::Input { name: 0 },
        }
    }

    /// A level of a listing's book: the listing, a price and a quantity.
    fn level() -> Description {
        Description {
            message: Group {
                shape: Shape::Object {
                    members: vec![
                        always("id", key_of("listing")),
                        always("price", number(Measure::SubjectPrice)),
                        always("qty", number(Measure::SubjectQuantity)),
                    ],
                    additional: Additional::Absent,
                },
                instants: Vec::new(),
            },
            outputs: vec![Output {
                changes: Opt::None,
                sequence: Opt::None,
                by: vec![passage()],
                scope: Vec::new(),
                condition: Condition::Always,
                key: Key {
                    registry: held("levels"),
                    first: KeyAt { out: 0, at: 0 },
                    more: Vec::new(),
                    at: Opt::None,
                    seq: Opt::None,
                },
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::LevelNow {
                        protocol: NameSlot::Stated {
                            code: code("protocol", "a book"),
                        },
                        side: SideSlot::Stated { side: Side::Buy },
                        price: the_number(0),
                        qty: the_number(1),
                    },
                },
            }],
            request: Opt::None,
        }
    }

    /// A venue's refusal of an act of the desk's: the listing, the act refused, and why.
    fn refusal() -> Description {
        Description {
            message: Group {
                shape: Shape::Object {
                    members: vec![
                        always("id", key_of("listing")),
                        always("act", key_of("acts")),
                        always("reason", token(Binding::Text)),
                    ],
                    additional: Additional::Absent,
                },
                instants: Vec::new(),
            },
            outputs: vec![Output {
                changes: Opt::None,
                sequence: Opt::None,
                by: vec![passage()],
                scope: Vec::new(),
                condition: Condition::Always,
                key: Key {
                    registry: held("refusals"),
                    first: KeyAt { out: 0, at: 1 },
                    more: Vec::new(),
                    at: Opt::None,
                    seq: Opt::None,
                },
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::Refusal {
                        causing_act: CodeSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                        code: TextSlot::Stated {
                            stated: held("refused"),
                        },
                        reason: TextSlot::At {
                            at: TextAt { out: 0, at: 0 },
                        },
                    },
                },
            }],
            request: Opt::None,
        }
    }

    /// A read of the account the credential it goes under authenticates: the venue acts for that
    /// account, so the row names the account by the credential.
    fn account_request() -> Description {
        let mut read = request("a venue request", "GetAccount");
        if let Opt::Some { value } = &mut read.request {
            value.account = Opt::Some {
                value: NameSlot::Credential {
                    registry: held("the venue's credentials"),
                },
            };
        }
        read
    }

    /// A read the venue answers only to an authenticated request, which names no account (as
    /// Kalshi's read of a balance names none).
    fn authenticated_request() -> Description {
        let mut read = request("a venue request", "GetPortfolio");
        if let Opt::Some { value } = &mut read.request {
            value.authenticated = true;
        }
        read
    }

    /// A request the desk sends: its method, which no law reads, and the place of its first sent
    /// part, which framing writes in the unit it reads back. It asks one step of a protocol.
    fn request(protocol: &str, step: &str) -> Description {
        Description {
            message: Group {
                shape: Shape::Object {
                    members: vec![
                        always("method", Shape::NotHeld { form: Form::Text }),
                        Part::Carries {
                            key: held("record"),
                            coordinate: Coordinate::Record,
                        },
                    ],
                    additional: Additional::Absent,
                },
                instants: Vec::new(),
            },
            outputs: Vec::new(),
            request: Opt::Some {
                value: Request {
                    protocol: code("protocol", protocol),
                    step: code(protocol, step),
                    authenticated: false,
                    interest: Opt::None,
                    account: Opt::None,
                    listing: Opt::None,
                    side: Opt::None,
                    fields: Vec::new(),
                    terms: Vec::new(),
                },
            },
        }
    }

    #[test]
    fn a_list_is_whole_where_its_pages_chain_under_one_request_and_credential() {
        use crate::evidence::{Page, PageSelection};
        let cursor = |written: &str| Opt::Some {
            value: held(written),
        };
        let scope = |row: usize, status: &str, key: &str| PageSelection {
            row,
            credential: cursor(key),
            selection: Node::Text {
                bytes: held(status),
            },
        };
        let page = |scope, asked: Opt<Text>, returned: &str, ended, at| Page {
            scope,
            first: matches!(asked, Opt::None),
            asked,
            returned: cursor(returned),
            ended,
            at: Mag::from_u64(at),
            party: super::party_of(&code("party", "the keeper")),
            places: Vec::new(),
        };
        let open = scope(7, "open", "first credential");
        let settled = scope(7, "settled", "first credential");
        let other = scope(7, "open", "other credential");
        let mut pages = vec![
            page(open.clone(), Opt::None, "a", false, 10),
            page(settled.clone(), Opt::None, "x", false, 11),
            page(open.clone(), cursor("zzz"), "b", false, 12),
            page(open.clone(), cursor("a"), "b", false, 13),
            page(other.clone(), cursor("b"), "", true, 14),
        ];
        assert!(super::chained(&pages, &open).found.is_none());
        assert!(super::chained(&pages, &other).found.is_none());
        pages.push(page(open.clone(), cursor("b"), "", true, 15));
        let chain = super::chained(&pages, &open);
        let whole = chain.found.expect("the open list reached its end");
        assert!(whole.first == Mag::from_u64(10));
        assert!(whole.at == Mag::from_u64(15));
        assert!(whole.records == [Mag::from_u64(10), Mag::from_u64(13), Mag::from_u64(15)]);
        assert!(chain.chain.is_none());
        let waiting = super::chained(&pages, &settled);
        assert!(waiting.found.is_none());
        assert!(waiting.chain.unwrap().next == cursor("x"));
        let another_row = scope(8, "open", "first credential");
        let absent = super::chained(&pages, &another_row);
        assert!(absent.found.is_none() && absent.chain.is_none());
    }

    fn received(channel: &str) -> Flow {
        Flow::Received {
            origin: held("an origin"),
            channel: held(channel),
        }
    }

    /// Four channels of two rows, and five the desk sends on. The venue speaks on two, its book
    /// and its refusals, and a relay on the other two, of the same. The desk asks the venue for
    /// its balances, its positions, the account its credential authenticates and its portfolio,
    /// which it answers only to an authenticated request, each a read, and places orders.
    fn descriptions() -> Descriptions {
        let channel = |name: &str, party: &str, row: usize| Channel {
            flow: received(name),
            party: code("party", party),
            telling: Telling::Row { row },
            answers: false,
        };
        let sent = |name: &str, row: usize| Channel {
            flow: Flow::Sent {
                origin: held("an origin"),
                channel: held(name),
            },
            party: code("party", "the desk"),
            telling: Telling::Row { row },
            answers: false,
        };
        in_force(
            vec![
                channel("the venue's feed", "the venue", 0),
                channel("a relay's feed", "a relay", 0),
                channel("the venue's refusals", "the venue", 1),
                channel("a relay's refusals", "a relay", 1),
                sent("the venue's balances", 2),
                sent("the venue's positions", 3),
                sent("the venue's orders", 4),
                sent("the venue's account", 5),
                sent("the venue's portfolio", 6),
            ],
            vec![
                level(),
                refusal(),
                request("a venue request", "GetBalances"),
                request("a venue request", "GetPositions"),
                request("a venue order", "CreateOrder"),
                account_request(),
                authenticated_request(),
            ],
        )
        .expect("the descriptions are in force")
    }

    /// The venue's terms: its request and reply, whose four reads only inform, and its orders,
    /// whose create acts. It charges nothing for a read of balances, of the account or of the
    /// portfolio, or for an order's create, and 5 USD for a read of positions.
    fn the_terms() -> Terms {
        let step = |protocol: &str, name: &str, to: &str, effect: StepEffect| StepWritten {
            step: code(protocol, name),
            from: Vec::new(),
            to: vec![held(to)],
            effect,
            passages: vec![passage()],
        };
        let pay = |protocol: &str, name: &str, charge: u64| PayWritten {
            protocol: code("protocol", protocol),
            step: code(protocol, name),
            asset: code("iso4217", "USD"),
            inputs: Vec::new(),
            amount: ScalarExpr::Const {
                value: Q::from_u64(charge),
            },
            passages: vec![passage()],
        };
        crate::terms::in_force(
            vec![
                ProtocolWritten {
                    protocol: code("protocol", "a venue request"),
                    states: vec![StateWritten {
                        code: held("answered"),
                        terminal: true,
                    }],
                    steps: vec![
                        step(
                            "a venue request",
                            "GetBalances",
                            "answered",
                            StepEffect::Informs,
                        ),
                        step(
                            "a venue request",
                            "GetPositions",
                            "answered",
                            StepEffect::Informs,
                        ),
                        step(
                            "a venue request",
                            "GetAccount",
                            "answered",
                            StepEffect::Informs,
                        ),
                        step(
                            "a venue request",
                            "GetPortfolio",
                            "answered",
                            StepEffect::Informs,
                        ),
                    ],
                    passages: vec![passage()],
                },
                ProtocolWritten {
                    protocol: code("protocol", "a venue order"),
                    states: vec![
                        StateWritten {
                            code: held("resting"),
                            terminal: false,
                        },
                        StateWritten {
                            code: held("canceled"),
                            terminal: true,
                        },
                    ],
                    steps: vec![step(
                        "a venue order",
                        "CreateOrder",
                        "resting",
                        StepEffect::Acts,
                    )],
                    passages: vec![passage()],
                },
            ],
            vec![ScheduleWritten {
                access: crate::terms::ChargeScope::All,
                protocols: vec![
                    code("protocol", "a venue request"),
                    code("protocol", "a venue order"),
                ],
                passages: vec![passage()],
            }],
            vec![
                pay("a venue request", "GetBalances", 0),
                pay("a venue request", "GetPositions", 5),
                pay("a venue request", "GetPortfolio", 0),
                pay("a venue order", "CreateOrder", 0),
            ],
            Vec::new(),
        )
        .expect("the terms are a set")
    }

    fn venue_writes(kind: LogKind) -> Writes {
        Writes {
            kind,
            registry: held("listing"),
            party: code("party", "the venue"),
            by: vec![passage()],
        }
    }

    /// The venue writes the venue logs of listings named in the registry `listing`.
    fn the_venue_writes_its_books() -> super::Writers {
        writers(vec![venue_writes(LogKind::Venue)]).expect("one statement")
    }

    fn text(value: &str) -> Node {
        Node::Text { bytes: held(value) }
    }

    fn a_level(id: &str, qty: &str) -> Projected {
        Projected::Tree {
            root: Node::Object {
                members: vec![
                    Member {
                        key: held("id"),
                        value: text(id),
                    },
                    Member {
                        key: held("price"),
                        value: text("0.42"),
                    },
                    Member {
                        key: held("qty"),
                        value: text(qty),
                    },
                ],
            },
        }
    }

    fn a_refusal(id: &str, act: &str, reason: &str) -> Projected {
        Projected::Tree {
            root: Node::Object {
                members: vec![
                    Member {
                        key: held("id"),
                        value: text(id),
                    },
                    Member {
                        key: held("act"),
                        value: text(act),
                    },
                    Member {
                        key: held("reason"),
                        value: text(reason),
                    },
                ],
            },
        }
    }

    /// The clock of a run on a boot of a host.
    fn clock_of(host: &str, boot: &str) -> BootClock {
        BootClock {
            host: held(host),
            boot: held(boot),
            clock: held("CLOCK_MONOTONIC_RAW"),
        }
    }

    fn first_boot() -> BootClock {
        clock_of("a host", "the first boot")
    }

    /// The run that began at a place of the tape, stamping on a clock.
    fn run_on(run: u64, clock: BootClock) -> Writer {
        Writer {
            run: Mag::from_u64(run),
            clock,
        }
    }

    /// A reading at `ns` of a run's clock, and of its wall clock alike.
    fn read_at(ns: u64) -> Stamp {
        Stamp {
            wall_ns: Mag::from_u64(ns),
            monotonic_ns: Mag::from_u64(ns),
        }
    }

    /// A record at a place on the tape, written by a run at a reading of its clock.
    fn record(
        position: u64,
        flow: Flow,
        ns: u64,
        writer: Writer,
        identity: Opt<Digest>,
        frame: Projected,
    ) -> Arrived {
        let stream = match &flow {
            Flow::Received { .. } | Flow::Sent { .. } => Opt::Some {
                value: Mag::from_u64(1),
            },
            Flow::Stated { .. } => Opt::None,
        };
        Arrived::from_delivered(
            Mag::from_u64(position),
            flow,
            stream,
            read_at(ns),
            writer,
            identity,
            Opt::None,
            frame,
        )
    }

    /// A record that is no frame, at a place on the tape, written by a run at a reading of its
    /// clock, and whether it begins that run.
    fn unframed(position: u64, ns: u64, writer: Writer, begins: bool) -> Unframed {
        Unframed::from_delivered(
            Mag::from_u64(position),
            read_at(ns),
            writer,
            begins,
            Ends::Nothing,
        )
    }

    fn arrived(position: u64, channel: &str, frame: Projected) -> Arrived {
        record(
            position,
            received(channel),
            9,
            run_on(1, first_boot()),
            Opt::None,
            frame,
        )
    }

    /// The view after a record, what the record gave, and each act its reading expired.
    fn stepped(seen: View, at: Arrived) -> (View, Gave, Vec<Digest>) {
        match seen.apply(at) {
            Applied::After { now, gave, expired } => (now, gave, expired),
            Applied::NotAfter { .. } | Applied::Ahead { .. } => panic!("the record is the next"),
        }
    }

    /// The view after a record that is no frame, and each act its reading expired.
    fn advanced_by(seen: View, at: Unframed) -> (View, Vec<Digest>) {
        match seen.advance(at) {
            Advanced::After { now, expired } => (now, expired),
            Advanced::NotAfter { .. } | Advanced::Ahead { .. } => panic!("the record is the next"),
        }
    }

    /// The view after a record, and what the record gave.
    fn applied(seen: View, at: Arrived) -> (View, Gave) {
        let (now, gave, _) = stepped(seen, at);
        (now, gave)
    }

    fn after(seen: View, at: Arrived) -> View {
        applied(seen, at).0
    }

    /// What a frame of the world established.
    fn held_of(gave: &Gave) -> &Vec<Held> {
        match gave {
            Gave::World { held } => held,
            Gave::Instructed { .. }
            | Gave::Tied { .. }
            | Gave::Attempted { .. }
            | Gave::Withheld { .. }
            | Gave::Holding { .. }
            | Gave::Opening { .. }
            | Gave::Word { .. }
            | Gave::Owed { .. } => panic!("the record is a frame of the world"),
        }
    }

    fn forces(gave: &Gave) -> Vec<Force> {
        held_of(gave).iter().map(|one| one.force()).collect()
    }

    /// The repair a record owes.
    fn owed_by(gave: &Gave) -> &Owed {
        match gave {
            Gave::Owed { owed } => owed,
            Gave::World { .. }
            | Gave::Instructed { .. }
            | Gave::Tied { .. }
            | Gave::Attempted { .. }
            | Gave::Withheld { .. }
            | Gave::Holding { .. }
            | Gave::Opening { .. }
            | Gave::Word { .. } => panic!("the record owes a repair"),
        }
    }

    fn venue_log(id: &str) -> Mechanism {
        Mechanism::Venue {
            listing: Agreement::of(Scoped::of(b"listing", id.as_bytes())),
        }
    }

    /// The key an entry is filed under in a registry: its one part after its length.
    fn filed(registry: &str, part: &str) -> EntryKey {
        let identifier = format!("{}:{}", part.len(), part);
        EntryKey {
            id: Scoped::of(registry.as_bytes(), identifier.as_bytes()),
            at_utc: Opt::None,
            seq: Opt::None,
        }
    }

    fn the_level(id: &str) -> Read {
        Read::Some {
            mechanism: venue_log(id),
            key: filed("levels", id),
        }
    }

    fn the_refusal(id: &str, act: &str) -> Read {
        Read::Some {
            mechanism: venue_log(id),
            key: filed("refusals", act),
        }
    }

    /// The reason of the one refusal a reply fixes.
    fn fixed_reason(reply: &Reply) -> Option<Vec<u8>> {
        match reply {
            Reply::Fixed { entries } => {
                assert!(entries.len() == 1);
                match &entries[0].written {
                    Entry::Venue { listing: _, entry } => match entry {
                        VenueEntry::Refusal { reason, .. } => Some(reason.bytes().to_vec()),
                        VenueEntry::BookSnapshot { .. }
                        | VenueEntry::LevelNow { .. }
                        | VenueEntry::LevelChange { .. }
                        | VenueEntry::RowInserted { .. }
                        | VenueEntry::RowUpdated { .. }
                        | VenueEntry::RowDeleted { .. }
                        | VenueEntry::Trade { .. }
                        | VenueEntry::Fill { .. }
                        | VenueEntry::InterestStep { .. }
                        | VenueEntry::ListingTerms { .. }
                        | VenueEntry::AgreementTerms { .. }
                        | VenueEntry::Attestation { .. }
                        | VenueEntry::InterestState { .. }
                        | VenueEntry::Alias { .. }
                        | VenueEntry::BookHidden { .. }
                        | VenueEntry::RowsReset { .. } => panic!("the entry is a refusal"),
                    },
                    Entry::Publisher { .. }
                    | Entry::Power { .. }
                    | Entry::Rail { .. }
                    | Entry::Keeper { .. }
                    | Entry::Issuer { .. }
                    | Entry::Parties { .. } => panic!("the entry is a venue's"),
                }
            }
            Reply::Book { .. } => panic!("a read of a log's entry is answered with no book"),
            Reply::NotFixed { .. } => None,
        }
    }

    fn wants_coverage(reply: &Reply) -> bool {
        matches!(
            reply,
            Reply::NotFixed {
                wants: Wanted::Coverage { .. }
            }
        )
    }

    /// A statement is constitutive where its speaker writes the log it is about, and reportive
    /// where another does or where no writer is established. Who writes a log is said of a
    /// kind of log in a registry: the keeper of the accounts in a registry is not thereby the
    /// venue of the listings in it.
    #[test]
    fn a_statement_s_force_is_who_speaks_against_who_writes() {
        let forces_under = |known: super::Writers| {
            let seen = View::under(descriptions(), known, Terms::none());
            let (seen, venue) =
                applied(seen, arrived(0, "the venue's feed", a_level("KXBTC", "7")));
            let (_, relay) = applied(seen, arrived(1, "a relay's feed", a_level("KXBTC", "7")));
            (forces(&venue), forces(&relay))
        };
        let constitutive = vec![Force::Constitutive];
        let reportive = vec![Force::Reportive];
        assert!(forces_under(the_venue_writes_its_books()) == (constitutive, reportive.clone()));
        let none = writers(Vec::new()).expect("no statement");
        assert!(forces_under(none) == (reportive.clone(), reportive.clone()));
        let keeper = writers(vec![venue_writes(LogKind::Keeper)]).expect("one statement");
        assert!(forces_under(keeper) == (reportive.clone(), reportive));
    }

    /// What a record establishes is handed back whole, and the view keeps the record of
    /// obligations and not market data.
    #[test]
    fn the_view_keeps_obligations_and_not_market_data() {
        let seen = View::under(descriptions(), the_venue_writes_its_books(), Terms::none());
        let (seen, level) = applied(seen, arrived(0, "the venue's feed", a_level("KXBTC", "7")));
        assert!(forces(&level) == [Force::Constitutive]);
        assert!(wants_coverage(&seen.reply(&the_level("KXBTC"))));
        let refused = a_refusal("KXBTC", "buy 1", "no funds");
        let (seen, refusal) = applied(seen, arrived(1, "the venue's refusals", refused));
        assert!(forces(&refusal) == [Force::Constitutive]);
        assert!(
            fixed_reason(&seen.reply(&the_refusal("KXBTC", "buy 1"))) == Some(b"no funds".to_vec())
        );
    }

    /// A read under a key is fixed by one constitutive entry there. A relay's statement fixes
    /// nothing, a key nothing was stated under is not fixed, a key is read in the log asked,
    /// and no range is read whole without coverage.
    #[test]
    fn one_constitutive_statement_fixes_the_read_of_its_key() {
        let seen = View::under(descriptions(), the_venue_writes_its_books(), Terms::none());
        let by_the_venue = a_refusal("KXBTC", "buy 1", "no funds");
        let seen = after(seen, arrived(0, "the venue's refusals", by_the_venue));
        let by_a_relay = a_refusal("KXETH", "buy 2", "no funds");
        let seen = after(seen, arrived(1, "a relay's refusals", by_a_relay));
        assert!(
            fixed_reason(&seen.reply(&the_refusal("KXBTC", "buy 1"))) == Some(b"no funds".to_vec())
        );
        assert!(wants_coverage(&seen.reply(&the_refusal("KXETH", "buy 2"))));
        assert!(wants_coverage(&seen.reply(&the_refusal("KXBTC", "buy 3"))));
        let other_log = Read::Some {
            mechanism: venue_log("KXETH"),
            key: filed("refusals", "buy 1"),
        };
        assert!(wants_coverage(&seen.reply(&other_log)));
        let whole = Read::Whole {
            mechanism: venue_log("KXBTC"),
            range: Range {
                registry: Opt::Some {
                    value: held("refusals"),
                },
                through: Opt::None,
                list: Opt::None,
            },
        };
        assert!(wants_coverage(&seen.reply(&whole)));
    }

    /// Two constitutive statements that disagree under one key fix neither: what would fix it
    /// is the writer's read-back. The same entry stated twice is one entry.
    #[test]
    fn two_statements_that_disagree_fix_nothing() {
        let twice = |second: &str| {
            let seen = View::under(descriptions(), the_venue_writes_its_books(), Terms::none());
            let first = a_refusal("KXBTC", "buy 1", "no funds");
            let seen = after(seen, arrived(0, "the venue's refusals", first));
            let again = a_refusal("KXBTC", "buy 1", second);
            after(seen, arrived(1, "the venue's refusals", again))
        };
        let agreed = twice("no funds");
        assert!(
            fixed_reason(&agreed.reply(&the_refusal("KXBTC", "buy 1")))
                == Some(b"no funds".to_vec())
        );
        let disagreed = twice("halted");
        assert!(matches!(
            disagreed.reply(&the_refusal("KXBTC", "buy 1")),
            Reply::NotFixed {
                wants: Wanted::ReadBack { .. }
            }
        ));
    }

    /// A record extends the view only where it is the next one, at the cut. One at or before a
    /// record applied gives the view back as it was, and so does one past the cut, which would
    /// leave the records before it unapplied.
    #[test]
    fn a_record_extends_the_view_only_as_the_next() {
        let seen = View::under(descriptions(), the_venue_writes_its_books(), Terms::none());
        let ahead = arrived(5, "the venue's feed", a_level("KXBTC", "7"));
        let seen = match seen.apply(ahead) {
            Applied::Ahead { as_it_was } => as_it_was,
            Applied::After { .. } | Applied::NotAfter { .. } => {
                panic!("a record past the cut does not extend the prefix")
            }
        };
        assert!(*seen.next() == Mag::zero());
        let seen = after(seen, arrived(0, "the venue's feed", a_level("KXBTC", "7")));
        assert!(*seen.next() == Mag::from_u64(1));
        let again = arrived(0, "the venue's feed", a_level("KXBTC", "8"));
        let seen = match seen.apply(again) {
            Applied::NotAfter { as_it_was } => as_it_was,
            Applied::After { .. } | Applied::Ahead { .. } => {
                panic!("a record at one applied does not extend the prefix")
            }
        };
        assert!(*seen.next() == Mag::from_u64(1));
        let seen = after(seen, arrived(1, "the venue's feed", a_level("KXBTC", "8")));
        assert!(*seen.next() == Mag::from_u64(2));
    }

    /// What a record establishes is usable from the cut just after it, and a read at that cut
    /// is fixed by it.
    #[test]
    fn an_assertion_is_usable_from_the_cut_after_its_record() {
        let refused = a_refusal("KXBTC", "buy 1", "no funds");
        let (seen, gave) = applied(
            View::under(descriptions(), the_venue_writes_its_books(), Terms::none()),
            arrived(0, "the venue's refusals", refused),
        );
        assert!(held_of(&gave)[0].usable_from() == Mag::from_u64(1));
        assert!(*seen.next() == Mag::from_u64(1));
        assert!(fixed_reason(&seen.reply(&the_refusal("KXBTC", "buy 1"))).is_some());
    }

    /// A record whose frame is not as described establishes nothing and is a repair owed,
    /// with its position and the description that was read. The prefix still holds it.
    #[test]
    fn a_frame_not_as_described_is_a_repair_owed() {
        let unknown = Projected::Tree {
            root: Node::Object {
                members: vec![Member {
                    key: held("id"),
                    value: text("KXBTC"),
                }],
            },
        };
        let (seen, gave) = applied(
            View::under(descriptions(), the_venue_writes_its_books(), Terms::none()),
            arrived(0, "the venue's feed", unknown),
        );
        assert!(*owed_by(&gave).position() == Mag::zero());
        assert!(matches!(
            owed_by(&gave).reading(),
            Reading::Row { index: 0 }
        ));
        assert!(*seen.next() == Mag::from_u64(1));
        let (_, gave) = applied(
            seen,
            arrived(1, "an undescribed feed", a_level("KXBTC", "7")),
        );
        assert!(matches!(owed_by(&gave).reading(), Reading::Channel));
    }

    /// A kind of log in a registry has one writer: two statements of it are not who writes, and
    /// neither is a statement that cites no passage making its party the writer.
    #[test]
    fn a_kind_of_log_in_a_registry_has_one_writer() {
        let mut uncited = venue_writes(LogKind::Venue);
        uncited.by = Vec::new();
        assert!(writers(vec![uncited]).is_none());
        assert!(writers(vec![
            venue_writes(LogKind::Venue),
            venue_writes(LogKind::Venue)
        ])
        .is_none());
        assert!(writers(vec![
            venue_writes(LogKind::Venue),
            venue_writes(LogKind::Keeper)
        ])
        .is_some());
    }

    /// The record of obligations stays balanced as a thousand keys are filed in ascending
    /// order, each key is found where it was filed, the same entry again is one entry, and
    /// another entry under its key is two that disagree.
    #[test]
    fn the_record_of_obligations_is_kept_by_its_keys() {
        let entry = |act: usize| {
            let named = format!("{act:04}");
            Occurrence {
                key: filed("refusals", &named),
                written: Entry::Venue {
                    listing: Agreement::of(Scoped::of(b"listing", b"KXBTC")),
                    entry: VenueEntry::Refusal {
                        causing_act: Scoped::of(b"acts", named.as_bytes()),
                        code: held("refused"),
                        reason: held("no funds"),
                    },
                },
            }
        };
        let place = |one: &Occurrence| place_of(&one.written.mechanism(), &one.key);
        let mut kept: Map<Entered> = Map::Empty;
        for act in 0..1000 {
            let one = entry(act);
            kept = kept_with(kept, place(&one), one, Mag::zero(), Opt::None);
        }
        assert!(height_of(&kept) <= 14);
        for act in [0, 1, 499, 998, 999] {
            assert!(matches!(
                under_place(&kept, &place(&entry(act))),
                Under::One { .. }
            ));
        }
        assert!(matches!(
            under_place(&kept, &place(&entry(1000))),
            Under::Nothing
        ));
        let again = entry(7);
        let kept = kept_with(kept, place(&again), again, Mag::from_u64(1), Opt::None);
        assert!(matches!(
            under_place(&kept, &place(&entry(7))),
            Under::One { .. }
        ));
        let mut other = entry(7);
        other.written = Entry::Venue {
            listing: Agreement::of(Scoped::of(b"listing", b"KXBTC")),
            entry: VenueEntry::Refusal {
                causing_act: Scoped::of(b"acts", b"0007"),
                code: held("refused"),
                reason: held("halted"),
            },
        };
        let kept = kept_with(kept, place(&other), other, Mag::from_u64(2), Opt::None);
        assert!(matches!(under_place(&kept, &place(&entry(7))), Under::Two));
        assert!(height_of(&kept) <= 14);
    }

    /// Two entries are filed in one place exactly where their logs and keys are one.
    #[test]
    fn two_places_are_one_only_where_their_logs_and_keys_are_one() {
        let venue = |code: &[u8]| Mechanism::Venue {
            listing: Agreement::of(Scoped::of(b"listing", code)),
        };
        let key = |registry: &[u8], code: &[u8]| EntryKey {
            id: Scoped::of(registry, code),
            at_utc: Opt::None,
            seq: Opt::None,
        };
        let one = place_of(&venue(b"A"), &key(b"refusalsX", b"1"));
        let other = place_of(&venue(b"Arefusals"), &key(b"X", b"1"));
        assert!(one != other);
        let publisher = |party: &[u8], registry: &[u8], quantity: &[u8]| Mechanism::Publisher {
            party: crate::name::Party::of(Scoped::of(b"P", party)),
            quantity: crate::name::Quantity::of(Scoped::of(registry, quantity)),
        };
        let one = place_of(&publisher(b"A\x00B", b"Q", b"x"), &key(b"r", b"1"));
        let other = place_of(&publisher(b"A", b"B", b"Q\x00x"), &key(b"r", b"1"));
        assert!(one != other);
        let same = place_of(&venue(b"A"), &key(b"refusalsX", b"1"));
        assert!(place_of(&venue(b"A"), &key(b"refusalsX", b"1")) == same);
    }

    // A book's extent, and a hidden book.

    /// A list of a book's levels, each element a price and a quantity.
    fn levels_list() -> Shape {
        Shape::List {
            element: Box::new(Group {
                shape: Shape::Tuple {
                    parts: vec![
                        number(Measure::SubjectPrice),
                        number(Measure::SubjectQuantity),
                    ],
                },
                instants: Vec::new(),
            }),
        }
    }

    /// The levels of a side: the elements of one of the root's lists.
    fn side_from(list: usize) -> Levels {
        Levels::List {
            list,
            when: Condition::Always,
            each: LevelSlots {
                price: the_number(0),
                qty: the_number(1),
            },
        }
    }

    /// A row of a venue's book feed: the listing, and the frame's number in the venue's sequence of
    /// deliveries, with the members given, establishing the entry given.
    fn a_book_row(members: Vec<Part>, entry: VenueTemplate) -> Description {
        let seq = token(Binding::Count {
            written: Written::Text,
            exponents: Exponents::None,
        });
        let mut all = vec![always("id", key_of("listing")), always("seq", seq)];
        all.extend(members);
        Description {
            message: Group {
                shape: Shape::Object {
                    members: all,
                    additional: Additional::Absent,
                },
                instants: Vec::new(),
            },
            outputs: vec![Output {
                changes: Opt::None,
                sequence: Opt::Some {
                    value: SequenceSlot {
                        subscription: Opt::None,
                        number: Opt::Some {
                            value: CountAt { out: 0, at: 0 },
                        },
                    },
                },
                by: vec![passage()],
                scope: Vec::new(),
                condition: Condition::Always,
                key: Key {
                    registry: held("books"),
                    first: KeyAt { out: 0, at: 0 },
                    more: Vec::new(),
                    at: Opt::None,
                    seq: Opt::None,
                },
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry,
                },
            }],
            request: Opt::None,
        }
    }

    /// A venue's three feeds of its books: its snapshots, stated to this extent; its statements of
    /// one level as it now rests; and its statements that it hides a book. Every frame is numbered
    /// in one sequence, on one stream.
    fn book_feeds(extent: BookExtent) -> Descriptions {
        let channel = |name: &str, row: usize| Channel {
            flow: received(name),
            party: code("party", "the venue"),
            telling: Telling::Row { row },
            answers: false,
        };
        let protocol = || NameSlot::Stated {
            code: code("protocol", "a book"),
        };
        in_force(
            vec![
                channel("the venue's books", 0),
                channel("the venue's levels", 1),
                channel("the venue's hidden books", 2),
            ],
            vec![
                a_book_row(
                    vec![always("bids", levels_list()), always("asks", levels_list())],
                    VenueTemplate::BookSnapshot {
                        protocol: protocol(),
                        bids: side_from(0),
                        asks: side_from(1),
                        extent: ExtentSlot::Stated { extent },
                    },
                ),
                a_book_row(
                    vec![
                        always("price", number(Measure::SubjectPrice)),
                        always("qty", number(Measure::SubjectQuantity)),
                    ],
                    VenueTemplate::LevelNow {
                        protocol: protocol(),
                        side: SideSlot::Stated { side: Side::Buy },
                        price: the_number(0),
                        qty: the_number(1),
                    },
                ),
                a_book_row(
                    Vec::new(),
                    VenueTemplate::BookHidden {
                        protocol: protocol(),
                    },
                ),
            ],
        )
        .expect("the descriptions are in force")
    }

    /// A frame of a listing's book feed, numbered so, with the members given.
    fn numbered(id: &str, seq: &str, more: Vec<Member>) -> Projected {
        let mut members = vec![
            Member {
                key: held("id"),
                value: text(id),
            },
            Member {
                key: held("seq"),
                value: text(seq),
            },
        ];
        members.extend(more);
        Projected::Tree {
            root: Node::Object { members },
        }
    }

    fn a_level_pair(price: &str, qty: &str) -> Node {
        Node::Array {
            items: vec![text(price), text(qty)],
        }
    }

    /// A snapshot: 5 bid at 0.40, 7 offered at 0.45.
    fn a_book(id: &str, seq: &str) -> Projected {
        numbered(
            id,
            seq,
            vec![
                Member {
                    key: held("bids"),
                    value: Node::Array {
                        items: vec![a_level_pair("0.40", "5")],
                    },
                },
                Member {
                    key: held("asks"),
                    value: Node::Array {
                        items: vec![a_level_pair("0.45", "7")],
                    },
                },
            ],
        )
    }

    /// The bid at 0.40 as it now rests: 9.
    fn nine_bid_at_forty(id: &str, seq: &str) -> Projected {
        numbered(
            id,
            seq,
            vec![
                Member {
                    key: held("price"),
                    value: text("0.40"),
                },
                Member {
                    key: held("qty"),
                    value: text("9"),
                },
            ],
        )
    }

    fn the_book(id: &str) -> Read {
        Read::Book {
            listing: Agreement::of(Scoped::of(b"listing", id.as_bytes())),
            protocol: Protocol::of(Scoped::of(b"protocol", b"a book")),
        }
    }

    /// The venue's entry of the latest statement a read of a book is answered with, where it is
    /// answered with one.
    fn shown(reply: &Reply) -> Option<VenueEntry> {
        match reply {
            Reply::Book { carried, now: _ } => match &carried[0].entry.written {
                Entry::Venue { listing: _, entry } => Some(entry.clone()),
                Entry::Publisher { .. }
                | Entry::Power { .. }
                | Entry::Rail { .. }
                | Entry::Keeper { .. }
                | Entry::Issuer { .. }
                | Entry::Parties { .. } => None,
            },
            Reply::Fixed { .. } | Reply::NotFixed { .. } => None,
        }
    }

    /// What rests at the best bid of a book a read is fixed by.
    fn best_bid_qty(entry: &Option<VenueEntry>) -> Option<Q> {
        if let Some(VenueEntry::BookSnapshot { bids, .. }) = entry {
            bids.first().map(|level| level.qty.clone())
        } else {
            None
        }
    }

    /// A venue that gives only the top of its book states each side through its last level, and a
    /// statement of one level cannot be placed on such a book: the level may lie beyond the last
    /// one stated. So the book is not known from that statement until the venue states it again.
    /// On a book the venue states whole, the same records fold.
    #[test]
    fn a_level_cannot_be_folded_into_a_book_given_only_to_its_top() {
        let run = |extent: BookExtent| {
            let seen = View::under(
                book_feeds(extent),
                the_venue_writes_its_books(),
                Terms::none(),
            );
            let seen = after(seen, arrived(0, "the venue's books", a_book("KXBTC", "1")));
            let before = shown(&seen.reply(&the_book("KXBTC")));
            let level = nine_bid_at_forty("KXBTC", "2");
            let seen = after(seen, arrived(1, "the venue's levels", level));
            (before, seen.reply(&the_book("KXBTC")))
        };
        let (before, after_level) = run(BookExtent::Top);
        assert!(
            matches!(
                before,
                Some(VenueEntry::BookSnapshot {
                    extent: BookExtent::Top,
                    ..
                })
            ),
            "the top of a book was not read as the venue stated it"
        );
        assert!(
            wants_coverage(&after_level),
            "a level was folded into a book the venue gives only the top of"
        );
        let (_, whole) = run(BookExtent::Whole);
        let folded = shown(&whole);
        assert!(matches!(
            folded,
            Some(VenueEntry::BookSnapshot {
                extent: BookExtent::Whole,
                ..
            })
        ));
        assert!(
            best_bid_qty(&folded) == Some(Q::from_u64(9)),
            "the level was not folded into the book the venue states whole"
        );
    }

    /// A venue's statement that it hides a book is a fact the view holds: a read of the book is fixed
    /// by that statement, apart from a book of no levels and from a book no run covers, until the
    /// venue states the book again.
    #[test]
    fn a_hidden_book_is_the_venue_s_statement_until_it_shows_the_book_again() {
        let seen = View::under(
            book_feeds(BookExtent::Whole),
            the_venue_writes_its_books(),
            Terms::none(),
        );
        let seen = after(seen, arrived(0, "the venue's books", a_book("KXBTC", "1")));
        assert!(matches!(
            shown(&seen.reply(&the_book("KXBTC"))),
            Some(VenueEntry::BookSnapshot { .. })
        ));
        let hidden = numbered("KXBTC", "2", Vec::new());
        let seen = after(seen, arrived(1, "the venue's hidden books", hidden));
        assert!(
            matches!(
                shown(&seen.reply(&the_book("KXBTC"))),
                Some(VenueEntry::BookHidden { .. })
            ),
            "a hidden book was read as other than the venue's statement that it hides it"
        );
        let seen = after(seen, arrived(2, "the venue's books", a_book("KXBTC", "3")));
        assert!(
            matches!(
                shown(&seen.reply(&the_book("KXBTC"))),
                Some(VenueEntry::BookSnapshot { .. })
            ),
            "the book the venue stated again was not read"
        );
    }

    /// A millisecond, as a step a source reports instants in.
    fn a_millisecond() -> Precision {
        Precision::of(PosMag::from_u64(1_000_000).expect("a millisecond is not zero"))
    }

    /// A venue's statements of the top of a listing's book, each at the instant it names in
    /// milliseconds and numbered in no sequence, on a channel each of whose frames answers a request
    /// the desk sent or on one whose origin sends unasked, its output saying this of how its stream
    /// states the book's later changes; where these are in force.
    fn tops(answers: bool, changes: Opt<Changes>) -> Option<Descriptions> {
        in_force(
            vec![Channel {
                flow: received("the venue's tops"),
                party: code("party", "the venue"),
                telling: Telling::Row { row: 0 },
                answers,
            }],
            vec![Description {
                message: Group {
                    shape: Shape::Object {
                        members: vec![
                            always("id", key_of("listing")),
                            always(
                                "at",
                                number(Measure::Stated {
                                    numerator: StatedDimension::Count,
                                    denominator: Opt::None,
                                }),
                            ),
                            always("bids", levels_list()),
                            always("asks", levels_list()),
                        ],
                        additional: Additional::Absent,
                    },
                    instants: vec![Instant {
                        clock: code("clock", "the venue"),
                        precision: a_millisecond(),
                        made: Made::Count {
                            count: NumberAt { out: 0, at: 0 },
                            step: a_millisecond(),
                        },
                    }],
                },
                outputs: vec![Output {
                    changes,
                    sequence: Opt::None,
                    by: vec![passage()],
                    scope: Vec::new(),
                    condition: Condition::Always,
                    key: Key {
                        registry: held("tops"),
                        first: KeyAt { out: 0, at: 0 },
                        more: Vec::new(),
                        at: Opt::Some {
                            value: InstantAt { out: 0, at: 0 },
                        },
                        seq: Opt::None,
                    },
                    valid: Opt::None,
                    written: Template::Venue {
                        listing: NameSlot::At {
                            key: KeyAt { out: 0, at: 0 },
                        },
                        entry: VenueTemplate::BookSnapshot {
                            protocol: NameSlot::Stated {
                                code: code("protocol", "a book"),
                            },
                            bids: side_from(0),
                            asks: side_from(1),
                            extent: ExtentSlot::Stated {
                                extent: BookExtent::Top,
                            },
                        },
                    },
                }],
                request: Opt::None,
            }],
        )
    }

    /// A venue's statement that its stream sends each later change of a book.
    fn every() -> Opt<Changes> {
        Opt::Some {
            value: Changes::Every {
                by: vec![passage()],
            },
        }
    }

    /// A second, as a step of a venue's schedule.
    fn a_second() -> Precision {
        Precision::of(PosMag::from_u64(1_000_000_000).expect("a second is not zero"))
    }

    /// A venue's statement that its stream sends a book's changes of each second combined, at the
    /// second's end.
    fn each_second() -> Opt<Changes> {
        Opt::Some {
            value: Changes::Conflated {
                step: a_second(),
                by: vec![passage()],
            },
        }
    }

    /// A frame of the venue's tops on a stream of the tape, written by the first run at a reading
    /// of its clock.
    fn on_stream(position: u64, stream: u64, ns: u64, frame: Projected) -> Arrived {
        Arrived::from_delivered(
            Mag::from_u64(position),
            received("the venue's tops"),
            Opt::Some {
                value: Mag::from_u64(stream),
            },
            read_at(ns),
            run_on(1, first_boot()),
            Opt::None,
            Opt::None,
            frame,
        )
    }

    /// A view of the venue's tops whose output says this of its stream's later changes, after one
    /// statement of KXBTC's top, on stream 4 at reading 10.
    fn a_top_stated(changes: Opt<Changes>) -> View {
        let described = tops(false, changes).expect("the descriptions are in force");
        let seen = View::under(described, the_venue_writes_its_books(), Terms::none());
        after(seen, on_stream(0, 4, 10, a_top("1796608977309")))
    }

    /// The top of KXBTC's book at a millisecond: 5 bid at 0.40, 7 offered at 0.45.
    fn a_top(at: &str) -> Projected {
        a_top_of("KXBTC", at)
    }

    /// The top of a listing's book at a millisecond: 5 bid at 0.40, 7 offered at 0.45.
    fn a_top_of(id: &str, at: &str) -> Projected {
        Projected::Tree {
            root: Node::Object {
                members: vec![
                    Member {
                        key: held("id"),
                        value: text(id),
                    },
                    Member {
                        key: held("at"),
                        value: text(at),
                    },
                    Member {
                        key: held("bids"),
                        value: Node::Array {
                            items: vec![a_level_pair("0.40", "5")],
                        },
                    },
                    Member {
                        key: held("asks"),
                        value: Node::Array {
                            items: vec![a_level_pair("0.45", "7")],
                        },
                    },
                ],
            },
        }
    }

    /// Whether a stream carries a statement of a book past its instant is the venue's to say: a
    /// statement whose output says nothing of how its stream states later changes is the book at
    /// its instant, and no read of the book now reads it. Where the venue says its stream sends each
    /// change, the statement is carried by its path; where it says the changes of each second are
    /// combined, the path is given with that step.
    #[test]
    fn a_statement_is_carried_only_where_its_output_says_how_its_stream_states_later_changes() {
        let unsaid = a_top_stated(Opt::None).reply(&the_book("KXBTC"));
        assert!(
            wants_coverage(&unsaid),
            "a statement whose output says nothing of its stream's later changes was read as the \
             book now"
        );
        match a_top_stated(every()).reply(&the_book("KXBTC")) {
            Reply::Book { carried, now } => {
                assert_eq!(carried.len(), 1, "one kind of statement was read as two");
                assert!(
                    matches!(
                        &carried[0].entry.written,
                        Entry::Venue {
                            listing: _,
                            entry: VenueEntry::BookSnapshot {
                                extent: BookExtent::Top,
                                ..
                            }
                        }
                    ),
                    "the statement carried is not the venue's top"
                );
                let paths = &carried[0].delivered;
                assert_eq!(
                    paths.len(),
                    1,
                    "the statement was carried by other than its path"
                );
                assert!(
                    paths[0].stream == Mag::from_u64(4)
                        && matches!(paths[0].subscription, Opt::None)
                        && paths[0].reading == Mag::from_u64(10)
                        && matches!(paths[0].conflated, Opt::None),
                    "the path is not the statement's stream at its delivery"
                );
                assert!(
                    now == Mag::from_u64(10),
                    "the run's clock is not its reading"
                );
            }
            Reply::Fixed { .. } | Reply::NotFixed { .. } => {
                panic!("a statement its venue says its stream sends each change of was not carried")
            }
        }
        match a_top_stated(each_second()).reply(&the_book("KXBTC")) {
            Reply::Book { carried, now: _ } => assert!(
                carried[0].delivered[0].conflated == Opt::Some { value: a_second() },
                "the venue's step was not given with the path it combines changes on"
            ),
            Reply::Fixed { .. } | Reply::NotFixed { .. } => {
                panic!("a statement its venue says its stream conflates was not carried")
            }
        }
    }

    /// A frame that answers a request the desk sent states what was asked and nothing after it, so
    /// no row of a channel whose frames answer requests may say its stream states a book's later
    /// changes: such descriptions are not in force. The controls: the same row saying nothing of
    /// it there, and saying it on a channel whose origin sends unasked.
    #[test]
    fn no_channel_whose_frames_answer_requests_says_its_stream_carries_a_book() {
        assert!(
            tops(true, every()).is_none(),
            "a channel whose frames answer requests was let say its stream carries a book"
        );
        assert!(tops(true, Opt::None).is_some());
        assert!(tops(false, every()).is_some());
    }

    /// A carried book is given with the greatest reading of a frame delivered on its path, which
    /// any frame on the path is, whatever it states; a frame on another stream is no delivery on
    /// it. Beside it goes the greatest reading of the run's clock, which a record that is no frame
    /// moves too. The view states the two and judges nothing of the gap.
    #[test]
    fn a_carried_book_gives_its_path_s_latest_delivery_and_the_run_s_clock() {
        let seen = a_top_stated(every());
        let seen = after(
            seen,
            on_stream(1, 4, 20, a_top_of("KXETH", "1796608977400")),
        );
        let seen = after(
            seen,
            on_stream(2, 5, 30, a_top_of("KXSOL", "1796608977500")),
        );
        let (seen, _) = advanced_by(seen, unframed(3, 35, run_on(1, first_boot()), false));
        match seen.reply(&the_book("KXBTC")) {
            Reply::Book { carried, now } => {
                assert!(
                    carried[0].delivered[0].reading == Mag::from_u64(20),
                    "the path's latest delivery is not the latest frame on it"
                );
                assert!(
                    now == Mag::from_u64(35),
                    "the run's clock is not the greatest reading its records bear"
                );
            }
            Reply::Fixed { .. } | Reply::NotFixed { .. } => panic!("the book was not carried"),
        }
    }

    /// One appender writes a tape at a time, so the first record of a later run proves every
    /// earlier run over, stopped or not, and every path it held ended: a book they carried is no
    /// longer carried. The control: a record of the same run leaves it carried.
    #[test]
    fn a_later_run_s_first_record_ends_every_path_of_the_runs_before_it() {
        let (same_run, _) = advanced_by(
            a_top_stated(every()),
            unframed(1, 20, run_on(1, first_boot()), false),
        );
        assert!(
            matches!(same_run.reply(&the_book("KXBTC")), Reply::Book { .. }),
            "a record of the run that holds the path ended it"
        );
        let (later_run, _) = advanced_by(
            a_top_stated(every()),
            unframed(1, 20, run_on(2, first_boot()), true),
        );
        assert!(
            wants_coverage(&later_run.reply(&the_book("KXBTC"))),
            "a path of a run before the one that began still carried a book"
        );
    }

    // The desk's acts.

    fn desk() -> Desk {
        Desk {
            instructs_on: held("the desk's instructions"),
            sends_on: held("the custodian's statements"),
        }
    }

    fn a_desk_s_view() -> View {
        View::of_desk(
            descriptions(),
            the_venue_writes_its_books(),
            the_terms(),
            desk(),
        )
        .expect("no description is of the desk's channels")
    }

    fn digest(id: u8) -> Digest {
        Digest::from_bytes(&[id; 32]).expect("32 bytes are a digest")
    }

    fn on(clock: BootClock, last: u64) -> Deadline {
        Deadline {
            clock,
            last: Mag::from_u64(last),
        }
    }

    /// The run's first connection to the origin's server.
    fn the_connection() -> Connection {
        Connection {
            server: held("an origin's server"),
            ordinal: Mag::zero(),
        }
    }

    /// What the desk sends the venue on one of its channels, as the desk instructs it: the method
    /// alone, under no credential, on the run's first connection to the origin's server.
    fn sending(channel: &str) -> Intent {
        Intent {
            origin: held("an origin"),
            channel: held(channel),
            credential: Opt::None,
            connection: the_connection(),
            frame: Node::Object {
                members: vec![Member {
                    key: held("method"),
                    value: text("GET"),
                }],
            },
        }
    }

    /// A read of the venue's balances, which only informs and costs nothing.
    fn a_read_act() -> Intent {
        sending("the venue's balances")
    }

    fn instructing(act: Intent, deadline: Deadline) -> Instruction {
        Instruction {
            follows: Opt::None,
            act,
            claim: Claim::Informs,
            deadline,
        }
    }

    /// A read of the venue's balances, to be committed by a reading of the first boot's clock.
    fn a_read(last: u64) -> Instruction {
        instructing(a_read_act(), on(first_boot(), last))
    }

    /// The desk's instruction at a place on the tape, written by a run at `ns` on its clock,
    /// called by this digest.
    fn instructed_by(
        position: u64,
        ns: u64,
        writer: Writer,
        id: u8,
        instruction: &Instruction,
    ) -> Arrived {
        record(
            position,
            Flow::Stated {
                channel: held("the desk's instructions"),
            },
            ns,
            writer,
            Opt::Some { value: digest(id) },
            Projected::Tree {
                root: instruction_to(instruction),
            },
        )
    }

    /// The same, written by the tape's first run, on the first boot.
    fn instructed(position: u64, ns: u64, id: u8, instruction: &Instruction) -> Arrived {
        instructed_by(position, ns, run_on(1, first_boot()), id, instruction)
    }

    /// A statement of the custodian's at a place on the tape, written by a run at `ns`.
    fn custody_by(position: u64, ns: u64, writer: Writer, statement: Custody) -> Arrived {
        record(
            position,
            Flow::Stated {
                channel: held("the custodian's statements"),
            },
            ns,
            writer,
            Opt::None,
            Projected::Tree {
                root: custody_to(&statement),
            },
        )
    }

    /// The same, written by the tape's first run, stamping on a clock.
    fn custody(position: u64, ns: u64, clock: BootClock, statement: Custody) -> Arrived {
        custody_by(position, ns, run_on(1, clock), statement)
    }

    fn a_tie(id: u8) -> Custody {
        Custody::Tie {
            tie: Tie {
                instruction: digest(id),
                key: Opt::None,
            },
        }
    }

    fn an_attempt(id: u8, before: u64) -> Custody {
        Custody::Attempt {
            attempt: Attempt {
                instruction: digest(id),
                stream: Mag::from_u64(3),
                before: Mag::from_u64(before),
                returned: Returned::Whole {
                    after: Mag::from_u64(before + 40),
                },
            },
        }
    }

    fn a_withhold(id: u8, why: Why) -> Custody {
        Custody::Withhold {
            withhold: Withhold {
                instruction: digest(id),
                why,
            },
        }
    }

    /// A frame of the world read at `ns` on a clock: it advances what the tape proves of time,
    /// and nothing of the desk's.
    fn world_at(position: u64, ns: u64, clock: BootClock) -> Arrived {
        record(
            position,
            received("the venue's feed"),
            ns,
            run_on(1, clock),
            Opt::None,
            a_level("KXBTC", "7"),
        )
    }

    fn judged(gave: &Gave) -> &Judged {
        match gave {
            Gave::Instructed { judged, .. } => judged,
            Gave::World { .. }
            | Gave::Tied { .. }
            | Gave::Attempted { .. }
            | Gave::Withheld { .. }
            | Gave::Holding { .. }
            | Gave::Opening { .. }
            | Gave::Word { .. }
            | Gave::Owed { .. } => panic!("the record is an instruction"),
        }
    }

    fn verdict(gave: &Gave) -> &Verdict {
        match gave {
            Gave::Tied { verdict, .. } => verdict,
            Gave::World { .. }
            | Gave::Instructed { .. }
            | Gave::Attempted { .. }
            | Gave::Withheld { .. }
            | Gave::Holding { .. }
            | Gave::Opening { .. }
            | Gave::Word { .. }
            | Gave::Owed { .. } => panic!("the record is a tie"),
        }
    }

    fn used(gave: &Gave) -> &Used {
        match gave {
            Gave::Attempted { used, .. } | Gave::Withheld { used, .. } => used,
            Gave::World { .. }
            | Gave::Instructed { .. }
            | Gave::Tied { .. }
            | Gave::Holding { .. }
            | Gave::Opening { .. }
            | Gave::Word { .. }
            | Gave::Owed { .. } => panic!("the record is a use of the right"),
        }
    }

    fn standing(seen: &View, id: u8) -> Option<Standing> {
        seen.act(&digest(id)).map(|entry| entry.standing())
    }

    /// A desk's view with the act of digest 11 admitted at reading 100, to be committed by
    /// reading 1,000 of the first boot's clock.
    fn admitted() -> View {
        let (seen, gave) = applied(a_desk_s_view(), instructed(0, 100, 11, &a_read(1_000)));
        assert!(matches!(judged(&gave), Judged::Admitted));
        seen
    }

    /// The same, and tied at reading 500, by a run that has not stated what it carries.
    fn eligible() -> View {
        let (seen, gave) = applied(admitted(), custody(1, 500, first_boot(), a_tie(11)));
        assert!(matches!(verdict(&gave), Verdict::Eligible { .. }));
        seen
    }

    /// What the tape's first run states it carries: the test's origin, under no credential.
    fn the_holding() -> Holding {
        Holding {
            origin: held("an origin"),
            credential: Opt::None,
        }
    }

    /// What the tape's first run states it opens: the act's connection, of the act's flow.
    fn the_opening() -> Opening {
        Opening {
            origin: held("an origin"),
            channel: held("the venue's balances"),
            connection: the_connection(),
        }
    }

    /// The act of digest 11 made eligible by a run that has stated it carries the act's origin and
    /// opens its connection: the holding at the tape's first record, the opening at its second,
    /// the instruction at reading 100, and the tie at reading 500.
    fn eligible_and_carried() -> View {
        let holding = Custody::Holding {
            holding: the_holding(),
        };
        let opening = Custody::Opening {
            opening: the_opening(),
        };
        let seen = after(a_desk_s_view(), custody(0, 50, first_boot(), holding));
        let seen = after(seen, custody(1, 60, first_boot(), opening));
        let (seen, gave) = applied(seen, instructed(2, 100, 11, &a_read(1_000)));
        assert!(matches!(judged(&gave), Judged::Admitted));
        let (seen, gave) = applied(seen, custody(3, 500, first_boot(), a_tie(11)));
        assert!(matches!(verdict(&gave), Verdict::Eligible { .. }));
        seen
    }

    /// An instruction is judged once, at its record: admitted where its claim's law holds of
    /// its act, and refused where it does not. The same bytes again are the act held, and any
    /// other bytes are another act.
    #[test]
    fn an_instruction_is_judged_once_at_its_record() {
        let seen = admitted();
        assert!(standing(&seen, 11) == Some(Standing::Admitted));
        assert!(seen.awaiting() == vec![digest(11)]);
        let (seen, gave) = applied(seen, instructed(1, 110, 11, &a_read(1_000)));
        assert!(matches!(judged(&gave), Judged::Again));
        let (seen, gave) = applied(seen, instructed(2, 120, 12, &a_read(1_000)));
        assert!(matches!(judged(&gave), Judged::Admitted));
        assert!(seen.awaiting() == vec![digest(11), digest(12)]);
        // A read the terms charge for, an order, which acts, a frame that writes a place the
        // desk does not write, and a frame of a flow no description is of, are each refused by
        // the one law there is.
        let by = || on(first_boot(), 1_000);
        let priced = instructing(sending("the venue's positions"), by());
        let (seen, gave) = applied(seen, instructed(3, 130, 13, &priced));
        assert!(matches!(judged(&gave), Judged::Refused { .. }));
        let order = instructing(sending("the venue's orders"), by());
        let (seen, gave) = applied(seen, instructed(4, 140, 14, &order));
        assert!(matches!(judged(&gave), Judged::Refused { .. }));
        let mut recorded = a_read_act();
        if let Node::Object { members } = &mut recorded.frame {
            members.push(Member {
                key: held("record"),
                value: Node::Number { bytes: held("5") },
            });
        }
        let (seen, gave) = applied(seen, instructed(5, 150, 15, &instructing(recorded, by())));
        assert!(matches!(judged(&gave), Judged::Refused { .. }));
        let undescribed = instructing(sending("the venue's trades"), by());
        let (seen, gave) = applied(seen, instructed(6, 160, 16, &undescribed));
        assert!(matches!(judged(&gave), Judged::Refused { .. }));
        assert!(standing(&seen, 13) == Some(Standing::Refused));
        assert!(seen.awaiting() == vec![digest(11), digest(12)]);
    }

    /// An instruction whose deadline is of another clock than its record's, or which the tape
    /// already proves over at its record, is kept by no one: no tie can ever make it eligible.
    #[test]
    fn an_instruction_that_cannot_be_met_is_kept_by_no_one() {
        let elsewhere = instructing(a_read_act(), on(clock_of("a host", "another boot"), 1_000));
        let (seen, gave) = applied(a_desk_s_view(), instructed(0, 100, 11, &elsewhere));
        assert!(matches!(judged(&gave), Judged::Unmeetable));
        assert!(seen.act(&digest(11)).is_none());
        // A record read at 2,000 is placed first; the instruction, read at 1,500, after it.
        let seen = after(a_desk_s_view(), world_at(0, 2_000, first_boot()));
        let (seen, gave) = applied(seen, instructed(1, 1_500, 12, &a_read(1_999)));
        assert!(matches!(judged(&gave), Judged::Unmeetable));
        // The control: a deadline the tape does not prove over.
        let (seen, gave) = applied(seen, instructed(2, 1_500, 13, &a_read(2_000)));
        assert!(matches!(judged(&gave), Judged::Admitted));
        assert!(seen.act(&digest(12)).is_none() && seen.act(&digest(13)).is_some());
    }

    /// `eligible_at_most_once`: a tie within the deadline makes the act eligible, and no later
    /// tie does anything to it.
    #[test]
    fn an_act_is_made_eligible_at_most_once() {
        let seen = eligible();
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
        assert!(seen.awaiting().is_empty());
        let (seen, gave) = applied(seen, custody(2, 600, first_boot(), a_tie(11)));
        assert!(matches!(verdict(&gave), Verdict::NotAwaited));
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
        // A tie of an act never instructed changes nothing.
        let (_, gave) = applied(seen, custody(3, 700, first_boot(), a_tie(99)));
        assert!(matches!(verdict(&gave), Verdict::NotAwaited));
    }

    /// A tie whose own reading is past the deadline, or of another clock, spends the act, and
    /// nothing is sent.
    #[test]
    fn a_tie_past_the_deadline_spends_the_act() {
        let (seen, gave) = applied(admitted(), custody(1, 1_001, first_boot(), a_tie(11)));
        assert!(matches!(verdict(&gave), Verdict::Late));
        // Spent and over, the act is read by no law and goes.
        assert!(seen.act(&digest(11)).is_none());
        let (_, gave) = applied(seen, custody(2, 900, first_boot(), a_tie(11)));
        assert!(matches!(verdict(&gave), Verdict::NotAwaited));
        // A tie read on another host's clock is not within a deadline of this one's.
        let elsewhere = clock_of("another host", "its boot");
        let (seen, gave) = applied(admitted(), custody(1, 500, elsewhere, a_tie(11)));
        assert!(matches!(verdict(&gave), Verdict::Late));
        assert!(standing(&seen, 11) == Some(Standing::Spent));
    }

    /// `expired_never_eligible`: an act awaiting a tie expires at the first record whose reading
    /// proves its deadline over, whatever the record is, and a tie placed after that makes it
    /// nothing, even one whose own reading was taken before the deadline.
    #[test]
    fn an_act_expires_at_the_first_record_that_proves_its_deadline_over() {
        let (seen, _, expired) = stepped(admitted(), world_at(1, 1_000, first_boot()));
        assert!(expired.is_empty());
        let (seen, _, expired) = stepped(seen, world_at(2, 1_001, first_boot()));
        assert!(expired == vec![digest(11)]);
        assert!(seen.act(&digest(11)).is_none());
        let (seen, gave) = applied(seen, custody(3, 900, first_boot(), a_tie(11)));
        assert!(matches!(verdict(&gave), Verdict::NotAwaited));
        // The same bytes again are kept by no one, since the tape proves their deadline over.
        let (_, gave) = applied(seen, instructed(4, 950, 11, &a_read(1_000)));
        assert!(matches!(judged(&gave), Judged::Unmeetable));
    }

    /// The beginning of a run on a later boot of the host proves the earlier boot's clocks
    /// ended, and every act still awaiting a tie on them expires at that cut. The beginning of a
    /// run on another host, a new run on the same boot, and a record that begins no run prove
    /// nothing of this clock.
    #[test]
    fn a_later_boot_ends_the_clocks_of_the_earlier() {
        let elsewhere = run_on(2, clock_of("another host", "a boot"));
        let (seen, expired) = advanced_by(admitted(), unframed(1, 5, elsewhere, true));
        assert!(expired.is_empty());
        let restarted = run_on(3, first_boot());
        let (seen, expired) = advanced_by(seen, unframed(2, 150, restarted, true));
        assert!(expired.is_empty());
        let later = run_on(4, clock_of("a host", "a later boot"));
        let (seen, expired) = advanced_by(seen, unframed(3, 5, later.clone(), false));
        assert!(expired.is_empty());
        assert!(standing(&seen, 11) == Some(Standing::Admitted));
        let (seen, expired) = advanced_by(seen, unframed(4, 6, later, true));
        assert!(expired == vec![digest(11)]);
        assert!(seen.act(&digest(11)).is_none());
    }

    /// A new boot ends every clock domain of the boot before it, whichever run read it last: an
    /// act awaiting a tie on one domain of boot B, then a run on another domain of B, then a run
    /// on boot C, expires at C's beginning.
    #[test]
    fn a_new_boot_ends_every_clock_of_the_boot_before_it() {
        let domain = |boot: &str, clock: &str| BootClock {
            host: held("a host"),
            boot: held(boot),
            clock: held(clock),
        };
        let native = domain("B", "CLOCK_BOOTTIME");
        let fetch = instructing(a_read_act(), on(native.clone(), 1_000_000));
        let seen = after(
            a_desk_s_view(),
            instructed_by(0, 100, run_on(1, native), 11, &fetch),
        );
        let shifted = run_on(2, domain("B", "CLOCK_BOOTTIME offset 3600000000000"));
        let (seen, expired) = advanced_by(seen, unframed(1, 5, shifted, true));
        assert!(expired.is_empty());
        assert!(standing(&seen, 11) == Some(Standing::Admitted));
        let next_boot = run_on(3, domain("C", "CLOCK_BOOTTIME"));
        let (seen, expired) = advanced_by(seen, unframed(2, 5, next_boot.clone(), true));
        assert!(expired == vec![digest(11)]);
        assert!(seen.act(&digest(11)).is_none());
        // The new boot's own clock is not ended by its beginning: an instruction on it, at its
        // next record, is admitted.
        let on_c = instructing(a_read_act(), on(domain("C", "CLOCK_BOOTTIME"), 1_000));
        let (_, gave) = applied(seen, instructed_by(3, 10, next_boot, 12, &on_c));
        assert!(matches!(judged(&gave), Judged::Admitted));
    }

    /// A record that is no frame (a part of a unit, the tape's own custody) moves the cut and time
    /// past it, so an act expires at that very record, live and replay alike.
    #[test]
    fn a_record_that_is_no_frame_advances_time() {
        let first = || run_on(1, first_boot());
        let (seen, expired) = advanced_by(admitted(), unframed(1, 1_000, first(), false));
        assert!(expired.is_empty());
        assert!(*seen.next() == Mag::from_u64(2));
        let (seen, expired) = advanced_by(seen, unframed(2, 1_001, first(), false));
        assert!(expired == vec![digest(11)]);
        assert!(seen.act(&digest(11)).is_none());
        let seen = match seen.advance(unframed(1, 5_000, first(), false)) {
            Advanced::NotAfter { as_it_was } => as_it_was,
            Advanced::After { .. } | Advanced::Ahead { .. } => {
                panic!("a record at one applied does not extend the prefix")
            }
        };
        // One past the cut leaves the records before it unapplied, and does not extend it.
        assert!(matches!(
            seen.advance(unframed(4, 5_000, first(), false)),
            Advanced::Ahead { .. }
        ));
    }

    /// A use counts only from the run that tied the act. Where the tying run died before stating
    /// its use, its successor's withhold or attempt holds no right and changes nothing. A read's
    /// effect does not outlive its sending, so once the tying run is over and the tape proves its
    /// deadline over, no law reads it, and it goes: `act_that_does_not_last_goes`.
    #[test]
    fn a_use_counts_only_from_the_run_that_tied_the_act() {
        let seen = eligible();
        match seen.act(&digest(11)).map(|entry| entry.tied().clone()) {
            Some(Opt::Some { value }) => {
                assert!(value.run == Mag::from_u64(1) && matches!(value.key, Opt::None));
                assert!(value.reading == Mag::from_u64(500));
            }
            Some(Opt::None) | None => panic!("the tie bound the act to its run"),
        }
        let successor = run_on(2, first_boot());
        let (seen, _) = advanced_by(seen, unframed(2, 600, successor.clone(), true));
        let out_of_scope = a_withhold(11, Why::OutOfScope);
        let (seen, gave) = applied(seen, custody_by(3, 610, successor.clone(), out_of_scope));
        assert!(matches!(used(&gave), Used::NoRight));
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
        let (seen, gave) = applied(
            seen,
            custody_by(4, 620, successor.clone(), an_attempt(11, 620)),
        );
        assert!(matches!(used(&gave), Used::NoRight));
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
        let past = record(
            5,
            received("the venue's feed"),
            9_000,
            successor,
            Opt::None,
            a_level("KXBTC", "7"),
        );
        let (seen, _, expired) = stepped(seen, past);
        assert!(expired.is_empty());
        assert!(seen.act(&digest(11)).is_none());
        // The successor's first record, where the deadline is over already, is where it goes.
        let seen = after(eligible(), world_at(2, 5_000, first_boot()));
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
        let (seen, _) = advanced_by(seen, unframed(3, 5_001, run_on(3, first_boot()), true));
        assert!(seen.act(&digest(11)).is_none());
    }

    /// `eligible_never_expires` and `tying_run_finds_its_act`: an eligible act is kept past its
    /// deadline while the run that tied it writes, so that run's statement of its use, placed
    /// after records that proved the deadline over, finds it. And
    /// `use_settles_an_act_that_does_not_last`: the use of a read settles it, and a settled act
    /// goes once its deadline is over.
    #[test]
    fn an_eligible_act_is_kept_for_its_tying_run_and_settled_by_its_use() {
        let (seen, _, expired) = stepped(eligible_and_carried(), world_at(4, 5_000, first_boot()));
        assert!(expired.is_empty());
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
        let (seen, gave) = applied(seen, custody(5, 5_001, first_boot(), an_attempt(11, 900)));
        assert!(matches!(used(&gave), Used::Permitted));
        assert!(seen.act(&digest(11)).is_none());
        // Within its deadline, the use settles it, and it is kept until the deadline is over.
        let (seen, gave) = applied(
            eligible_and_carried(),
            custody(4, 950, first_boot(), an_attempt(11, 900)),
        );
        assert!(matches!(used(&gave), Used::Permitted));
        assert!(standing(&seen, 11) == Some(Standing::Settled));
        let seen = after(seen, world_at(5, 1_001, first_boot()));
        assert!(seen.act(&digest(11)).is_none());
    }

    /// `permitted_attempt_in_a_held_scope`, `held_after_step` and `holds_grow`: a run carries
    /// what it has stated it carries, and nothing else. An attempt is the use the right permits
    /// only under the origin and credential the tying run stated, since a run cannot sign under a
    /// key it does not hold, and a withhold for the run's scope only outside them. The view gives
    /// the current run's holdings, and a new run holds nothing until it states. The tie's place
    /// names the act it tied, and an attempt gives what its act asks.
    #[test]
    fn a_use_is_judged_against_what_the_run_carries() {
        let use_of = |seen: View, position: u64, statement: Custody| {
            let (seen, gave) = applied(seen, custody(position, 950, first_boot(), statement));
            (matches!(used(&gave), Used::Permitted), standing(&seen, 11))
        };
        let attempt = || an_attempt(11, 900);
        let out_of_scope = || a_withhold(11, Why::OutOfScope);
        let carried = eligible_and_carried;
        assert!(use_of(carried(), 4, attempt()) == (true, Some(Standing::Settled)));
        assert!(use_of(carried(), 4, out_of_scope()) == (false, Some(Standing::Withheld)));
        assert!(use_of(eligible(), 2, attempt()) == (false, Some(Standing::Settled)));
        assert!(use_of(eligible(), 2, out_of_scope()) == (true, Some(Standing::Withheld)));
        // The origin under a key carries nothing of an act under none, on its own connection too.
        let under_a_key = Custody::Holding {
            holding: Holding {
                origin: held("an origin"),
                credential: Opt::Some {
                    value: held("a key"),
                },
            },
        };
        let opening = Custody::Opening {
            opening: the_opening(),
        };
        let seen = after(a_desk_s_view(), custody(0, 50, first_boot(), under_a_key));
        let seen = after(seen, custody(1, 60, first_boot(), opening));
        let seen = after(seen, instructed(2, 100, 11, &a_read(1_000)));
        let seen = after(seen, custody(3, 500, first_boot(), a_tie(11)));
        assert!(use_of(seen, 4, attempt()) == (false, Some(Standing::Settled)));
        // What the current run carries, the act its tie names, and what the attempt asks.
        let seen = carried();
        assert!(seen.holdings() == vec![the_holding()]);
        assert!(seen.openings() == vec![the_opening()]);
        assert!(seen.tied_at(&Mag::from_u64(3)) == Some(digest(11)));
        assert!(seen.tied_at(&Mag::from_u64(2)).is_none());
        let (seen, gave) = applied(seen, custody(4, 950, first_boot(), attempt()));
        assert!(matches!(
            &gave,
            Gave::Attempted {
                asks: Opt::Some { .. },
                ..
            }
        ));
        let (seen, _) = advanced_by(seen, unframed(5, 960, run_on(4, first_boot()), true));
        assert!(seen.holdings().is_empty());
        assert!(seen.openings().is_empty());
    }

    /// `permitted_attempt_on_a_stated_connection`: a run carries an act only on a connection it has
    /// stated it opens, of the act's flow. An attempt on a connection the tying run has not stated
    /// is not the use the right permits, and a withhold for the run's scope is; another connection
    /// of the same flow, the same server under another ordinal or another server, carries nothing
    /// of it. A run states a connection when it opens it, so one stated after the tie and before
    /// the use counts.
    #[test]
    fn a_use_is_judged_against_the_connections_the_run_opens() {
        let use_of = |seen: View, position: u64, statement: Custody| {
            let (seen, gave) = applied(seen, custody(position, 950, first_boot(), statement));
            (matches!(used(&gave), Used::Permitted), standing(&seen, 11))
        };
        let opening_of = |connection: Connection| Custody::Opening {
            opening: Opening {
                origin: held("an origin"),
                channel: held("the venue's balances"),
                connection,
            },
        };
        // The holding stated, then the connection named where one is, then the act instructed and
        // tied; and the place of the next record.
        let carrying = |opened: Option<Connection>| {
            let holding = Custody::Holding {
                holding: the_holding(),
            };
            let seen = after(a_desk_s_view(), custody(0, 50, first_boot(), holding));
            let (seen, at) = match opened {
                Some(connection) => (
                    after(seen, custody(1, 60, first_boot(), opening_of(connection))),
                    2,
                ),
                None => (seen, 1),
            };
            let seen = after(seen, instructed(at, 100, 11, &a_read(1_000)));
            let seen = after(seen, custody(at + 1, 500, first_boot(), a_tie(11)));
            (seen, at + 2)
        };
        let attempt = || an_attempt(11, 900);
        let out_of_scope = || a_withhold(11, Why::OutOfScope);
        let (seen, next) = carrying(None);
        assert!(use_of(seen, next, attempt()) == (false, Some(Standing::Settled)));
        let (seen, next) = carrying(None);
        assert!(use_of(seen, next, out_of_scope()) == (true, Some(Standing::Withheld)));
        let another_ordinal = Connection {
            server: held("an origin's server"),
            ordinal: Mag::from_u64(1),
        };
        let (seen, next) = carrying(Some(another_ordinal));
        assert!(use_of(seen, next, attempt()) == (false, Some(Standing::Settled)));
        let another_server = Connection {
            server: held("another server"),
            ordinal: Mag::zero(),
        };
        let (seen, next) = carrying(Some(another_server));
        assert!(use_of(seen, next, attempt()) == (false, Some(Standing::Settled)));
        let (seen, next) = carrying(Some(the_connection()));
        assert!(use_of(seen, next, attempt()) == (true, Some(Standing::Settled)));
        let (seen, next) = carrying(Some(the_connection()));
        assert!(use_of(seen, next, out_of_scope()) == (false, Some(Standing::Withheld)));
        // Opened after the tie, before the use.
        let (seen, next) = carrying(None);
        let seen = after(
            seen,
            custody(next, 700, first_boot(), opening_of(the_connection())),
        );
        assert!(use_of(seen, next + 1, attempt()) == (true, Some(Standing::Settled)));
    }

    fn a_word(said: &str, acting: Vec<Holding>) -> Word {
        Word {
            said: held(said),
            at: held("2026-12-09T07:01Z"),
            given_in: held("the conversation in which it was given"),
            bound: Bound {
                asset: code("asset", "USD"),
                loss: PosQ::whole(PosMag::after(&Mag::from_u64(49))),
            },
            acting,
        }
    }

    /// A run that may act states the word it was started on, once. The view keeps the first word
    /// the current run states and gives it; a second changes nothing; and a new run holds none
    /// until it states one.
    #[test]
    fn a_run_keeps_the_first_word_it_states() {
        let first = a_word("go when ready", vec![the_holding()]);
        let seen = eligible_and_carried();
        assert!(seen.word() == Opt::None);
        let stated = |word: Word| Custody::Word { word };
        let seen = after(seen, custody(4, 600, first_boot(), stated(first.clone())));
        assert!(
            seen.word()
                == Opt::Some {
                    value: first.clone()
                }
        );
        let seen = after(
            seen,
            custody(5, 610, first_boot(), stated(a_word("another", Vec::new()))),
        );
        assert!(seen.word() == Opt::Some { value: first });
        let (seen, _) = advanced_by(seen, unframed(6, 960, run_on(5, first_boot()), true));
        assert!(seen.word() == Opt::None);
    }

    /// An act whose effect outlives its sending is carried only under a holding the run's word
    /// names, among those that may act: with no word, or under a word that names another holding or
    /// none, it is not, though the run holds its origin and opens its connection. An act that only
    /// informs is carried as before, word or none.
    #[test]
    fn a_lasting_act_is_carried_only_under_the_run_s_word() {
        let act = Intent {
            origin: held("an origin"),
            channel: held("the venue's balances"),
            credential: Opt::None,
            connection: the_connection(),
            frame: Node::Null,
        };
        let scope_with = |word: Opt<Word>| super::Scope {
            holdings: vec![the_holding()],
            openings: vec![the_opening()],
            word,
        };
        let another = Holding {
            origin: held("another origin"),
            credential: Opt::None,
        };
        let naming = |acting: Vec<Holding>| Opt::Some {
            value: a_word("go when ready", acting),
        };
        assert!(super::carries(&scope_with(Opt::None), &act, false));
        assert!(!super::carries(&scope_with(Opt::None), &act, true));
        assert!(!super::carries(
            &scope_with(naming(vec![another])),
            &act,
            true
        ));
        assert!(!super::carries(&scope_with(naming(Vec::new())), &act, true));
        assert!(super::carries(
            &scope_with(naming(vec![the_holding()])),
            &act,
            true
        ));
        assert!(super::carries(&scope_with(naming(Vec::new())), &act, false));
        // The word adds to what the run states; it carries nothing the run has not stated.
        let unopened = super::Scope {
            holdings: vec![the_holding()],
            openings: Vec::new(),
            word: naming(vec![the_holding()]),
        };
        assert!(!super::carries(&unopened, &act, true));
    }

    /// `permitted_attempt_read_after_its_tie`: the tie was durable before the right existed, and
    /// the right before the reading its use was judged at, so an attempt that states a reading
    /// before its own tie's, on that clock, is not the use the right permits. The act stands as the
    /// use says all the same, since a write was entered.
    #[test]
    fn a_use_is_read_after_its_tie() {
        let use_at = |before: u64| {
            let (seen, gave) = applied(
                eligible_and_carried(),
                custody(4, 950, first_boot(), an_attempt(11, before)),
            );
            (matches!(used(&gave), Used::Permitted), standing(&seen, 11))
        };
        assert!(use_at(400) == (false, Some(Standing::Settled)));
        assert!(use_at(499) == (false, Some(Standing::Settled)));
        assert!(use_at(500) == (true, Some(Standing::Settled)));
        assert!(use_at(900) == (true, Some(Standing::Settled)));
    }

    /// An act whose row names the account the venue acts for by the credential it goes under is
    /// refused under no credential: it asks for no account, and no agreement's terms apply to it.
    /// Under a credential the same read is admitted, and a read whose row names no account is
    /// admitted under none.
    #[test]
    fn an_account_read_goes_under_its_credential() {
        let under = |credential: Opt<Text>| {
            let mut act = sending("the venue's account");
            act.credential = credential;
            instructing(act, on(first_boot(), 1_000))
        };
        let (seen, gave) = applied(a_desk_s_view(), instructed(0, 100, 11, &under(Opt::None)));
        assert!(matches!(judged(&gave), Judged::Refused { .. }));
        let keyed = Opt::Some {
            value: held("a key's public identifier"),
        };
        let (seen, gave) = applied(seen, instructed(1, 110, 12, &under(keyed)));
        assert!(matches!(judged(&gave), Judged::Admitted));
        let (_, gave) = applied(seen, instructed(2, 120, 13, &a_read(1_000)));
        assert!(matches!(judged(&gave), Judged::Admitted));
    }

    /// An operation the origin requires to be authenticated, whose row names no account, asks
    /// nothing under no credential: the origin answers it for no one. Under a credential the same
    /// read is admitted, and a read the origin does not require to be authenticated is admitted
    /// under none.
    #[test]
    fn an_authenticated_operation_goes_under_a_credential() {
        let under = |credential: Opt<Text>| {
            let mut act = sending("the venue's portfolio");
            act.credential = credential;
            instructing(act, on(first_boot(), 1_000))
        };
        let (seen, gave) = applied(a_desk_s_view(), instructed(0, 100, 11, &under(Opt::None)));
        assert!(matches!(judged(&gave), Judged::Refused { .. }));
        let keyed = Opt::Some {
            value: held("a key's public identifier"),
        };
        let (seen, gave) = applied(seen, instructed(1, 110, 12, &under(keyed)));
        assert!(matches!(judged(&gave), Judged::Admitted));
        let (_, gave) = applied(seen, instructed(2, 120, 13, &a_read(1_000)));
        assert!(matches!(judged(&gave), Judged::Admitted));
    }

    /// `right_used_at_most_once` and `withheld_never_attempted`: the first use of the right is
    /// the one, and each use is judged at its reading.
    #[test]
    fn the_right_is_used_once_and_judged_at_its_reading() {
        let (seen, gave) = applied(
            eligible_and_carried(),
            custody(4, 950, first_boot(), an_attempt(11, 900)),
        );
        assert!(matches!(used(&gave), Used::Permitted));
        assert!(standing(&seen, 11) == Some(Standing::Settled));
        let (seen, gave) = applied(
            seen,
            custody(5, 960, first_boot(), a_withhold(11, Why::OutOfScope)),
        );
        assert!(matches!(used(&gave), Used::NoRight));
        assert!(standing(&seen, 11) == Some(Standing::Settled));
        // A use of an act that awaits a tie still holds no right.
        let (seen, gave) = applied(
            admitted(),
            custody(1, 500, first_boot(), an_attempt(11, 500)),
        );
        assert!(matches!(used(&gave), Used::NoRight));
        assert!(standing(&seen, 11) == Some(Standing::Admitted));
        // Each use against the reading it was judged at.
        let use_of = |statement: Custody| {
            let (seen, gave) = applied(
                eligible_and_carried(),
                custody(4, 950, first_boot(), statement),
            );
            (matches!(used(&gave), Used::Permitted), standing(&seen, 11))
        };
        let late = |before: u64| Why::Late {
            before: Mag::from_u64(before),
        };
        assert!(use_of(an_attempt(11, 1_001)) == (false, Some(Standing::Settled)));
        assert!(use_of(a_withhold(11, late(1_001))) == (true, Some(Standing::Withheld)));
        assert!(use_of(a_withhold(11, late(1_000))) == (false, Some(Standing::Withheld)));
        let unready = Why::Unready {
            reason: held("the stream ended"),
        };
        assert!(use_of(a_withhold(11, unready)) == (true, Some(Standing::Withheld)));
    }

    /// `kept_closed_is_live`: a closed act is kept until the tape proves its deadline over, so
    /// the same bytes again are the act held, and then it goes.
    #[test]
    fn a_closed_act_is_kept_until_its_deadline_is_over() {
        let priced = instructing(sending("the venue's positions"), on(first_boot(), 1_000));
        let (seen, _) = applied(a_desk_s_view(), instructed(0, 100, 13, &priced));
        let (seen, _, expired) = stepped(seen, world_at(1, 1_000, first_boot()));
        assert!(standing(&seen, 13) == Some(Standing::Refused));
        let (seen, _, expired_now) = stepped(seen, world_at(2, 1_001, first_boot()));
        assert!(seen.act(&digest(13)).is_none());
        // A refused act does not expire: it never awaited a tie.
        assert!(expired.is_empty() && expired_now.is_empty());
        // A withheld act goes once its deadline is over, and at once where it is over already.
        let (seen, _) = applied(
            eligible(),
            custody(2, 900, first_boot(), a_withhold(11, Why::OutOfScope)),
        );
        assert!(standing(&seen, 11) == Some(Standing::Withheld));
        let seen = after(seen, world_at(3, 1_001, first_boot()));
        assert!(seen.act(&digest(11)).is_none());
        let seen = after(eligible(), world_at(2, 2_000, first_boot()));
        let (seen, _) = applied(
            seen,
            custody(3, 2_001, first_boot(), a_withhold(11, Why::OutOfScope)),
        );
        assert!(seen.act(&digest(11)).is_none());
    }

    /// The custodian may still tie an act while it awaits a tie and the reading is within its
    /// deadline, and not once it is tied, past it, or on another clock.
    #[test]
    fn an_act_may_still_be_sent_while_it_awaits_a_tie_in_time() {
        let seen = admitted();
        let may = |seen: &View, clock: BootClock, reading: u64| {
            seen.may_still_send(&digest(11), &clock, &Mag::from_u64(reading))
        };
        assert!(may(&seen, first_boot(), 1_000));
        assert!(!may(&seen, first_boot(), 1_001));
        assert!(!may(&seen, clock_of("a host", "a later boot"), 5));
        assert!(!seen.may_still_send(&digest(12), &first_boot(), &Mag::from_u64(5)));
        assert!(!may(&eligible(), first_boot(), 600));
        let no_desk = View::under(descriptions(), the_venue_writes_its_books(), Terms::none());
        assert!(!no_desk.may_still_send(&digest(11), &first_boot(), &Mag::from_u64(5)));
        assert!(no_desk.awaiting().is_empty());
    }

    /// What awaits a tie is given in the order it falls due: by deadline, then by identity.
    #[test]
    fn acts_await_a_tie_in_the_order_they_fall_due() {
        let seen = after(a_desk_s_view(), instructed(0, 100, 11, &a_read(3_000)));
        let seen = after(seen, instructed(1, 110, 12, &a_read(1_000)));
        let seen = after(seen, instructed(2, 120, 13, &a_read(20_000)));
        let seen = after(seen, instructed(3, 130, 10, &a_read(3_000)));
        assert!(seen.awaiting() == vec![digest(12), digest(10), digest(11), digest(13)]);
    }

    /// The desk's two channels each have one reading, the kernel's own: descriptions with a
    /// row of either are not a desk's, and the two are two channels. A frame there that is not
    /// the channel's form is a repair owed, as is an instruction no one said what it is called.
    #[test]
    fn the_desk_s_channels_have_one_reading_each() {
        let with_a_row_of = |channel: &str| {
            in_force(
                vec![Channel {
                    flow: Flow::Stated {
                        channel: held(channel),
                    },
                    party: code("party", "the desk"),
                    telling: Telling::Row { row: 0 },
                    answers: false,
                }],
                vec![level()],
            )
            .expect("the descriptions are in force")
        };
        let known = || the_venue_writes_its_books();
        let of_desk = |descriptions, desk| View::of_desk(descriptions, known(), the_terms(), desk);
        assert!(of_desk(with_a_row_of("the desk's instructions"), desk()).is_none());
        assert!(of_desk(with_a_row_of("the custodian's statements"), desk()).is_none());
        let one_channel = Desk {
            instructs_on: held("one"),
            sends_on: held("one"),
        };
        assert!(of_desk(descriptions(), one_channel).is_none());
        let seen = a_desk_s_view();
        let on_instructions = |position: u64, identity: Opt<Digest>, frame: Projected| {
            record(
                position,
                Flow::Stated {
                    channel: held("the desk's instructions"),
                },
                100,
                run_on(1, first_boot()),
                identity,
                frame,
            )
        };
        let (seen, gave) = applied(
            seen,
            on_instructions(0, Opt::Some { value: digest(1) }, a_level("KXBTC", "7")),
        );
        assert!(matches!(owed_by(&gave).reading(), Reading::Statement));
        let unnamed = Projected::Tree {
            root: instruction_to(&a_read(1_000)),
        };
        let (seen, gave) = applied(seen, on_instructions(1, Opt::None, unnamed));
        assert!(matches!(owed_by(&gave).reading(), Reading::Statement));
        let (seen, gave) = applied(
            seen,
            on_instructions(2, Opt::None, Projected::NotOfItsGrammar),
        );
        assert!(matches!(owed_by(&gave).reading(), Reading::Codec));
        let (_, gave) = applied(
            seen,
            record(
                3,
                Flow::Stated {
                    channel: held("the custodian's statements"),
                },
                100,
                run_on(1, first_boot()),
                Opt::None,
                a_level("KXBTC", "7"),
            ),
        );
        assert!(matches!(owed_by(&gave).reading(), Reading::Statement));
    }

    // Admission of an act whose effect outlives its sending: the chain, the word's bound, and
    // funding.

    /// A create of an order on the venue's book: the listing by its ticker, and its count and price
    /// as named numbers of the step, for the account the desk trades under, on the buy side.
    fn a_create() -> Description {
        let named = |name: &str| {
            token(Binding::Number {
                written: Written::Text,
                exponents: Exponents::None,
                scale: PosQ::one(),
                measure: Measure::SubjectNamed {
                    quantity: NameSlot::Stated {
                        code: code("quantity", name),
                    },
                },
                unbound_text: false,
            })
        };
        let field = |name: &str, at: usize| crate::description::NamedSlot {
            quantity: NameSlot::Stated {
                code: code("quantity", name),
            },
            value: the_number(at),
        };
        Description {
            message: Group {
                shape: Shape::Object {
                    members: vec![
                        always("method", Shape::NotHeld { form: Form::Text }),
                        always("ticker", key_of("listing")),
                        always("count", named("count")),
                        always("price", named("price")),
                        always("client", key_of("order")),
                        Part::Carries {
                            key: held("record"),
                            coordinate: Coordinate::Record,
                        },
                    ],
                    additional: Additional::Absent,
                },
                instants: Vec::new(),
            },
            outputs: Vec::new(),
            request: Opt::Some {
                value: Request {
                    protocol: code("protocol", "a venue order"),
                    step: code("a venue order", "CreateOrder"),
                    authenticated: false,
                    interest: Opt::Some {
                        value: NameSlot::At {
                            key: KeyAt { out: 0, at: 1 },
                        },
                    },
                    account: Opt::Some {
                        value: NameSlot::Stated {
                            code: code("account", "the account"),
                        },
                    },
                    listing: Opt::Some {
                        value: NameSlot::At {
                            key: KeyAt { out: 0, at: 0 },
                        },
                    },
                    side: Opt::Some {
                        value: SideSlot::Stated { side: Side::Buy },
                    },
                    fields: vec![field("count", 0), field("price", 1)],
                    terms: Vec::new(),
                },
            },
        }
    }

    /// The venue's orders, whose creates the desk sends on one channel.
    fn create_descriptions() -> Descriptions {
        in_force(
            vec![Channel {
                flow: Flow::Sent {
                    origin: held("an origin"),
                    channel: held("the venue's orders"),
                },
                party: code("party", "the desk"),
                telling: Telling::Row { row: 0 },
                answers: false,
            }],
            vec![a_create()],
        )
        .expect("the descriptions are in force")
    }

    /// The venue's terms with what its orders' fills draw and how they fill: a fill that opens a
    /// long position draws its count times its price from the balance its keeper attests, in
    /// dollars; a create states its order's count and price; orders fill in hundredths of a
    /// contract; the account's dollars are held to a ten-thousandth; and when the venue fixes a
    /// listing's payout under the listing's own provision "settlement", a contract bought is paid
    /// the value fixed and one sold the rest of the listing's notional value.
    fn funded_terms() -> Terms {
        use crate::terms::{
            BalancePrecisionWritten, DrawWritten, LeastFill, LeastFillWritten, OrderWritten,
            PayoutWritten,
        };
        let payout = |side: Side, reads: Vec<Code>, paid: ScalarExpr<usize>| PayoutWritten {
            protocol: code("protocol", "a venue order"),
            side,
            source: held("listing"),
            locator: held("settlement"),
            reads,
            paid,
            passages: vec![passage()],
        };
        let value = || ScalarExpr::Input { name: 0 };
        let rest_of_the_notional = ScalarExpr::Add {
            a: Box::new(ScalarExpr::Input { name: 1 }),
            b: Box::new(ScalarExpr::Neg {
                a: Box::new(value()),
            }),
        };
        let quantum = |denom: u64| PosQ::unit_fraction(PosMag::from_u64(denom).expect("not zero"));
        the_terms()
            .with_draws(vec![DrawWritten {
                protocol: code("protocol", "a venue order"),
                side: Side::Buy,
                opens: true,
                asset: code("asset", "USD"),
                projection: code("quantity", "balance"),
                amount: ScalarExpr::Mul {
                    a: Box::new(ScalarExpr::Input { name: 0 }),
                    b: Box::new(ScalarExpr::Input { name: 1 }),
                },
                passages: vec![passage()],
            }])
            .and_then(|terms| {
                terms.with_least_fills(vec![LeastFillWritten {
                    protocol: code("protocol", "a venue order"),
                    least: LeastFill::Quantum {
                        quantum: quantum(100),
                    },
                    passages: vec![passage()],
                }])
            })
            .and_then(|terms| {
                terms.with_balance_precisions(vec![BalancePrecisionWritten {
                    protocol: code("protocol", "a venue order"),
                    asset: code("asset", "USD"),
                    quantum: quantum(10_000),
                    passages: vec![passage()],
                }])
            })
            .and_then(|terms| {
                terms.with_orders(vec![OrderWritten {
                    protocol: code("protocol", "a venue order"),
                    step: code("a venue order", "CreateOrder"),
                    quantity: code("quantity", "count"),
                    limit: code("quantity", "price"),
                    filled: code("quantity", "filled"),
                    passages: vec![passage()],
                }])
            })
            .and_then(|terms| {
                terms.with_payouts(vec![
                    payout(Side::Buy, Vec::new(), value()),
                    payout(
                        Side::Sell,
                        vec![code("term", "notional value")],
                        rest_of_the_notional,
                    ),
                ])
            })
            .expect("the terms are a set")
    }

    /// A desk's view under the creates and the funded terms.
    fn a_funding_desk() -> View {
        View::of_desk(
            create_descriptions(),
            the_venue_writes_its_books(),
            funded_terms(),
            desk(),
        )
        .expect("no description is of the desk's channels")
    }

    /// The view with one more entry kept, as a constitutive statement of it leaves it, at the
    /// tape's first record.
    fn keeping(seen: View, entry: Occurrence) -> View {
        keeping_at(seen, entry, 0)
    }

    /// The view with one more entry kept, as a constitutive statement made at this record leaves it.
    fn keeping_at(seen: View, entry: Occurrence, record: u64) -> View {
        let View {
            descriptions,
            known,
            terms_in_force,
            own,
            next,
            kept,
            books,
            pages,
        } = seen;
        let place = place_of(&entry.written.mechanism(), &entry.key);
        View {
            descriptions,
            known,
            terms_in_force,
            own,
            next,
            kept: kept_with(kept, place, entry, Mag::from_u64(record), Opt::None),
            books,
            pages,
        }
    }

    /// The account's keeper attests its balance in dollars, under its key at no instant.
    fn balance(value: Q) -> Occurrence {
        use crate::history::KeeperEntry;
        use crate::name::{Asset, Quantity};
        use crate::unit::{Denominator, Dimension, UnitSpec};
        let usd = || Asset::of(Scoped::of(b"asset", b"USD"));
        Occurrence {
            key: filed("balances", "the account"),
            written: Entry::Keeper {
                account: Agreement::of(Scoped::of(b"account", b"the account")),
                entry: KeeperEntry::Attestation {
                    projection: Quantity::of(Scoped::of(b"quantity", b"balance")),
                    asset: usd(),
                    valuation_basis: Quantity::of(Scoped::of(b"quantity", b"cash")),
                    value,
                    unit: UnitSpec::of(
                        Dimension::Asset { asset: usd() },
                        Denominator::One,
                        PosQ::one(),
                    ),
                    prospective_act: Opt::None,
                },
            },
        }
    }

    /// A create of `count` at `price` on the venue's orders.
    fn create_of(count: &str, price: &str) -> Intent {
        Intent {
            origin: held("an origin"),
            channel: held("the venue's orders"),
            credential: Opt::None,
            connection: the_connection(),
            frame: Node::Object {
                members: vec![
                    Member {
                        key: held("method"),
                        value: text("POST"),
                    },
                    Member {
                        key: held("ticker"),
                        value: text("KXT"),
                    },
                    Member {
                        key: held("count"),
                        value: text(count),
                    },
                    Member {
                        key: held("price"),
                        value: text(price),
                    },
                    Member {
                        key: held("client"),
                        value: text(&format!("{count}@{price}")),
                    },
                ],
            },
        }
    }

    /// An instruction of an act resting on the funding claim, after the instruction of this digest,
    /// by reading 10,000 of the first boot's clock.
    fn funded(follows: Digest, act: Intent) -> Instruction {
        Instruction {
            follows: Opt::Some { value: follows },
            act,
            claim: Claim::Funded,
            deadline: on(first_boot(), 10_000),
        }
    }

    /// A statement of the custodian's, named by its digest as the door names it.
    fn custody_named(position: u64, ns: u64, id: u8, statement: Custody) -> Arrived {
        record(
            position,
            Flow::Stated {
                channel: held("the custodian's statements"),
            },
            ns,
            run_on(1, first_boot()),
            Opt::Some { value: digest(id) },
            Projected::Tree {
                root: custody_to(&statement),
            },
        )
    }

    /// A run that holds the origin, opens the orders' connection, and states a word of a $50
    /// bound naming its holding, the word's statement named by digest 50.
    fn word_stated() -> View {
        let holding = Custody::Holding {
            holding: the_holding(),
        };
        let opening = Custody::Opening {
            opening: Opening {
                origin: held("an origin"),
                channel: held("the venue's orders"),
                connection: the_connection(),
            },
        };
        let word = Custody::Word {
            word: a_word("go when ready", vec![the_holding()]),
        };
        let seen = after(a_funding_desk(), custody(0, 10, first_boot(), holding));
        let seen = after(seen, custody(1, 20, first_boot(), opening));
        after(seen, custody_named(2, 30, 50, word))
    }

    /// The same, with the account's balance attested at `base`.
    fn under_the_word(base: u64) -> View {
        keeping(word_stated(), balance(Q::from_u64(base)))
    }

    /// Why an instruction was refused, where it was.
    fn refused_why(gave: &Gave) -> Option<super::Refusal> {
        match judged(gave) {
            Judged::Refused { why } => Some(why.clone()),
            Judged::Admitted | Judged::Unmeetable | Judged::Again => None,
        }
    }

    /// An act whose effect outlives its sending is admitted under the funding law where it follows
    /// the head, the word's statement before any act: a buy of 10 at $0.40 is 1,000 least fills of
    /// $0.004 on the ten-thousandth, so $4.00 is reserved with the act, and the head moves to it.
    #[test]
    fn a_funded_create_is_admitted_with_its_worst_debit_reserved() {
        let seen = under_the_word(100);
        assert!(
            seen.head() == Opt::Some { value: digest(50) },
            "the word's statement roots the chain"
        );
        let (seen, gave) = applied(
            seen,
            instructed(3, 100, 11, &funded(digest(50), create_of("10", "0.40"))),
        );
        assert!(matches!(judged(&gave), Judged::Admitted));
        assert!(seen.head() == Opt::Some { value: digest(11) });
        let reserve = seen.act(&digest(11)).map(|entry| entry.reserve().clone());
        assert!(
            reserve
                == Some(Opt::Some {
                    value: Q::from_u64(4)
                }),
            "10 at $0.40 reserves $4.00"
        );
    }

    /// The desk's chain: an act that does not follow the head is refused as a fork, with the head
    /// it had to follow stated, and moves no head; one that follows the new head is judged on.
    #[test]
    fn an_act_that_does_not_follow_the_head_is_a_fork() {
        let seen = under_the_word(100);
        let first = funded(digest(50), create_of("10", "0.40"));
        let (seen, _) = applied(seen, instructed(3, 100, 11, &first));
        let stale = funded(digest(50), create_of("5", "0.40"));
        let (seen, gave) = applied(seen, instructed(4, 110, 12, &stale));
        assert!(
            refused_why(&gave)
                == Some(super::Refusal::Fork {
                    head: Opt::Some { value: digest(11) }
                })
        );
        assert!(
            seen.head() == Opt::Some { value: digest(11) },
            "a refusal moves no head"
        );
        let next = funded(digest(11), create_of("5", "0.40"));
        let (seen, gave) = applied(seen, instructed(5, 120, 13, &next));
        assert!(matches!(judged(&gave), Judged::Admitted));
        assert!(seen.head() == Opt::Some { value: digest(13) });
    }

    /// The word's bound: every open act's reserve on the tape, with the act's own worst debit, is at
    /// most the $50 the word's acts may lose. After $4.00 reserved, a buy of 120 at $0.40 ($48.00)
    /// is over by $2.00, and a buy of 115 ($46.00) is within it to the cent.
    #[test]
    fn the_word_s_bound_holds_every_open_reserve_and_the_act_s_own() {
        let seen = under_the_word(1_000);
        let first = funded(digest(50), create_of("10", "0.40"));
        let (seen, _) = applied(seen, instructed(3, 100, 11, &first));
        let over = funded(digest(11), create_of("120", "0.40"));
        let (seen, gave) = applied(seen, instructed(4, 110, 12, &over));
        assert!(refused_why(&gave) == Some(super::Refusal::OverBound { by: Q::from_u64(2) }));
        let within = funded(digest(11), create_of("115", "0.40"));
        let (_, gave) = applied(seen, instructed(5, 120, 13, &within));
        assert!(
            matches!(judged(&gave), Judged::Admitted),
            "$4.00 and $46.00 is the $50"
        );
    }

    /// Funding: the account's attested buying power covers every open reserve on it and the act's
    /// own. At a $10 balance, after $4.00 reserved, a buy of 20 at $0.40 ($8.00) is short by $2.00;
    /// and a later attestation under the balance's key supersedes the one before it, so at $12 the
    /// same buy is funded.
    #[test]
    fn an_act_its_account_cannot_fund_beside_every_reserve_is_short() {
        let seen = under_the_word(10);
        let first = funded(digest(50), create_of("10", "0.40"));
        let (seen, _) = applied(seen, instructed(3, 100, 11, &first));
        let short = funded(digest(11), create_of("20", "0.40"));
        let (seen, gave) = applied(seen, instructed(4, 110, 12, &short));
        assert!(refused_why(&gave) == Some(super::Refusal::Short { by: Q::from_u64(2) }));
        let seen = keeping(seen, balance(Q::from_u64(12)));
        let (_, gave) = applied(seen, instructed(5, 120, 13, &short));
        assert!(
            matches!(judged(&gave), Judged::Admitted),
            "the later attestation, $12, is the balance"
        );
    }

    /// What the funding law reads and the view does not show refuses the act, with what it lacks:
    /// a run that states no word, a balance no keeper attests, a quantity that is no whole number of
    /// least fills; and an act that outlives its sending under the law of information is unlawful.
    #[test]
    fn what_the_funding_law_lacks_refuses_the_act() {
        use super::{Lacks, Refusal};
        let holding = Custody::Holding {
            holding: the_holding(),
        };
        let seen = after(a_funding_desk(), custody(0, 10, first_boot(), holding));
        let seen = keeping(seen, balance(Q::from_u64(100)));
        let first = Instruction {
            follows: Opt::None,
            ..funded(digest(50), create_of("10", "0.40"))
        };
        let (_, gave) = applied(seen, instructed(1, 100, 11, &first));
        assert!(refused_why(&gave) == Some(Refusal::Unshown { lacks: Lacks::Word }));
        let (_, gave) = applied(
            word_stated(),
            instructed(3, 100, 11, &funded(digest(50), create_of("10", "0.40"))),
        );
        assert!(refused_why(&gave) == Some(Refusal::Unshown { lacks: Lacks::Base }));
        let (_, gave) = applied(
            under_the_word(100),
            instructed(3, 100, 11, &funded(digest(50), create_of("10.005", "0.40"))),
        );
        assert!(
            refused_why(&gave)
                == Some(Refusal::Unshown {
                    lacks: Lacks::Debit
                })
        );
        let informing = Instruction {
            claim: Claim::Informs,
            ..funded(digest(50), create_of("10", "0.40"))
        };
        let (seen, gave) = applied(under_the_word(100), instructed(3, 100, 11, &informing));
        assert!(refused_why(&gave) == Some(Refusal::Unlawful));
        assert!(
            seen.head() == Opt::Some { value: digest(50) },
            "a refusal moves no head"
        );
    }

    /// The terms in force for a listing: its own, then those of every agreement they name, then of
    /// every agreement those name, to the end of what is named, each agreement once; and a term two
    /// agreements state differently is in force only by a precedence the terms state. A market
    /// names its event, the event its series, and the series a rulebook, four agreements deep. The
    /// series states a fee formula and a multiplier, and one event states its own formula, as
    /// Kalshi's event does where it overrides its series' fee for its markets, which Kalshi states
    /// takes precedence. So under that precedence a market of the overriding event is charged by the
    /// event's formula and the series' multiplier, a market of an event that says nothing of its fee
    /// by the series' formula, and the rulebook's term reaches both. Without it, no source says
    /// which formula the overriding event's market is charged by, and none is in force for it.
    #[test]
    fn a_listing_s_terms_are_every_agreement_s_it_is_under_by_stated_precedence() {
        use crate::name::Quantity;
        use crate::schema::{Param, ParamValue};
        use crate::terms::PrecedenceWritten;
        let term = |code: &str| Quantity::of(Scoped::of(b"term", code.as_bytes()));
        let agreement = |registry: &str, code: &str| {
            Agreement::of(Scoped::of(registry.as_bytes(), code.as_bytes()))
        };
        let fee_type = |code: &str| ParamValue::Quantity {
            quantity: Quantity::of(Scoped::of(b"kalshi fee type", code.as_bytes())),
        };
        let param = |code: &str, value: ParamValue| Param {
            quantity: term(code),
            value,
        };
        let terms_of = |listing: &Agreement, params: Vec<Param>| Occurrence {
            key: filed("terms", "of the listing"),
            written: Entry::Venue {
                listing: listing.clone(),
                entry: VenueEntry::ListingTerms {
                    params,
                    legs: Opt::None,
                    trading_state: Opt::None,
                },
            },
        };
        let rulebook = agreement("kalshi rulebook", "v1.32");
        let series = agreement("kalshi series", "KXS");
        let overriding = agreement("kalshi event", "KXS-A");
        let plain = agreement("kalshi event", "KXS-B");
        let market = agreement("kalshi market", "KXS-A-1");
        let other = agreement("kalshi market", "KXS-B-1");
        let one = || ParamValue::Scalar {
            value: Q::from_u64(1),
        };
        let under = |of: &Agreement| ParamValue::Agreement {
            agreement: of.clone(),
        };
        let seen = a_funding_desk();
        let seen = keeping(
            seen,
            terms_of(&rulebook, vec![param("review", fee_type("by market"))]),
        );
        let seen = keeping(
            seen,
            terms_of(
                &series,
                vec![
                    param("rulebook", under(&rulebook)),
                    param("fee formula", fee_type("quadratic")),
                    param("fee multiplier", one()),
                ],
            ),
        );
        let seen = keeping(
            seen,
            terms_of(
                &overriding,
                vec![
                    param("series", under(&series)),
                    param("fee formula", fee_type("quadratic_with_maker_fees")),
                ],
            ),
        );
        let seen = keeping(
            seen,
            terms_of(&plain, vec![param("series", under(&series))]),
        );
        let seen = keeping(
            seen,
            terms_of(&market, vec![param("event", under(&overriding))]),
        );
        let seen = keeping(seen, terms_of(&other, vec![param("event", under(&plain))]));
        let precedence = PrecedenceWritten {
            term: code("term", "fee formula"),
            over: held("kalshi event"),
            under: held("kalshi series"),
            passages: vec![passage()],
        };
        let with_precedence = funded_terms()
            .with_precedences(vec![precedence])
            .expect("the terms are a set");
        let without = funded_terms();
        // The one value in force under a name: none where the name is said twice or not at all.
        let in_force = |stated: &Terms, listing: &Agreement, code: &str| -> Option<ParamValue> {
            let found: Vec<Param> = super::listing_params(&seen.kept, stated, listing)
                .into_iter()
                .filter(|found| found.quantity == term(code))
                .collect();
            match found.as_slice() {
                [one] => Some(one.value.clone()),
                _ => None,
            }
        };
        assert!(
            in_force(&with_precedence, &market, "fee formula")
                == Some(fee_type("quadratic_with_maker_fees")),
            "the event's formula stands over its series' by the precedence stated"
        );
        assert!(
            in_force(&with_precedence, &market, "fee multiplier") == Some(one()),
            "the series' multiplier, which the event leaves unsaid"
        );
        assert!(
            in_force(&with_precedence, &other, "fee formula") == Some(fee_type("quadratic")),
            "an event that says nothing of its fee leaves its series'"
        );
        assert!(
            in_force(&with_precedence, &market, "review") == Some(fee_type("by market")),
            "a term four agreements deep is in force"
        );
        assert!(
            in_force(&without, &market, "fee formula").is_none(),
            "without a precedence no source says which formula stands"
        );
        assert!(
            in_force(&without, &other, "fee formula") == Some(fee_type("quadratic")),
            "a term only one agreement states needs no precedence"
        );
    }

    /// The venue's statement of where the act's order stands, under the desk's name for it: in
    /// this state, with this quantity filled.
    fn order_stands(client: &str, state: &str, filled: u64) -> Occurrence {
        use crate::history::NamedNumber;
        use crate::name::{Interest, Quantity, State};
        Occurrence {
            key: filed(state, client),
            written: Entry::Venue {
                listing: Agreement::of(Scoped::of(b"listing", b"KXT")),
                entry: VenueEntry::InterestState {
                    interest: Interest::of(Scoped::of(b"order", client.as_bytes())),
                    protocol: Protocol::of(Scoped::of(b"protocol", b"a venue order")),
                    state: State::of(Scoped::of(b"a venue order", state.as_bytes())),
                    account: Opt::None,
                    fields: vec![NamedNumber {
                        quantity: Quantity::of(Scoped::of(b"quantity", b"filled")),
                        value: Q::from_u64(filled),
                    }],
                },
            },
        }
    }

    /// A view under the word with the account attested at `base` and a buy of 10 at $0.40 admitted,
    /// $4.00 reserved, its order named "10@0.40"; then each entry kept, at its record.
    fn after_a_buy(base: u64, then: Vec<(Occurrence, u64)>) -> View {
        let first = funded(digest(50), create_of("10", "0.40"));
        let (mut seen, gave) = applied(under_the_word(base), instructed(3, 100, 11, &first));
        assert!(matches!(judged(&gave), Judged::Admitted));
        for (entry, record) in then {
            seen = keeping_at(seen, entry, record);
        }
        seen
    }

    /// How the next act, a buy of `count` at $0.40 following the first, is judged.
    fn next_buy(seen: View, count: &str) -> Gave {
        let (_, gave) = applied(
            seen,
            instructed(4, 110, 12, &funded(digest(11), create_of(count, "0.40"))),
        );
        gave
    }

    /// Reserves release by the venue's own statements of the order. A buy of 10 at $0.40 holds
    /// $4.00 against the account and against the word's $50. Once the venue states the order in a
    /// state its protocol makes terminal, with 3 filled, it holds what 3 can take, $1.20, against
    /// both; once the keeper attests the account at a later record than that statement, nothing
    /// against the account, the fills in the balance, and still $1.20 against the word until its
    /// position is settled. The controls: a state that is not terminal releases nothing; and an
    /// attestation at an earlier record than the statement leaves the $1.20 held against the
    /// account.
    #[test]
    fn a_reserve_follows_the_venue_s_statements_of_its_order() {
        use super::Refusal;
        let short = |by: Q| Some(Refusal::Short { by });
        let over = |by: Q| Some(Refusal::OverBound { by });
        let tenths = |n: u64| {
            Q::from_u64(n).over(
                crate::num::Sign::Pos,
                &PosQ::whole(PosMag::from_u64(10).expect("ten")),
            )
        };

        // At a $5 balance, $4.00 held and a buy of 8 ($3.20) is short by $2.20.
        let held = after_a_buy(5, Vec::new());
        assert!(refused_why(&next_buy(held, "8")) == short(tenths(22)));
        // Still resting: nothing is released.
        let resting = after_a_buy(5, vec![(order_stands("10@0.40", "resting", 3), 10)]);
        assert!(
            refused_why(&next_buy(resting, "8")) == short(tenths(22)),
            "a state that is not terminal releases nothing"
        );
        // Canceled with 3 filled: $1.20 held, and $1.20 and $3.20 fit in $5.
        let ended = after_a_buy(5, vec![(order_stands("10@0.40", "canceled", 3), 10)]);
        assert!(
            matches!(judged(&next_buy(ended, "8")), Judged::Admitted),
            "the unfilled 7 are released"
        );

        // The keeper attests $3.80 after the statement, the 3 fills paid: they are in it, and $3.20
        // fits.
        let covered = after_a_buy(
            5,
            vec![
                (order_stands("10@0.40", "canceled", 3), 10),
                (balance(tenths(38)), 20),
            ],
        );
        assert!(
            matches!(judged(&next_buy(covered, "8")), Judged::Admitted),
            "a later attestation holds the fills, so nothing more is held against the account"
        );
        // Attested $3.80 at an earlier record: $1.20 and $3.20 against $3.80 is short by $0.60.
        let earlier = after_a_buy(
            5,
            vec![
                (balance(tenths(38)), 10),
                (order_stands("10@0.40", "canceled", 3), 20),
            ],
        );
        assert!(
            refused_why(&next_buy(earlier, "8")) == short(tenths(6)),
            "an attestation from before the statement does not hold the fills"
        );

        // Against the word: $4.00 held, so a buy of 121 ($48.40) is over by $2.40.
        let bound = after_a_buy(1_000, Vec::new());
        assert!(refused_why(&next_buy(bound, "121")) == over(tenths(24)));
        // Ended with 3 filled and the account attested after: $1.20 still held against the
        // word, so 121 fits and 123 ($49.20) is over by $0.40.
        let settled_not = || {
            after_a_buy(
                1_000,
                vec![
                    (order_stands("10@0.40", "canceled", 3), 10),
                    (balance(Q::from_u64(999)), 20),
                ],
            )
        };
        assert!(matches!(
            judged(&next_buy(settled_not(), "121")),
            Judged::Admitted
        ));
        assert!(
            refused_why(&next_buy(settled_not(), "123")) == over(tenths(4)),
            "a filled order's worst case stays against the word until its position settles"
        );
    }

    /// The venue fixes the payout of the listing "KXT" under its own provision `locator`: what a
    /// contract of its YES side is paid, in dollars `per` the unit given, final where
    /// `preliminary` says it is not, filed under `part` at no instant.
    fn payout_fixed(
        value: Q,
        preliminary: Opt<bool>,
        locator: &str,
        part: &str,
        per: crate::unit::Denominator,
    ) -> Occurrence {
        use crate::history::ExerciseEntry;
        use crate::name::{Asset, Source};
        use crate::schema::ProvisionId;
        use crate::unit::{Dimension, UnitSpec};
        let usd = Asset::of(Scoped::of(b"asset", b"USD"));
        Occurrence {
            key: filed("fixes", part),
            written: Entry::Power {
                agreement: Agreement::of(Scoped::of(b"listing", b"KXT")),
                provision: ProvisionId {
                    source: Source::of(Scoped::of(b"listing", b"KXT")),
                    locator: Text::from_bytes(locator.as_bytes()),
                },
                entry: ExerciseEntry::Fix {
                    value,
                    unit: UnitSpec::of(Dimension::Asset { asset: usd }, per, PosQ::one()),
                    basis: Opt::None,
                    preliminary,
                    revises: Opt::None,
                    result_label: Opt::None,
                },
            },
        }
    }

    /// The same fix, final, in dollars per contract under "settlement", keyed at `secs` seconds on
    /// the venue's clock, to the second.
    fn payout_fixed_at(value: Q, part: &str, secs: u64) -> Occurrence {
        use crate::instant::{Precision, UtcInstant};
        use crate::name::Clock;
        use crate::num::Int;
        use crate::unit::{Denominator, Dimension};
        let second = PosMag::from_u64(1_000_000_000).expect("not zero");
        let mut fixed = payout_fixed(
            value,
            Opt::Some { value: false },
            "settlement",
            part,
            Denominator::Of {
                dimension: Dimension::Count,
            },
        );
        fixed.key.at_utc = Opt::Some {
            value: UtcInstant::on(
                Clock::of(Scoped::of(b"clock", b"the venue")),
                Int::of(crate::num::Sign::Pos, Mag::from_u64(secs * 1_000_000_000)),
                Precision::of(second),
            ),
        };
        fixed
    }

    /// The venue's fix of a listing's payout makes the word's outcome of an act final. A buy of 10
    /// at $0.40 ended with 3 filled holds $1.20 against the word. Once the venue fixes the YES
    /// side's payout at $1 a contract, finally, the 3 are paid $3.00, so the act holds $1.20 less
    /// $3.00: the $1.80 it made offsets what the next act holds, and 129 at $0.40 ($51.60) fits in
    /// the $50 where 130 ($52.00) is over by $0.20. Fixed at $0, the 3 are paid nothing and $1.20
    /// stays. Two final fixes at two instants (Kalshi's market and its settlement record) fix the
    /// payout where they agree. The controls: a fix still preliminary, one that does not say
    /// whether it is, two that disagree at one instant, two final ones at two instants that differ,
    /// one in dollars rather than dollars per contract, and one under another provision each leave
    /// the $1.20 held, so 123 ($49.20) is over by $0.40.
    #[test]
    fn the_venue_s_fix_of_a_payout_makes_the_word_s_outcome_final() {
        use super::Refusal;
        use crate::unit::{Denominator, Dimension};
        let over = |by: Q| Some(Refusal::OverBound { by });
        let tenths = |n: u64| {
            Q::from_u64(n).over(
                crate::num::Sign::Pos,
                &PosQ::whole(PosMag::from_u64(10).expect("ten")),
            )
        };
        let per_contract = || Denominator::Of {
            dimension: Dimension::Count,
        };
        let not_preliminary = || Opt::Some { value: false };
        let with = |fixes: Vec<Occurrence>| {
            let mut then = vec![
                (order_stands("10@0.40", "canceled", 3), 10),
                (balance(Q::from_u64(999)), 20),
            ];
            for (record, fix) in (30..).zip(fixes) {
                then.push((fix, record));
            }
            after_a_buy(1_000, then)
        };
        let won = || {
            with(vec![payout_fixed(
                Q::one(),
                not_preliminary(),
                "settlement",
                "won",
                per_contract(),
            )])
        };
        assert!(
            matches!(judged(&next_buy(won(), "129")), Judged::Admitted),
            "the $1.80 the act made offsets what the next holds"
        );
        assert!(
            refused_why(&next_buy(won(), "130")) == over(tenths(2)),
            "$52.00 less the $1.80 made is $0.20 over the $50"
        );
        let lost = with(vec![payout_fixed(
            Q::zero(),
            not_preliminary(),
            "settlement",
            "lost",
            per_contract(),
        )]);
        assert!(
            refused_why(&next_buy(lost, "123")) == over(tenths(4)),
            "paid nothing, the act holds what it cost"
        );
        let both_say = with(vec![
            payout_fixed_at(Q::one(), "market", 100),
            payout_fixed_at(Q::one(), "record", 101),
        ]);
        assert!(
            refused_why(&next_buy(both_say, "130")) == over(tenths(2)),
            "two final fixes at two instants that agree fix the payout"
        );
        let still_held = |fixes: Vec<Occurrence>, why: &str| {
            assert!(
                refused_why(&next_buy(with(fixes), "123")) == over(tenths(4)),
                "{}",
                why
            );
        };
        still_held(
            vec![payout_fixed(
                Q::one(),
                Opt::Some { value: true },
                "settlement",
                "won",
                per_contract(),
            )],
            "a preliminary fix may yet change",
        );
        still_held(
            vec![payout_fixed(
                Q::one(),
                Opt::None,
                "settlement",
                "won",
                per_contract(),
            )],
            "a fix that does not say it is final may yet change",
        );
        still_held(
            vec![
                payout_fixed(
                    Q::one(),
                    not_preliminary(),
                    "settlement",
                    "one",
                    per_contract(),
                ),
                payout_fixed(
                    Q::zero(),
                    not_preliminary(),
                    "settlement",
                    "another",
                    per_contract(),
                ),
            ],
            "two fixes at one instant that disagree fix nothing",
        );
        still_held(
            vec![
                payout_fixed_at(Q::one(), "market", 100),
                payout_fixed_at(Q::zero(), "record", 101),
            ],
            "two final fixes at two instants that differ fix nothing",
        );
        still_held(
            vec![payout_fixed(
                Q::one(),
                not_preliminary(),
                "settlement",
                "won",
                Denominator::One,
            )],
            "a fix in dollars is not a payout per contract",
        );
        still_held(
            vec![payout_fixed(
                Q::one(),
                not_preliminary(),
                "review",
                "won",
                per_contract(),
            )],
            "a fix under another provision is not the payout the terms name",
        );
    }

    /// Payout terms are a set only where each names a protocol the terms state, each protocol and
    /// side once, pays from the value fixed alone, and cites a passage.
    #[test]
    fn payout_terms_are_a_set() {
        use crate::terms::PayoutWritten;
        let payout =
            |protocol: &str, side: Side, paid: ScalarExpr<usize>, cited: bool| PayoutWritten {
                protocol: code("protocol", protocol),
                side,
                source: held("listing"),
                locator: held("settlement"),
                reads: vec![code("term", "notional value")],
                paid,
                passages: if cited { vec![passage()] } else { Vec::new() },
            };
        let value = || ScalarExpr::Input { name: 0 };
        let set = |payouts: Vec<PayoutWritten>| the_terms().with_payouts(payouts).is_some();
        assert!(set(vec![
            payout("a venue order", Side::Buy, value(), true),
            payout("a venue order", Side::Sell, value(), true),
        ]));
        assert!(
            !set(vec![
                payout("a venue order", Side::Buy, value(), true),
                payout("a venue order", Side::Buy, value(), true),
            ]),
            "one side said twice"
        );
        assert!(
            set(vec![payout(
                "a venue order",
                Side::Buy,
                ScalarExpr::Input { name: 1 },
                true
            )]),
            "a payout reads the number of the listing it names"
        );
        assert!(
            !set(vec![payout(
                "a venue order",
                Side::Buy,
                ScalarExpr::Input { name: 2 },
                true
            )]),
            "a payout reads only the value fixed and the numbers it names"
        );
        assert!(
            !set(vec![payout("a venue order", Side::Buy, value(), false)]),
            "a payout cites a passage"
        );
        assert!(
            !set(vec![payout("no such order", Side::Buy, value(), true)]),
            "a payout is of a protocol the terms state"
        );
    }
}
