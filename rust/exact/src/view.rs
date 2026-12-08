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
//! reportive statement fixes nothing by itself. No record yet gives coverage, so no read of a
//! range is fixed. That is the true reply until coverage is held.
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
//!   kept by no one. Otherwise it is admitted where its claim's law holds of its act, and
//!   refused where it does not.
//! - **A tie is judged at its place.** Where its act awaits a tie, the tie makes it eligible if
//!   its own reading is within the deadline, and spends it otherwise. A tie of an act that
//!   awaits none changes nothing.
//! - **An eligible act's right has two uses**, an attempt and a withhold, and the first use
//!   recorded is the one. The right is the run's that wrote the tie, and dies with it: a use
//!   stated by any other run holds no right and changes nothing, so the act's effect stays open
//!   until the venue settles it. The fold says of each use whether it was the one the right
//!   permits at its reading; a use that was not is the custodian's defect, and the act stands as
//!   the use says all the same.
//! - **An admitted act expires** at the first record that proves its deadline over, and is
//!   given as expired there. A closed act (refused, spent, withheld) goes once its deadline is
//!   over, since no law reads it after: until then the same bytes again are the act held. An
//!   eligible or attempted act's effect is open, and the log keeps it until the venue settles
//!   it, which the protocol terms say how to read.

use alloc::vec::Vec;

use crate::description::{Citation, Code};
use crate::evidence::{
    establishes, Arrived, Assertion, BootClock, Descriptions, Establishes, Flow, Projected,
    Reading, Unframed, Writer,
};
use crate::history::{EntryKey, Mechanism, Occurrence, VenueEntry, Written};
use crate::instant::UtcInstant;
use crate::instruct::{
    admits, custody_from, instruction_from, numeral, within, Attempt, Custody, Deadline,
    Instructed, Instruction, Standing, Tie, TiedBy, Why, Withhold,
};
use crate::name::{Party, Scoped};
use crate::num::{Cmp, Int, Mag, Sign};
use crate::opt::Opt;
use crate::ordered::{first, get, put, take, take_first, Map, Taken};
use crate::schema::Digest;
use crate::text::Text;
use crate::tree::Segment;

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
/// registry are written by this party, by this passage of a source.
pub struct Writes {
    pub kind: LogKind,
    pub registry: Text,
    pub party: Code,
    pub by: Citation,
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

/// These statements as who writes each log, where a kind of log in a registry has one writer.
pub fn writers(stated: Vec<Writes>) -> Option<Writers> {
    if each_is_stated_once(&stated) {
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

/// The keys of a range: those of one of the writer's registries, with a stated instant no
/// later than `through` where one is given.
#[derive(Clone)]
pub struct Range {
    pub registry: Text,
    pub through: Opt<UtcInstant>,
}

/// A read of the world's logs. `Selection.lean`'s `Read`.
#[derive(Clone)]
pub enum Read {
    /// The entry a mechanism wrote under one key.
    Some { mechanism: Mechanism, key: EntryKey },
    /// Every entry a mechanism wrote under the keys of a range.
    Whole { mechanism: Mechanism, range: Range },
}

/// What would fix a read that is not fixed.
pub enum Wanted {
    /// Two constitutive statements disagree under this key: the writer's own read-back of it.
    ReadBack { mechanism: Mechanism, key: EntryKey },
    /// Nothing held licenses reading these keys whole: the writer's log over them.
    Coverage { of: Read },
}

/// The view's reply to a read.
#[allow(
    clippy::large_enum_variant,
    reason = "a reply is made once for a read and handed to the law that asked"
)]
pub enum Reply {
    /// The entries, which every history compatible with the view gives.
    Fixed { entries: Vec<Occurrence> },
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

/// What a log's writer has stated under one key: one entry, or two that disagree.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is kept for each key, and boxing the entry would add an allocation \
              to every key kept"
)]
enum Entered {
    One { entry: Occurrence },
    Two,
}

/// What is stated under a key, with one more statement of an entry there: the same entry
/// again is the one entry, and another is two that disagree.
fn again(stated: Entered, entry: Occurrence) -> Entered {
    match stated {
        Entered::One { entry: held } => {
            if held.written == entry.written {
                Entered::One { entry: held }
            } else {
                Entered::Two
            }
        }
        Entered::Two => Entered::Two,
    }
}

/// The record of obligations with one more statement of an entry under where it is filed.
fn kept_with(kept: Map<Entered>, place: Vec<u8>, entry: Occurrence) -> Map<Entered> {
    let Taken { rest, value } = take(kept, &place);
    let stated = match value {
        Some(before) => again(before, entry),
        None => Entered::One { entry },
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
        Entered::One { entry } => Under::One {
            entry: entry.clone(),
        },
        Entered::Two => Under::Two,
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
        Mechanism::Venue { listing } => with_scoped(pushed(so_far, 2), listing.id()),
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
/// interests, fills and refusals of the desk's own acts. A book, a trade and the venue's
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
        | VenueEntry::Refusal {
            causing_act: _,
            code: _,
            reason: _,
        }
        | VenueEntry::ListingTerms {
            params: _,
            legs: _,
            trading_state: _,
        } => true,
        VenueEntry::BookSnapshot {
            protocol: _,
            bids: _,
            asks: _,
        }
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
    let occurrence = one.stated.occurrence();
    let obligation = is_obligation(&occurrence.written);
    let constitutive = one.force == Force::Constitutive;
    if both(obligation, constitutive) {
        let place = place_of(&occurrence.written.mechanism(), &occurrence.key);
        kept_with(kept, place, occurrence.clone())
    } else {
        kept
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

/// What is the desk's own, as the view holds it: its two channels, each act its log keeps, and
/// the clocks its records were read on.
struct Own {
    instructs_on: Text,
    sends_on: Text,
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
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

/// Whether an act's effect is open: it may have reached the venue, which has not settled it.
fn is_open(standing: Standing) -> bool {
    match standing {
        Standing::Eligible | Standing::Attempted => true,
        Standing::Admitted | Standing::Refused | Standing::Spent | Standing::Withheld => false,
    }
}

fn kept_open(acts: &Map<Instructed>, key: &[u8]) -> bool {
    match get(acts, key) {
        Some(entry) => is_open(entry.standing()),
        None => false,
    }
}

/// The acts, and those expired so far, once the tape proves an act's deadline over: expired
/// where it awaited a tie, gone where its effect is closed, kept where it is open.
struct Overdue {
    acts: Map<Instructed>,
    expired: Vec<Digest>,
}

fn overdue(acts: Map<Instructed>, instruction: &Digest, expired: Vec<Digest>) -> Overdue {
    let key = key_of(instruction);
    let open = kept_open(&acts, &key);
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

fn cleared(seen: Seen, acts: Map<Instructed>, expired: Vec<Digest>) -> Cleared {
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
                let Overdue { acts, expired } = overdue(acts, &found.instruction, expired);
                cleared(seen, acts, expired)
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

fn swept(clocks: Vec<Seen>, acts: Map<Instructed>) -> Swept {
    let mut held = acts;
    let mut expired: Vec<Digest> = Vec::new();
    let mut out: Vec<Seen> = Vec::new();
    for seen in clocks {
        let Cleared {
            seen,
            acts,
            expired: so_far,
        } = cleared(seen, held, expired);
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

/// An instruction judged at its record, which was read on this clock.
fn judged_instruction(
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    instruction: Instruction,
    identity: Digest,
    clock: &BootClock,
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
        follows: _,
        act,
        claim,
        deadline,
    } = instruction;
    let admitted = admits(&act, &claim);
    let clocks = with_due(clocks, &deadline, &identity);
    let (standing, judged) = if admitted {
        (Standing::Admitted, Judged::Admitted)
    } else {
        (Standing::Refused, Judged::Refused)
    };
    Judging {
        acts: put(acts, key, Instructed::of(act, deadline, standing)),
        clocks,
        gave: Gave::Instructed {
            instruction: identity,
            judged,
        },
    }
}

fn instructed(acts: Map<Instructed>, clocks: Vec<Seen>, arrived: &Arrived) -> Judging {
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
        } => judged_instruction(acts, clocks, instruction, identity, &arrived.writer().clock),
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

/// An attempt judged at its place, where the record was written by this run. Only the run that
/// tied the act holds the right it uses.
fn attempted(
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    attempt: Attempt,
    writer: &Writer,
) -> Judging {
    let key = key_of(&attempt.instruction);
    let right = holds_right(&acts, &key, &writer.run);
    if !right {
        return Judging {
            acts,
            clocks,
            gave: Gave::Attempted {
                attempt,
                used: Used::NoRight,
            },
        };
    }
    let Taken { rest, value } = take(acts, &key);
    match value {
        Some(entry) => {
            let permitted = within(entry.deadline(), &writer.clock, &attempt.before);
            let used = if permitted {
                Used::Permitted
            } else {
                Used::NotPermitted
            };
            Judging {
                acts: put(rest, key, entry.standing_so(Standing::Attempted)),
                clocks,
                gave: Gave::Attempted { attempt, used },
            }
        }
        None => Judging {
            acts: rest,
            clocks,
            gave: Gave::Attempted {
                attempt,
                used: Used::NoRight,
            },
        },
    }
}

/// Whether a withhold is the use the right permits: one as late is, where its reading was past
/// the deadline; one for the transport or for the run's scope is, since the right was not
/// judged at a reading.
fn withhold_used(why: &Why, deadline: &Deadline, clock: &BootClock) -> Used {
    match why {
        Why::Late { before } => {
            if within(deadline, clock, before) {
                Used::NotPermitted
            } else {
                Used::Permitted
            }
        }
        Why::Unready { reason: _ } | Why::OutOfScope => Used::Permitted,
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
            let used = withhold_used(&withhold.why, entry.deadline(), &writer.clock);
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

fn custodied(acts: Map<Instructed>, clocks: Vec<Seen>, arrived: &Arrived) -> Judging {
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
            ),
            Custody::Attempt { attempt } => attempted(acts, clocks, attempt, arrived.writer()),
            Custody::Withhold { withhold } => withheld(acts, clocks, withhold, arrived.writer()),
        },
    }
}

/// What the desk keeps at a cut.
pub struct View {
    descriptions: Descriptions,
    known: Writers,
    own: Opt<Own>,
    next: Mag,
    kept: Map<Entered>,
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
    /// The custodian's record of a write entered, as the fold judged the use.
    Attempted { attempt: Attempt, used: Used },
    /// The custodian's statement of a right used without a write, as the fold judged the use.
    Withheld { withhold: Withhold, used: Used },
    /// A frame not as described: the repair owed.
    Owed { owed: Owed },
}

/// How the fold judged an instruction at its record.
pub enum Judged {
    /// Its claim's law holds of its act: it awaits a tie, until its deadline.
    Admitted,
    /// Its claim's law does not hold of its act. Nothing of it is ever sent.
    Refused,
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
    /// at a reading past the deadline, or a withhold as late at a reading within it. That is the
    /// custodian's defect. The act stands as the use says all the same, since what was done was
    /// done.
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
    NotAfter {
        as_it_was: View,
    },
    /// The record is past the cut: records before it were not applied.
    Ahead {
        as_it_was: View,
    },
}

/// A view extended by a record that is no frame, with each act its reading expired; or the view
/// as it was, where the record is not the next one.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Advanced {
    After { now: View, expired: Vec<Digest> },
    /// The record is at or before one applied.
    NotAfter { as_it_was: View },
    /// The record is past the cut: records before it were not applied.
    Ahead { as_it_was: View },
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
            OfWorld {
                kept: with_obligations(kept, &held),
                gave: Gave::World { held },
            }
        }
        Establishes::NotAsDescribed { of, place } => OfWorld {
            kept,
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

/// A desk's state after a record judged, before its reading closes anything.
struct Stepped {
    acts: Map<Instructed>,
    clocks: Vec<Seen>,
    kept: Map<Entered>,
    gave: Gave,
}

/// The view with one more record, which is after every record it has applied.
fn extended(before: View, arrived: Arrived) -> Extended {
    let View {
        descriptions,
        known,
        own,
        next: _,
        kept,
    } = before;
    let after = arrived.position().add(&Mag::one());
    match own {
        Opt::None => {
            let OfWorld { kept, gave } = of_world(&descriptions, &known, kept, &arrived);
            Extended {
                now: View {
                    descriptions,
                    known,
                    own: Opt::None,
                    next: after,
                    kept,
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
            } = value;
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
            } = if on_instructions {
                let Judging { acts, clocks, gave } = instructed(acts, clocks, &arrived);
                Stepped {
                    acts,
                    clocks,
                    kept,
                    gave,
                }
            } else if on_custody {
                let Judging { acts, clocks, gave } = custodied(acts, clocks, &arrived);
                Stepped {
                    acts,
                    clocks,
                    kept,
                    gave,
                }
            } else {
                let OfWorld { kept, gave } = of_world(&descriptions, &known, kept, &arrived);
                Stepped {
                    acts,
                    clocks,
                    kept,
                    gave,
                }
            };
            let Swept {
                clocks,
                acts,
                expired,
            } = swept(clocks, acts);
            Extended {
                now: View {
                    descriptions,
                    known,
                    own: Opt::Some {
                        value: Own {
                            instructs_on,
                            sends_on,
                            acts,
                            clocks,
                        },
                    },
                    next: after,
                    kept,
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

impl View {
    /// The view of the empty prefix, under these descriptions and these writers.
    pub fn under(descriptions: Descriptions, known: Writers) -> View {
        View {
            descriptions,
            known,
            own: Opt::None,
            next: Mag::zero(),
            kept: Map::Empty,
        }
    }

    /// The view of the empty prefix of a desk: under these descriptions and writers, with the
    /// desk's two channels, on which nothing has been stated. None where a description is of
    /// either (each has one reading, the kernel's own), or where the two are one channel.
    pub fn of_desk(descriptions: Descriptions, known: Writers, desk: Desk) -> Option<View> {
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
                own: Opt::Some {
                    value: Own {
                        instructs_on,
                        sends_on,
                        acts: Map::Empty,
                        clocks: Vec::new(),
                    },
                },
                next: Mag::zero(),
                kept: Map::Empty,
            })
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
                    own,
                    next: _,
                    kept,
                } = self;
                let after = unframed.position().add(&Mag::one());
                match own {
                    Opt::None => Advanced::After {
                        now: View {
                            descriptions,
                            known,
                            own: Opt::None,
                            next: after,
                            kept,
                        },
                        expired: Vec::new(),
                    },
                    Opt::Some { value } => {
                        let Own {
                            instructs_on,
                            sends_on,
                            acts,
                            clocks,
                        } = value;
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
                        } = swept(clocks, acts);
                        Advanced::After {
                            now: View {
                                descriptions,
                                known,
                                own: Opt::Some {
                                    value: Own {
                                        instructs_on,
                                        sends_on,
                                        acts,
                                        clocks,
                                    },
                                },
                                next: after,
                                kept,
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
            Read::Whole {
                mechanism: _,
                range: _,
            } => Reply::NotFixed {
                wants: Wanted::Coverage { of: read.clone() },
            },
        }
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
        Additional, Binding, Citation, Code, CodeSlot, Condition, Description, Group, Key, KeyAt,
        Measure, NameSlot, NumberAt, NumberSlot, Output, Part, Presence, Shape, SideSlot, Telling,
        Template, TextAt, TextSlot, VenueTemplate, Written,
    };
    use crate::evidence::{
        in_force, Arrived, BootClock, Channel, Descriptions, Flow, Projected, Reading, Stamp,
        Unframed, Writer,
    };
    use crate::history::{
        DeskWorkKind, EntryKey, Mechanism, Occurrence, Side, VenueEntry, Written as Entry,
    };
    use crate::instruct::{
        custody_to, instruction_to, Attempt, Claim, Custody, Deadline, Instruction, Intent,
        Returned, Standing, Tie, Why, Withhold,
    };
    use crate::name::{Agreement, Asset, Protocol, Scoped, Step};
    use crate::num::{Mag, PosQ, Q};
    use crate::opt::Opt;
    use crate::ordered::{height_of, Map};
    use crate::schema::{ByteSpan, Digest, Route};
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
        }
    }

    fn received(channel: &str) -> Flow {
        Flow::Received {
            origin: held("an origin"),
            channel: held(channel),
        }
    }

    /// Four channels of two rows. The venue speaks on two, its book and its refusals, and a
    /// relay on the other two, of the same.
    fn descriptions() -> Descriptions {
        let channel = |name: &str, party: &str, row: usize| Channel {
            flow: received(name),
            party: code("party", party),
            telling: Telling::Row { row },
        };
        in_force(
            vec![
                channel("the venue's feed", "the venue", 0),
                channel("a relay's feed", "a relay", 0),
                channel("the venue's refusals", "the venue", 1),
                channel("a relay's refusals", "a relay", 1),
            ],
            vec![level(), refusal()],
        )
        .expect("the descriptions are in force")
    }

    fn venue_writes(kind: LogKind) -> Writes {
        Writes {
            kind,
            registry: held("listing"),
            party: code("party", "the venue"),
            by: passage(),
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
        Arrived::from_delivered(
            Mag::from_u64(position),
            flow,
            read_at(ns),
            writer,
            identity,
            frame,
        )
    }

    /// A record that is no frame, at a place on the tape, written by a run at a reading of its
    /// clock, and whether it begins that run.
    fn unframed(position: u64, ns: u64, writer: Writer, begins: bool) -> Unframed {
        Unframed::from_delivered(Mag::from_u64(position), read_at(ns), writer, begins)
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
            | Gave::Withheld { .. } => panic!("the record owes a repair"),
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
                        | VenueEntry::Attestation { .. } => panic!("the entry is a refusal"),
                    },
                    Entry::Publisher { .. }
                    | Entry::Power { .. }
                    | Entry::Rail { .. }
                    | Entry::Keeper { .. }
                    | Entry::Issuer { .. }
                    | Entry::Parties { .. } => panic!("the entry is a venue's"),
                }
            }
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
            let seen = View::under(descriptions(), known);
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
        let seen = View::under(descriptions(), the_venue_writes_its_books());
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
        let seen = View::under(descriptions(), the_venue_writes_its_books());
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
                registry: held("refusals"),
                through: Opt::None,
            },
        };
        assert!(wants_coverage(&seen.reply(&whole)));
    }

    /// Two constitutive statements that disagree under one key fix neither: what would fix it
    /// is the writer's read-back. The same entry stated twice is one entry.
    #[test]
    fn two_statements_that_disagree_fix_nothing() {
        let twice = |second: &str| {
            let seen = View::under(descriptions(), the_venue_writes_its_books());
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
        let seen = View::under(descriptions(), the_venue_writes_its_books());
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
            View::under(descriptions(), the_venue_writes_its_books()),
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
            View::under(descriptions(), the_venue_writes_its_books()),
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

    /// A kind of log in a registry has one writer: two statements of it are not who writes.
    #[test]
    fn a_kind_of_log_in_a_registry_has_one_writer() {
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
            kept = kept_with(kept, place(&one), one);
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
        let kept = kept_with(kept, place(&again), again);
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
        let kept = kept_with(kept, place(&other), other);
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

    // The desk's acts.

    fn desk() -> Desk {
        Desk {
            instructs_on: held("the desk's instructions"),
            sends_on: held("the custodian's statements"),
        }
    }

    fn a_desk_s_view() -> View {
        View::of_desk(descriptions(), the_venue_writes_its_books(), desk())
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

    fn usd() -> Asset {
        Asset::of(Scoped::of(b"iso4217", b"USD"))
    }

    fn work(max_cost: u64) -> Intent {
        Intent::DeskWork {
            kind: DeskWorkKind::Fetch,
            cost_asset: usd(),
            max_cost: Q::from_u64(max_cost),
        }
    }

    fn an_order() -> Intent {
        let account = Agreement::of(Scoped::of(b"accounts", b"A"));
        Intent::Order {
            route: Route {
                account: account.clone(),
                agreements: vec![account],
                listing: Agreement::of(Scoped::of(b"listing", b"KXBTC")),
            },
            protocol: Protocol::of(Scoped::of(b"protocol", b"a book")),
            step: Step::of(Scoped::of(b"step", b"create")),
            listing: Agreement::of(Scoped::of(b"listing", b"KXBTC")),
            side: Side::Buy,
            price: Q::from_u64(1),
            quantity: Q::from_u64(1),
        }
    }

    fn instructing(act: Intent, deadline: Deadline) -> Instruction {
        Instruction {
            follows: Opt::None,
            act,
            claim: Claim::CostsNothing,
            deadline,
        }
    }

    /// A fetch that costs nothing, to be committed by a reading of the first boot's clock.
    fn a_fetch(last: u64) -> Instruction {
        instructing(work(0), on(first_boot(), last))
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
            | Gave::Owed { .. } => panic!("the record is a tie"),
        }
    }

    fn used(gave: &Gave) -> &Used {
        match gave {
            Gave::Attempted { used, .. } | Gave::Withheld { used, .. } => used,
            Gave::World { .. }
            | Gave::Instructed { .. }
            | Gave::Tied { .. }
            | Gave::Owed { .. } => panic!("the record is a use of the right"),
        }
    }

    fn standing(seen: &View, id: u8) -> Option<Standing> {
        seen.act(&digest(id)).map(|entry| entry.standing())
    }

    /// A desk's view with the act of digest 11 admitted at reading 100, to be committed by
    /// reading 1,000 of the first boot's clock.
    fn admitted() -> View {
        let (seen, gave) = applied(a_desk_s_view(), instructed(0, 100, 11, &a_fetch(1_000)));
        assert!(matches!(judged(&gave), Judged::Admitted));
        seen
    }

    /// The same, and tied at reading 500.
    fn eligible() -> View {
        let (seen, gave) = applied(admitted(), custody(1, 500, first_boot(), a_tie(11)));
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
        let (seen, gave) = applied(seen, instructed(1, 110, 11, &a_fetch(1_000)));
        assert!(matches!(judged(&gave), Judged::Again));
        let (seen, gave) = applied(seen, instructed(2, 120, 12, &a_fetch(1_000)));
        assert!(matches!(judged(&gave), Judged::Admitted));
        assert!(seen.awaiting() == vec![digest(11), digest(12)]);
        // Work that may cost, and an order, are refused by the one law there is.
        let priced = instructing(work(5), on(first_boot(), 1_000));
        let (seen, gave) = applied(seen, instructed(3, 130, 13, &priced));
        assert!(matches!(judged(&gave), Judged::Refused));
        let order = instructing(an_order(), on(first_boot(), 1_000));
        let (seen, gave) = applied(seen, instructed(4, 140, 14, &order));
        assert!(matches!(judged(&gave), Judged::Refused));
        assert!(standing(&seen, 13) == Some(Standing::Refused));
        assert!(seen.awaiting() == vec![digest(11), digest(12)]);
    }

    /// An instruction whose deadline is of another clock than its record's, or which the tape
    /// already proves over at its record, is kept by no one: no tie can ever make it eligible.
    #[test]
    fn an_instruction_that_cannot_be_met_is_kept_by_no_one() {
        let elsewhere = instructing(work(0), on(clock_of("a host", "another boot"), 1_000));
        let (seen, gave) = applied(a_desk_s_view(), instructed(0, 100, 11, &elsewhere));
        assert!(matches!(judged(&gave), Judged::Unmeetable));
        assert!(seen.act(&digest(11)).is_none());
        // A record read at 2,000 is placed first; the instruction, read at 1,500, after it.
        let seen = after(a_desk_s_view(), world_at(0, 2_000, first_boot()));
        let (seen, gave) = applied(seen, instructed(1, 1_500, 12, &a_fetch(1_999)));
        assert!(matches!(judged(&gave), Judged::Unmeetable));
        // The control: a deadline the tape does not prove over.
        let (seen, gave) = applied(seen, instructed(2, 1_500, 13, &a_fetch(2_000)));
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
        let (_, gave) = applied(seen, instructed(4, 950, 11, &a_fetch(1_000)));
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
        let fetch = instructing(work(0), on(native.clone(), 1_000_000));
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
        let on_c = instructing(work(0), on(domain("C", "CLOCK_BOOTTIME"), 1_000));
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

    /// A use counts only from the run that tied the act. Where the tying run entered the write and
    /// died before stating it, its successor's withhold or attempt holds no right and changes
    /// nothing: the effect stays open past its deadline, until the venue settles it.
    #[test]
    fn a_use_counts_only_from_the_run_that_tied_the_act() {
        let seen = eligible();
        match seen.act(&digest(11)).map(|entry| entry.tied().clone()) {
            Some(Opt::Some { value }) => {
                assert!(value.run == Mag::from_u64(1) && matches!(value.key, Opt::None));
            }
            Some(Opt::None) | None => panic!("the tie bound the act to its run"),
        }
        let successor = run_on(2, first_boot());
        let (seen, _) = advanced_by(seen, unframed(2, 600, successor.clone(), true));
        let out_of_scope = a_withhold(11, Why::OutOfScope);
        let (seen, gave) = applied(seen, custody_by(3, 610, successor.clone(), out_of_scope));
        assert!(matches!(used(&gave), Used::NoRight));
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
        let (seen, gave) = applied(seen, custody_by(4, 620, successor, an_attempt(11, 620)));
        assert!(matches!(used(&gave), Used::NoRight));
        let seen = after(seen, world_at(5, 9_000, first_boot()));
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
    }

    /// `eligible_never_expires`, and an open effect is kept: an eligible act, and an attempted
    /// one, are kept past their deadline, since their effect may have reached the venue.
    #[test]
    fn an_open_effect_is_kept_past_its_deadline() {
        let (seen, _, expired) = stepped(eligible(), world_at(2, 5_000, first_boot()));
        assert!(expired.is_empty());
        assert!(standing(&seen, 11) == Some(Standing::Eligible));
        let (seen, gave) = applied(seen, custody(3, 5_001, first_boot(), an_attempt(11, 900)));
        assert!(matches!(used(&gave), Used::Permitted));
        let seen = after(seen, world_at(4, 9_000, first_boot()));
        assert!(standing(&seen, 11) == Some(Standing::Attempted));
    }

    /// `right_used_at_most_once` and `withheld_never_attempted`: the first use of the right is
    /// the one, and each use is judged at its reading.
    #[test]
    fn the_right_is_used_once_and_judged_at_its_reading() {
        let (seen, gave) = applied(eligible(), custody(2, 950, first_boot(), an_attempt(11, 900)));
        assert!(matches!(used(&gave), Used::Permitted));
        assert!(standing(&seen, 11) == Some(Standing::Attempted));
        let (seen, gave) = applied(
            seen,
            custody(3, 960, first_boot(), a_withhold(11, Why::OutOfScope)),
        );
        assert!(matches!(used(&gave), Used::NoRight));
        assert!(standing(&seen, 11) == Some(Standing::Attempted));
        // A use of an act that awaits a tie still holds no right.
        let (seen, gave) = applied(admitted(), custody(1, 500, first_boot(), an_attempt(11, 500)));
        assert!(matches!(used(&gave), Used::NoRight));
        assert!(standing(&seen, 11) == Some(Standing::Admitted));
        // Each use against the reading it was judged at.
        let use_of = |statement: Custody| {
            let (seen, gave) = applied(eligible(), custody(2, 950, first_boot(), statement));
            (matches!(used(&gave), Used::Permitted), standing(&seen, 11))
        };
        let late = |before: u64| Why::Late {
            before: Mag::from_u64(before),
        };
        assert!(use_of(an_attempt(11, 1_001)) == (false, Some(Standing::Attempted)));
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
        let priced = instructing(work(5), on(first_boot(), 1_000));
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
        let no_desk = View::under(descriptions(), the_venue_writes_its_books());
        assert!(!no_desk.may_still_send(&digest(11), &first_boot(), &Mag::from_u64(5)));
        assert!(no_desk.awaiting().is_empty());
    }

    /// What awaits a tie is given in the order it falls due: by deadline, then by identity.
    #[test]
    fn acts_await_a_tie_in_the_order_they_fall_due() {
        let seen = after(a_desk_s_view(), instructed(0, 100, 11, &a_fetch(3_000)));
        let seen = after(seen, instructed(1, 110, 12, &a_fetch(1_000)));
        let seen = after(seen, instructed(2, 120, 13, &a_fetch(20_000)));
        let seen = after(seen, instructed(3, 130, 10, &a_fetch(3_000)));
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
                }],
                vec![level()],
            )
            .expect("the descriptions are in force")
        };
        let known = || the_venue_writes_its_books();
        assert!(View::of_desk(with_a_row_of("the desk's instructions"), known(), desk()).is_none());
        assert!(
            View::of_desk(with_a_row_of("the custodian's statements"), known(), desk()).is_none()
        );
        let one_channel = Desk {
            instructs_on: held("one"),
            sends_on: held("one"),
        };
        assert!(View::of_desk(descriptions(), known(), one_channel).is_none());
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
            root: instruction_to(&a_fetch(1_000)),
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
}
