//! The view at a cut: what the desk keeps of the world's logs, and what it replies to a read.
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
//!   the desk had it from there. History is no exception: a keeper's account history or a
//!   vendor's archive is received through the recorder like anything else, and what it states
//!   is of the past.
//! - **A repair owed.** A record whose frame is not as described established nothing. That is a
//!   defect of the desk's description, held as what it is, with the reading and the place. It
//!   is no state of the world, and no reply reads it as one.
//! - **A statement of the principal's, or an instruction of the desk's**, taken into the desk's
//!   own logs, with the hand-off the fold released where it admitted an instruction.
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
//! entry, or two that disagree. It is filed by log and key in a balanced tree, so a read is
//! logarithmic in what is kept, and an entry stated again is the one entry.
//!
//! Market data passes through: a venue's books, its trades and its statements of what its own
//! logs determine, and a publisher's reports. The proposer and the learned state read them from
//! what `apply` gives. A law that reads a window of them (a fix recomputed under its terms; the
//! outcome a reading is scored against) brings the window the view keeps, and until one does, a
//! read of market data finds nothing kept under its key.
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
//! Not fixed is not a failure. It is what the evidence in hand does not settle, and it is
//! genuine: the world's log is not in hand, or not yet agreed.
//!
//! A read under a key is fixed by one constitutive entry under it. The same entry stated twice
//! is one entry. A keeper's attestation is an entry of the keeper's log like any other, so it
//! fixes the read of its own key, which is how a balance is read with no whole log. A
//! reportive statement fixes nothing by itself.
//!
//! A range is the keys of one of the writer's registries, up to an instant where one is given.
//! A writer files one entry to a key, so a fill and a print are under different keys, and the
//! registry of an entry's key is already the part of the log it belongs to. Coverage of a
//! venue's prints therefore says nothing of its fills, by the form of a range.
//!
//! No record yet gives coverage (a paged read through its end, one exchange complete), so no
//! read of a range is fixed. That is the true reply until coverage is held.
//!
//! ## The fold
//!
//! `View::under` is the view of the empty prefix under the descriptions and the writers given.
//! `apply` extends it by one record, where the record is after every record applied, and hands
//! back what the record gave. The descriptions and the writers are given for the whole prefix:
//! that they arrive as records of the reader's own channel, and that a record which changes
//! them means the prefix is read again, comes when the desk's own channels are read.
//!
//! ## The principal's statements
//!
//! A desk has a principal, who states mandates and stops on a channel of its own
//! (`View::of_desk`). A record on that channel is read by the kernel's own form of a statement
//! (`authority`), and by no row: a set of descriptions with one of that channel is not a
//! desk's. What it states enters the authority the view holds, attested as its record was
//! and held from the cut after it. A frame there that is not a statement's form established
//! nothing and is a repair owed, as any other frame that is not as described. A view with no
//! principal holds no authority, so nothing can be authorized from it.
//!
//! ## The desk's instructions
//!
//! The desk states its instructions on a channel of its own, each signed with the desk's own
//! key and read by the kernel's own form (`instruct`). The fold believes nothing an
//! instruction says. On applying its record the fold holds that the desk attested it,
//! establishes its claim of its act, asks the principal's authority whether the mandate it
//! names authorizes that at the record's cut and the instant of its stamp, and only then
//! charges the mandate and releases the hand-off, which `apply` gives with the view. An
//! instruction that is not admitted is held as that, charges nothing and releases nothing.
//! An instruction is its signed bytes: the same bytes again are the instruction held, and
//! any other bytes are another act. A desk is not its own principal: the party that
//! instructs is not the party that mandates.
//!
//! The custodian, the process that sends, ties each hand-off before its bytes leave, on a
//! third channel of the desk's own (`instruct::Tie`). A hand-off a tie names is spent: it may
//! never be sent again, whatever follows.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::authority::{numeral, principal_stated, AuthorityState, Statement};
use crate::description::{Citation, Code};
use crate::evidence::{
    establishes, Arrived, Assertion, Attested, Descriptions, Establishes, Flow, Projected, Reading,
    Stamp,
};
use crate::history::{EntryKey, Mechanism, Occurrence, VenueEntry, Written};
use crate::instant::UtcInstant;
use crate::instruct::{
    admitted, desk_stated, held_already, still_authorized, tie_from, tied, Handoff, Instructed,
    Instruction, Tie, WallClock,
};
use crate::name::{Party, Scoped};
use crate::num::{Cmp, Int, Mag, Sign};
use crate::opt::Opt;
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

/// A desk's principal: who it is, and the channel of statements its statements arrive on.
pub struct Principal {
    pub party: Code,
    pub states_on: Text,
}

/// A desk: the party it is, which attests its instructions; its principal; the channel its
/// own instructions are stated on; the channel its custodian ties what it sends on; and the
/// host's wall clock as its operator holds it.
pub struct Desk {
    pub party: Code,
    pub principal: Principal,
    pub instructs_on: Text,
    pub sends_on: Text,
    pub wall: WallClock,
}

/// What is the desk's own, as the view holds it: the party it is, the channels the principal
/// states on, the desk instructs on and the custodian ties on, the wall clock, what the
/// principal has stated and what has been charged, every instruction stated on the desk's
/// channel, and every tie.
struct Own {
    party: Party,
    states_on: Text,
    instructs_on: Text,
    sends_on: Text,
    wall: WallClock,
    state: AuthorityState,
    instructed: Vec<Instructed>,
    tied: Vec<Tie>,
}

// The record of obligations: what is stated under each log and key that the laws read, in a
// balanced search tree. Where an entry is filed is written as bytes, so that one comparison of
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

/// A balanced search tree from where an entry is filed to what is stated there. Every node's
/// two sides differ in height by one at most.
#[allow(
    clippy::large_enum_variant,
    reason = "a tree is built once a node at a time and moved only as its subtrees"
)]
enum Kept {
    Empty,
    Node {
        place: Vec<u8>,
        stated: Entered,
        height: usize,
        lower: Box<Kept>,
        higher: Box<Kept>,
    },
}

fn height_of(kept: &Kept) -> usize {
    match kept {
        Kept::Empty => 0,
        Kept::Node {
            place: _,
            stated: _,
            height,
            lower: _,
            higher: _,
        } => *height,
    }
}

/// A node over two sides, at the height they make.
fn joined(place: Vec<u8>, stated: Entered, lower: Kept, higher: Kept) -> Kept {
    let low = height_of(&lower);
    let high = height_of(&higher);
    let below = if low < high { high } else { low };
    Kept::Node {
        place,
        stated,
        height: below + 1,
        lower: Box::new(lower),
        higher: Box::new(higher),
    }
}

/// A node whose lower side's higher child is the taller, made level by turning that child up
/// into the node's place.
fn turned_twice_from_lower(
    place: Vec<u8>,
    stated: Entered,
    up: Vec<u8>,
    up_stated: Entered,
    outer: Kept,
    inner: Kept,
    higher: Kept,
) -> Kept {
    match inner {
        Kept::Empty => joined(
            up,
            up_stated,
            outer,
            joined(place, stated, Kept::Empty, higher),
        ),
        Kept::Node {
            place: middle,
            stated: middle_stated,
            height: _,
            lower: inner_lower,
            higher: inner_higher,
        } => joined(
            middle,
            middle_stated,
            joined(up, up_stated, outer, *inner_lower),
            joined(place, stated, *inner_higher, higher),
        ),
    }
}

/// A node whose lower side is two taller than its higher side, made level by turning the
/// lower side's root, or that root's higher child, up into the node's place.
fn rotated_from_lower(place: Vec<u8>, stated: Entered, lower: Kept, higher: Kept) -> Kept {
    match lower {
        Kept::Empty => joined(place, stated, Kept::Empty, higher),
        Kept::Node {
            place: up,
            stated: up_stated,
            height: _,
            lower: outer,
            higher: inner,
        } => {
            let outer_height = height_of(&outer);
            let inner_height = height_of(&inner);
            if outer_height < inner_height {
                turned_twice_from_lower(place, stated, up, up_stated, *outer, *inner, higher)
            } else {
                joined(up, up_stated, *outer, joined(place, stated, *inner, higher))
            }
        }
    }
}

/// A node whose higher side's lower child is the taller, made level by turning that child up
/// into the node's place.
fn turned_twice_from_higher(
    place: Vec<u8>,
    stated: Entered,
    up: Vec<u8>,
    up_stated: Entered,
    lower: Kept,
    inner: Kept,
    outer: Kept,
) -> Kept {
    match inner {
        Kept::Empty => joined(
            up,
            up_stated,
            joined(place, stated, lower, Kept::Empty),
            outer,
        ),
        Kept::Node {
            place: middle,
            stated: middle_stated,
            height: _,
            lower: inner_lower,
            higher: inner_higher,
        } => joined(
            middle,
            middle_stated,
            joined(place, stated, lower, *inner_lower),
            joined(up, up_stated, *inner_higher, outer),
        ),
    }
}

/// A node whose higher side is two taller than its lower side, made level by turning the
/// higher side's root, or that root's lower child, up into the node's place.
fn rotated_from_higher(place: Vec<u8>, stated: Entered, lower: Kept, higher: Kept) -> Kept {
    match higher {
        Kept::Empty => joined(place, stated, lower, Kept::Empty),
        Kept::Node {
            place: up,
            stated: up_stated,
            height: _,
            lower: inner,
            higher: outer,
        } => {
            let outer_height = height_of(&outer);
            let inner_height = height_of(&inner);
            if outer_height < inner_height {
                turned_twice_from_higher(place, stated, up, up_stated, lower, *inner, *outer)
            } else {
                joined(up, up_stated, joined(place, stated, lower, *inner), *outer)
            }
        }
    }
}

/// A node over two sides that differ in height by two at most, made level.
fn balanced(place: Vec<u8>, stated: Entered, lower: Kept, higher: Kept) -> Kept {
    let low = height_of(&lower);
    let high = height_of(&higher);
    if low > high + 1 {
        rotated_from_lower(place, stated, lower, higher)
    } else if high > low + 1 {
        rotated_from_higher(place, stated, lower, higher)
    } else {
        joined(place, stated, lower, higher)
    }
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

/// The order of two runs of bytes: by their first byte that differs, and a run before every
/// longer run it begins.
fn bytes_compare(left: &[u8], right: &[u8]) -> Cmp {
    let mut i: usize = 0;
    loop {
        if i == left.len() {
            if i == right.len() {
                return Cmp::Equal;
            }
            return Cmp::Less;
        }
        if i == right.len() {
            return Cmp::Greater;
        }
        if left[i] < right[i] {
            return Cmp::Less;
        }
        if left[i] > right[i] {
            return Cmp::Greater;
        }
        i += 1;
    }
}

/// The tree with one more statement of an entry under where it is filed.
fn kept_with(kept: Kept, place: Vec<u8>, entry: Occurrence) -> Kept {
    match kept {
        Kept::Empty => joined(place, Entered::One { entry }, Kept::Empty, Kept::Empty),
        Kept::Node {
            place: here,
            stated,
            height,
            lower,
            higher,
        } => {
            let order = bytes_compare(&place, &here);
            match order {
                Cmp::Less => balanced(here, stated, kept_with(*lower, place, entry), *higher),
                Cmp::Greater => balanced(here, stated, *lower, kept_with(*higher, place, entry)),
                Cmp::Equal => Kept::Node {
                    place: here,
                    stated: again(stated, entry),
                    height,
                    lower,
                    higher,
                },
            }
        }
    }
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

/// What the tree holds under where an entry is filed.
fn under_place(kept: &Kept, place: &[u8]) -> Under {
    match kept {
        Kept::Empty => Under::Nothing,
        Kept::Node {
            place: here,
            stated,
            height: _,
            lower,
            higher,
        } => {
            let order = bytes_compare(place, here);
            match order {
                Cmp::Less => under_place(lower, place),
                Cmp::Greater => under_place(higher, place),
                Cmp::Equal => under_entered(stated),
            }
        }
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
fn kept_one(kept: Kept, one: &Held) -> Kept {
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
fn with_obligations(kept: Kept, held: &[Held]) -> Kept {
    let mut out = kept;
    let mut i: usize = 0;
    while i < held.len() {
        out = kept_one(out, &held[i]);
        i += 1;
    }
    out
}

/// What the desk keeps at a cut.
pub struct View {
    descriptions: Descriptions,
    known: Writers,
    own: Opt<Own>,
    next: Mag,
    kept: Kept,
}

/// What one record gave the view.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Gave {
    /// A frame of the world as described: each assertion it established, with its force.
    World { held: Vec<Held> },
    /// A statement on the principal's channel, taken into its authority.
    Stated,
    /// An instruction on the desk's channel, taken into the desk's log, with the hand-off the
    /// fold released where it admitted it.
    Instructed { released: Opt<Handoff> },
    /// The custodian's tie of a hand-off, which spends it.
    Tied { tie: Tie },
    /// A frame not as described: the repair owed.
    Owed { owed: Owed },
}

/// A view extended by a record, with what the record gave; or the view as it was, where the
/// record is not after those applied.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and taken apart at once by the caller"
)]
pub enum Applied {
    After { now: View, gave: Gave },
    NotAfter { as_it_was: View },
}

/// A view extended by a record, and what the record gave.
struct Extended {
    now: View,
    gave: Gave,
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

/// The view with one more record that is a frame of a described flow, or of none.
fn with_frame(
    descriptions: Descriptions,
    known: Writers,
    own: Opt<Own>,
    kept: Kept,
    arrived: Arrived,
) -> Extended {
    let after = arrived.position().add(&Mag::one());
    match establishes(&descriptions, &arrived) {
        Establishes::What { assertions } => {
            let held = forced(assertions, &known);
            let kept = with_obligations(kept, &held);
            Extended {
                now: View {
                    descriptions,
                    known,
                    own,
                    next: after,
                    kept,
                },
                gave: Gave::World { held },
            }
        }
        Establishes::NotAsDescribed { of, place } => {
            let owed = Owed {
                position: arrived.position().clone(),
                flow: arrived.flow().clone(),
                reading: of,
                place,
            };
            Extended {
                now: View {
                    descriptions,
                    known,
                    own,
                    next: after,
                    kept,
                },
                gave: Gave::Owed { owed },
            }
        }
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

/// What a record on the principal's channel says: a statement, or nothing, with the
/// description its frame was read against.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and folded at once"
)]
enum Heard {
    Statement { statement: Statement },
    Nothing { of: Reading },
}

fn heard(arrived: &Arrived) -> Heard {
    match arrived.frame() {
        Projected::NotOfItsGrammar => Heard::Nothing { of: Reading::Codec },
        Projected::Tree { root } => match principal_stated(root) {
            Some(statement) => Heard::Statement { statement },
            None => Heard::Nothing {
                of: Reading::Statement,
            },
        },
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

/// What a record on the principal's channel comes to: the authority, and what it gave.
struct Told {
    state: AuthorityState,
    gave: Gave,
}

fn told(state: AuthorityState, arrived: &Arrived, after: &Mag) -> Told {
    match heard(arrived) {
        Heard::Statement { statement } => Told {
            state: state.stating(statement, arrived.attested().clone(), after.clone()),
            gave: Gave::Stated,
        },
        Heard::Nothing { of } => Told {
            state,
            gave: Gave::Owed {
                owed: owing(arrived, of),
            },
        },
    }
}

/// The view with one more record that is on the principal's channel.
fn with_statement(
    descriptions: Descriptions,
    known: Writers,
    own: Own,
    kept: Kept,
    arrived: Arrived,
) -> Extended {
    let after = arrived.position().add(&Mag::one());
    let Own {
        party,
        states_on,
        instructs_on,
        sends_on,
        wall,
        state,
        instructed,
        tied,
    } = own;
    let Told { state, gave } = told(state, &arrived, &after);
    Extended {
        now: View {
            descriptions,
            known,
            own: Opt::Some {
                value: Own {
                    party,
                    states_on,
                    instructs_on,
                    sends_on,
                    wall,
                    state,
                    instructed,
                    tied,
                },
            },
            next: after,
            kept,
        },
        gave,
    }
}

/// What a record on the desk's channel says: an instruction, or nothing, with the description
/// its frame was read against.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is made for a record and folded at once"
)]
enum HeardAct {
    Instruction { instruction: Instruction },
    Nothing { of: Reading },
}

fn heard_act(arrived: &Arrived) -> HeardAct {
    match arrived.frame() {
        Projected::NotOfItsGrammar => HeardAct::Nothing { of: Reading::Codec },
        Projected::Tree { root } => match desk_stated(root) {
            Some(instruction) => HeardAct::Instruction { instruction },
            None => HeardAct::Nothing {
                of: Reading::Statement,
            },
        },
    }
}

fn with_instructed(so_far: Vec<Instructed>, entry: Instructed) -> Vec<Instructed> {
    let mut instructed = so_far;
    instructed.push(entry);
    instructed
}

/// What taking up a new instruction comes to: the authority, the desk's log, and the hand-off
/// where the fold admitted it.
struct TakenUp {
    state: AuthorityState,
    instructed: Vec<Instructed>,
    released: Opt<Handoff>,
}

/// A new instruction the desk attested, taken up at its record: admitted, with its mandate
/// charged and its hand-off released, or held as not admitted.
fn taken_up(
    state: AuthorityState,
    instructed: Vec<Instructed>,
    instruction: Instruction,
    attested: Attested,
    arrived: &Arrived,
    at_utc: &UtcInstant,
) -> TakenUp {
    let after = arrived.position().add(&Mag::one());
    match admitted(&state, &instruction, &after, at_utc) {
        Opt::Some { value } => {
            let state = state.charged(&instruction.mandate, &value);
            let released = Handoff::release(&instruction, attested.digest(), arrived.position());
            let entry = Instructed::of(
                instruction,
                arrived.position().clone(),
                Opt::Some { value: attested },
                true,
            );
            TakenUp {
                state,
                instructed: with_instructed(instructed, entry),
                released: Opt::Some { value: released },
            }
        }
        Opt::None => {
            let entry = Instructed::of(
                instruction,
                arrived.position().clone(),
                Opt::Some { value: attested },
                false,
            );
            TakenUp {
                state,
                instructed: with_instructed(instructed, entry),
                released: Opt::None,
            }
        }
    }
}

/// What a record on the desk's channel comes to: the authority, the desk's log, and what the
/// record gave.
struct Acted {
    state: AuthorityState,
    instructed: Vec<Instructed>,
    gave: Gave,
}

/// The attestation of a record, where the desk gave it.
fn by_the_desk(desk: &Party, attested: &Opt<Attested>) -> Option<Attested> {
    match attested {
        Opt::Some { value } => {
            if *value.party() == *desk {
                Some(value.clone())
            } else {
                None
            }
        }
        Opt::None => None,
    }
}

/// What an instruction the desk attested comes to: nothing new where its signed bytes are
/// held already, and otherwise what taking it up gives.
fn signed_by_the_desk(
    state: AuthorityState,
    instructed: Vec<Instructed>,
    instruction: Instruction,
    attested: Attested,
    arrived: &Arrived,
    at_utc: &UtcInstant,
) -> Acted {
    let again = held_already(&instructed, &attested);
    if again {
        Acted {
            state,
            instructed,
            gave: Gave::Instructed {
                released: Opt::None,
            },
        }
    } else {
        let TakenUp {
            state,
            instructed,
            released,
        } = taken_up(state, instructed, instruction, attested, arrived, at_utc);
        Acted {
            state,
            instructed,
            gave: Gave::Instructed { released },
        }
    }
}

fn acted(
    state: AuthorityState,
    instructed: Vec<Instructed>,
    desk: &Party,
    arrived: &Arrived,
    at_utc: &UtcInstant,
) -> Acted {
    match heard_act(arrived) {
        HeardAct::Nothing { of } => Acted {
            state,
            instructed,
            gave: Gave::Owed {
                owed: owing(arrived, of),
            },
        },
        HeardAct::Instruction { instruction } => match by_the_desk(desk, arrived.attested()) {
            Some(attested) => {
                signed_by_the_desk(state, instructed, instruction, attested, arrived, at_utc)
            }
            None => {
                let entry = Instructed::of(
                    instruction,
                    arrived.position().clone(),
                    arrived.attested().clone(),
                    false,
                );
                Acted {
                    state,
                    instructed: with_instructed(instructed, entry),
                    gave: Gave::Instructed {
                        released: Opt::None,
                    },
                }
            }
        },
    }
}

/// The view with one more record that is on the desk's own channel of instructions.
fn with_instruction(
    descriptions: Descriptions,
    known: Writers,
    own: Own,
    kept: Kept,
    arrived: Arrived,
) -> Extended {
    let after = arrived.position().add(&Mag::one());
    let Own {
        party,
        states_on,
        instructs_on,
        sends_on,
        wall,
        state,
        instructed,
        tied,
    } = own;
    let at_utc = wall.instant_of(arrived.stamp());
    let Acted {
        state,
        instructed,
        gave,
    } = acted(state, instructed, &party, &arrived, &at_utc);
    Extended {
        now: View {
            descriptions,
            known,
            own: Opt::Some {
                value: Own {
                    party,
                    states_on,
                    instructs_on,
                    sends_on,
                    wall,
                    state,
                    instructed,
                    tied,
                },
            },
            next: after,
            kept,
        },
        gave,
    }
}

/// What a record on the custodian's channel says: a tie, or nothing, with the description its
/// frame was read against.
enum HeardTie {
    Tie { tie: Tie },
    Nothing { of: Reading },
}

fn heard_tie(arrived: &Arrived) -> HeardTie {
    match arrived.frame() {
        Projected::NotOfItsGrammar => HeardTie::Nothing { of: Reading::Codec },
        Projected::Tree { root } => match tie_from(root) {
            Some(tie) => HeardTie::Tie { tie },
            None => HeardTie::Nothing {
                of: Reading::Statement,
            },
        },
    }
}

fn with_tie_held(so_far: Vec<Tie>, tie: Tie) -> Vec<Tie> {
    let mut out = so_far;
    out.push(tie);
    out
}

/// What a record on the custodian's channel comes to: the ties held, and what it gave.
struct Tying {
    tied: Vec<Tie>,
    gave: Gave,
}

fn tying(tied: Vec<Tie>, arrived: &Arrived) -> Tying {
    match heard_tie(arrived) {
        HeardTie::Tie { tie } => Tying {
            tied: with_tie_held(tied, tie.clone()),
            gave: Gave::Tied { tie },
        },
        HeardTie::Nothing { of } => Tying {
            tied,
            gave: Gave::Owed {
                owed: owing(arrived, of),
            },
        },
    }
}

/// The view with one more record that is on the custodian's channel of ties.
fn with_tie(
    descriptions: Descriptions,
    known: Writers,
    own: Own,
    kept: Kept,
    arrived: Arrived,
) -> Extended {
    let after = arrived.position().add(&Mag::one());
    let Own {
        party,
        states_on,
        instructs_on,
        sends_on,
        wall,
        state,
        instructed,
        tied,
    } = own;
    let Tying { tied, gave } = tying(tied, &arrived);
    Extended {
        now: View {
            descriptions,
            known,
            own: Opt::Some {
                value: Own {
                    party,
                    states_on,
                    instructs_on,
                    sends_on,
                    wall,
                    state,
                    instructed,
                    tied,
                },
            },
            next: after,
            kept,
        },
        gave,
    }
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
    match own {
        Opt::None => with_frame(descriptions, known, Opt::None, kept, arrived),
        Opt::Some { value } => {
            if is_stated_on(&value.states_on, arrived.flow()) {
                with_statement(descriptions, known, value, kept, arrived)
            } else if is_stated_on(&value.instructs_on, arrived.flow()) {
                with_instruction(descriptions, known, value, kept, arrived)
            } else if is_stated_on(&value.sends_on, arrived.flow()) {
                with_tie(descriptions, known, value, kept, arrived)
            } else {
                with_frame(descriptions, known, Opt::Some { value }, kept, arrived)
            }
        }
    }
}

fn with_entry(so_far: Vec<Occurrence>, entry: Occurrence) -> Vec<Occurrence> {
    let mut entries = so_far;
    entries.push(entry);
    entries
}

impl View {
    /// The view of the empty prefix, under these descriptions and these writers.
    pub fn under(descriptions: Descriptions, known: Writers) -> View {
        View {
            descriptions,
            known,
            own: Opt::None,
            next: Mag::zero(),
            kept: Kept::Empty,
        }
    }

    /// The view of the empty prefix of a desk: under these descriptions and writers, with
    /// this principal, who has stated nothing, and the desk's own channel of instructions,
    /// on which nothing has been stated. None where a description is of any of the desk's
    /// three channels (each has one reading, which is the kernel's own), where two of them are
    /// one channel, or where the desk is its own principal: the party that instructs is not
    /// the party that mandates.
    pub fn of_desk(descriptions: Descriptions, known: Writers, desk: Desk) -> Option<View> {
        let Desk {
            party,
            principal,
            instructs_on,
            sends_on,
            wall,
        } = desk;
        let Principal {
            party: principal_party,
            states_on,
        } = principal;
        let principal_s_described = descriptions.describes(&Flow::Stated {
            channel: states_on.clone(),
        });
        let desk_s_described = descriptions.describes(&Flow::Stated {
            channel: instructs_on.clone(),
        });
        let custodian_s_described = descriptions.describes(&Flow::Stated {
            channel: sends_on.clone(),
        });
        let stated_and_instructed = states_on.is(instructs_on.bytes());
        let stated_and_sent = states_on.is(sends_on.bytes());
        let instructed_and_sent = instructs_on.is(sends_on.bytes());
        let one_channel = either(
            either(stated_and_instructed, stated_and_sent),
            instructed_and_sent,
        );
        let speaks_as = party_of(&party);
        let one_party = speaks_as == party_of(&principal_party);
        let described = either(
            either(principal_s_described, desk_s_described),
            custodian_s_described,
        );
        let not_two = either(one_channel, one_party);
        if either(described, not_two) {
            None
        } else {
            Some(View {
                descriptions,
                known,
                own: Opt::Some {
                    value: Own {
                        party: speaks_as,
                        states_on,
                        instructs_on,
                        sends_on,
                        wall,
                        state: AuthorityState::of(&principal_party),
                        instructed: Vec::new(),
                        tied: Vec::new(),
                    },
                },
                next: Mag::zero(),
                kept: Kept::Empty,
            })
        }
    }

    /// What the principal has stated and what has been charged to it, where the desk has a
    /// principal.
    pub fn authority_state(&self) -> Option<&AuthorityState> {
        match &self.own {
            Opt::Some { value } => Some(&value.state),
            Opt::None => None,
        }
    }

    /// Every instruction stated on the desk's channel, in the order of their records, with
    /// who attested it and whether the fold admitted it: each the desk attested once, by its
    /// signed bytes. Where this is a desk's view.
    pub fn instructed(&self) -> Option<&Vec<Instructed>> {
        match &self.own {
            Opt::Some { value } => Some(&value.instructed),
            Opt::None => None,
        }
    }

    /// Whether a hand-off may still be put on the wire, at this view's cut and at the instant
    /// of a stamp of the host's clocks: the mandate it was charged to still stands for its
    /// act, and no tie has spent it. Nothing is charged again.
    pub fn may_still_send(&self, handoff: &Handoff, stamp: &Stamp) -> bool {
        match &self.own {
            Opt::Some { value } => {
                let at_utc = value.wall.instant_of(stamp);
                let standing = still_authorized(&value.state, handoff, &self.next, &at_utc);
                let spent = tied(&value.tied, handoff.instruction());
                both(standing, !spent)
            }
            Opt::None => false,
        }
    }

    /// The cut: every record before this position has been applied or passed.
    pub fn next(&self) -> &Mag {
        &self.next
    }

    /// The view with this record, and what the record gave, where the record is after every
    /// record applied. A record at or before one applied does not extend a prefix, and the
    /// view is given back as it was.
    pub fn apply(self, arrived: Arrived) -> Applied {
        match arrived.position().compare(&self.next) {
            Cmp::Less => Applied::NotAfter { as_it_was: self },
            Cmp::Equal | Cmp::Greater => {
                let Extended { now, gave } = extended(self, arrived);
                Applied::After { now, gave }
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
    //! channels, on records as they arrive.

    use super::{
        height_of, kept_with, place_of, under_place, writers, Applied, Desk, Force, Gave, Held,
        Kept, LogKind, Owed, Principal, Range, Read, Reply, Under, View, Wanted, Writes,
    };
    use crate::amount::ScalarExpr;
    use crate::authority::{
        statement_to, ActScope, Admits, Mandate, MandateBounds, Said, Statement, StopScope,
    };
    use crate::decimal::Exponents;
    use crate::description::{
        Additional, Binding, Citation, Code, CodeSlot, Condition, Description, Group, Key, KeyAt,
        Measure, NameSlot, NumberAt, NumberSlot, Output, Part, Presence, Shape, SideSlot, Telling,
        Template, TextAt, TextSlot, VenueTemplate, Written,
    };
    use crate::evidence::{
        in_force, Arrived, Channel, Descriptions, Flow, Projected, Reading, Signed, Stamp,
    };
    use crate::history::{
        DeskWorkKind, EntryKey, Mechanism, Occurrence, Side, VenueEntry, Written as Entry,
    };
    use crate::instant::{Precision, UtcInstant};
    use crate::instruct::{
        instruction_to, tie_to, Claim, Handoff, Instruction, Intent, Tie, WallClock,
    };
    use crate::name::{Agreement, Asset, Clock, Protocol, Scoped, Step};
    use crate::num::{Int, Mag, PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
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

    fn clocks() -> Stamp {
        Stamp {
            wall_ns: Mag::from_u64(1_700),
            monotonic_ns: Mag::from_u64(9),
        }
    }

    fn arrived(position: u64, channel: &str, frame: Projected) -> Arrived {
        Arrived::from_delivered(
            Mag::from_u64(position),
            received(channel),
            clocks(),
            Opt::None,
            frame,
        )
    }

    /// The view after a record, and what the record gave.
    fn applied(seen: View, record: Arrived) -> (View, Gave) {
        match seen.apply(record) {
            Applied::After { now, gave } => (now, gave),
            Applied::NotAfter { .. } => panic!("the record is after those applied"),
        }
    }

    fn after(seen: View, record: Arrived) -> View {
        applied(seen, record).0
    }

    /// What a frame of the world established.
    fn held_of(gave: &Gave) -> &Vec<Held> {
        match gave {
            Gave::World { held } => held,
            Gave::Stated | Gave::Instructed { .. } | Gave::Tied { .. } | Gave::Owed { .. } => {
                panic!("the record is a frame of the world")
            }
        }
    }

    fn forces(gave: &Gave) -> Vec<Force> {
        held_of(gave).iter().map(|one| one.force()).collect()
    }

    /// The repair a record owes.
    fn owed_by(gave: &Gave) -> &Owed {
        match gave {
            Gave::Owed { owed } => owed,
            Gave::World { .. } | Gave::Stated | Gave::Instructed { .. } | Gave::Tied { .. } => {
                panic!("the record owes a repair")
            }
        }
    }

    /// The hand-off an instruction's record released, where it released one.
    fn released_by(gave: Gave) -> Opt<Handoff> {
        match gave {
            Gave::Instructed { released } => released,
            Gave::World { .. } | Gave::Stated | Gave::Tied { .. } | Gave::Owed { .. } => {
                panic!("the record is an instruction")
            }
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
        // No writer established: nothing is constitutive.
        let none = writers(Vec::new()).expect("no statement");
        assert!(forces_under(none) == (reportive.clone(), reportive.clone()));
        // The venue as keeper of the accounts in that registry is not the writer of its books.
        let keeper = writers(vec![venue_writes(LogKind::Keeper)]).expect("one statement");
        assert!(forces_under(keeper) == (reportive.clone(), reportive));
    }

    /// What a record establishes is handed back whole, and the view keeps the record of
    /// obligations and not market data: a venue's level is given and not kept, and its refusal
    /// of an act is given and kept.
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
        // The relay said a refusal in KXETH's venue log. It does not write that log.
        assert!(wants_coverage(&seen.reply(&the_refusal("KXETH", "buy 2"))));
        // Nothing was said of another act, and nothing licenses its absence.
        assert!(wants_coverage(&seen.reply(&the_refusal("KXBTC", "buy 3"))));
        // And a key is read in the log asked: KXBTC's refusal is not in KXETH's log.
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

    /// A record extends the view where it is after every record applied. One at or before a
    /// record applied gives the view back as it was.
    #[test]
    fn a_record_extends_the_view_only_after_those_applied() {
        let seen = View::under(descriptions(), the_venue_writes_its_books());
        // Records need not be consecutive: the tape holds records that are not frames.
        let seen = after(seen, arrived(5, "the venue's feed", a_level("KXBTC", "7")));
        assert!(*seen.next() == Mag::from_u64(6));
        let again = arrived(5, "the venue's feed", a_level("KXBTC", "8"));
        let seen = match seen.apply(again) {
            Applied::NotAfter { as_it_was } => as_it_was,
            Applied::After { .. } => panic!("a record at one applied does not extend the prefix"),
        };
        assert!(*seen.next() == Mag::from_u64(6));
        let earlier = arrived(3, "the venue's feed", a_level("KXBTC", "8"));
        assert!(matches!(seen.apply(earlier), Applied::NotAfter { .. }));
    }

    /// What a record establishes is usable from the cut just after it, and a read at that cut
    /// is fixed by it.
    #[test]
    fn an_assertion_is_usable_from_the_cut_after_its_record() {
        let refused = a_refusal("KXBTC", "buy 1", "no funds");
        let (seen, gave) = applied(
            View::under(descriptions(), the_venue_writes_its_books()),
            arrived(4, "the venue's refusals", refused),
        );
        assert!(held_of(&gave)[0].usable_from() == Mag::from_u64(5));
        assert!(*seen.next() == Mag::from_u64(5));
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
            arrived(2, "the venue's feed", unknown),
        );
        assert!(*owed_by(&gave).position() == Mag::from_u64(2));
        assert!(matches!(
            owed_by(&gave).reading(),
            Reading::Row { index: 0 }
        ));
        assert!(*seen.next() == Mag::from_u64(3));
        // A frame on a flow no description is of is owed against the channel's description.
        let (_, gave) = applied(
            seen,
            arrived(3, "an undescribed feed", a_level("KXBTC", "7")),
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
        // The same registry's accounts and listings are two kinds of log.
        assert!(writers(vec![
            venue_writes(LogKind::Venue),
            venue_writes(LogKind::Keeper)
        ])
        .is_some());
    }

    /// The greatest height a tree of this many keys can have where no node's sides differ in
    /// height by more than one. The fewest keys a tree of height h holds is N(h), with N(0) = 0,
    /// N(1) = 1 and N(h) = N(h - 1) + N(h - 2) + 1.
    fn tallest(keys: usize) -> usize {
        let mut height = 0;
        let mut fewest = 0;
        let mut fewest_lower = 0;
        loop {
            let next = fewest + fewest_lower + 1;
            if next > keys {
                return height;
            }
            fewest_lower = fewest;
            fewest = next;
            height += 1;
        }
    }

    /// The record of obligations stays a balanced tree: as a thousand keys are filed in
    /// ascending order, which a tree that never turns would stack into a chain, the tree is no
    /// taller at each size than a tree whose every node's sides differ by one at most can be,
    /// and each key is found where it was filed. The same entry again is one entry, and another
    /// entry under its key is two that disagree.
    #[test]
    fn the_record_of_obligations_stays_balanced() {
        assert!(tallest(3) == 2 && tallest(4) == 3 && tallest(1000) == 14);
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
        let mut kept = Kept::Empty;
        for act in 0..1000 {
            let one = entry(act);
            kept = kept_with(kept, place(&one), one);
            assert!(height_of(&kept) <= tallest(act + 1));
        }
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

    /// Two entries are filed in one place exactly where their logs and keys are one. Each
    /// pair here would be one list of bytes if a run's end were not written, or if a byte that
    /// writes an end were not escaped inside a run.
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
        // "listing" "A" "refusalsX" "1" and "listing" "Arefusals" "X" "1" run together.
        let one = place_of(&venue(b"A"), &key(b"refusalsX", b"1"));
        let other = place_of(&venue(b"Arefusals"), &key(b"X", b"1"));
        assert!(one != other);
        // A 0 inside a code would read as a run's end.
        let publisher = |party: &[u8], registry: &[u8], quantity: &[u8]| Mechanism::Publisher {
            party: crate::name::Party::of(Scoped::of(b"P", party)),
            quantity: crate::name::Quantity::of(Scoped::of(registry, quantity)),
        };
        let one = place_of(&publisher(b"A\x00B", b"Q", b"x"), &key(b"r", b"1"));
        let other = place_of(&publisher(b"A", b"B", b"Q\x00x"), &key(b"r", b"1"));
        assert!(one != other);
        // And one log and key is one place.
        let same = place_of(&venue(b"A"), &key(b"refusalsX", b"1"));
        assert!(place_of(&venue(b"A"), &key(b"refusalsX", b"1")) == same);
    }

    fn principal() -> Principal {
        Principal {
            party: code("party", "the principal"),
            states_on: held("the principal's statements"),
        }
    }

    /// A desk whose wall clock is held to universal time within 1,000 nanoseconds.
    fn desk() -> Desk {
        Desk {
            party: code("party", "the desk"),
            principal: principal(),
            instructs_on: held("the desk's instructions"),
            sends_on: held("the custodian's ties"),
            wall: WallClock {
                clock: code("clock", "the host's wall clock"),
                within_ns: Mag::from_u64(1_000),
            },
        }
    }

    fn a_desk_s_view() -> View {
        View::of_desk(descriptions(), the_venue_writes_its_books(), desk())
            .expect("no description is of the desk's channels")
    }

    fn digest(id: u8) -> Digest {
        Digest::from_bytes(&[id; 32]).expect("32 bytes are a digest")
    }

    /// A stop of every account, issued after the statement of this digest where after any.
    fn a_stop(follows: Opt<Digest>) -> Statement {
        Statement {
            follows,
            said: Said::Stop {
                scope: StopScope::AllAccounts,
            },
        }
    }

    /// A principal's frame: a statement beside its attestation's bytes.
    fn framed(statement: &Statement) -> Projected {
        Projected::Tree {
            root: Node::Array {
                items: vec![statement_to(statement), text("a signature")],
            },
        }
    }

    /// A record on the principal's channel, with the signature verified on it where any was.
    fn stated(position: u64, signer: Opt<Signed>, frame: Projected) -> Arrived {
        Arrived::from_delivered(
            Mag::from_u64(position),
            Flow::Stated {
                channel: held("the principal's statements"),
            },
            clocks(),
            signer,
            frame,
        )
    }

    /// A statement on the principal's channel enters the authority the view holds, attested
    /// as its record was, from the cut after it. A frame there that is not a statement's form
    /// is a repair owed, and the other flows are read as they were.
    #[test]
    fn a_principal_s_statement_is_read_by_the_fold() {
        let seen = a_desk_s_view();
        let signed = Opt::Some {
            value: Signed {
                signer: code("party", "the principal"),
                digest: digest(1),
            },
        };
        let (seen, gave) = applied(seen, stated(4, signed, framed(&a_stop(Opt::None))));
        assert!(matches!(gave, Gave::Stated));
        let auth = seen.authority_state().expect("the desk has a principal");
        assert!(auth.issued().len() == 1);
        assert!(*auth.issued()[0].after() == Mag::from_u64(5));
        assert!(matches!(
            auth.issued()[0].attested(),
            Opt::Some { value }
                if *value.party() == *auth.principal() && *value.digest() == digest(1)
        ));
        // A record there that nobody attested is a statement nobody attested.
        let after_the_first = a_stop(Opt::Some { value: digest(1) });
        let seen = after(seen, stated(5, Opt::None, framed(&after_the_first)));
        let auth = seen.authority_state().expect("the desk has a principal");
        assert!(auth.issued().len() == 2);
        assert!(matches!(auth.issued()[1].attested(), Opt::None));
        // A frame there that is not a statement's form is read against that form, and owed.
        let (seen, gave) = applied(seen, stated(6, Opt::None, a_level("KXBTC", "7")));
        assert!(matches!(owed_by(&gave).reading(), Reading::Statement));
        // And one that is not of its codec's grammar, against the codec's.
        let (seen, gave) = applied(seen, stated(7, Opt::None, Projected::NotOfItsGrammar));
        assert!(matches!(owed_by(&gave).reading(), Reading::Codec));
        let auth = seen.authority_state().expect("the desk has a principal");
        assert!(auth.issued().len() == 2);
        // The venue's frames are read as before.
        let (seen, gave) = applied(seen, arrived(8, "the venue's feed", a_level("KXBTC", "7")));
        assert!(held_of(&gave).len() == 1);
        assert!(*seen.next() == Mag::from_u64(9));
    }

    /// A view with no principal holds no authority, and a statement's frame is then a frame
    /// of a flow no description is of.
    #[test]
    fn a_view_with_no_principal_holds_no_authority() {
        let seen = View::under(descriptions(), the_venue_writes_its_books());
        assert!(seen.authority_state().is_none());
        let (seen, gave) = applied(seen, stated(0, Opt::None, framed(&a_stop(Opt::None))));
        assert!(seen.authority_state().is_none());
        assert!(matches!(owed_by(&gave).reading(), Reading::Channel));
    }

    /// The principal's channel has one reading, the kernel's: descriptions with one of that
    /// channel are not a desk's.
    #[test]
    fn the_principal_s_channel_is_described_by_no_row() {
        let with_a_row_of_it = in_force(
            vec![Channel {
                flow: Flow::Stated {
                    channel: held("the principal's statements"),
                },
                party: code("party", "the principal"),
                telling: Telling::Row { row: 0 },
            }],
            vec![level()],
        )
        .expect("the descriptions are in force");
        assert!(View::of_desk(with_a_row_of_it, the_venue_writes_its_books(), desk()).is_none());
        assert!(View::of_desk(descriptions(), the_venue_writes_its_books(), desk()).is_some());
        // The desk's own channel of instructions has one reading too.
        let with_a_row_of_the_desk_s = in_force(
            vec![Channel {
                flow: Flow::Stated {
                    channel: held("the desk's instructions"),
                },
                party: code("party", "the desk"),
                telling: Telling::Row { row: 0 },
            }],
            vec![level()],
        )
        .expect("the descriptions are in force");
        assert!(View::of_desk(
            with_a_row_of_the_desk_s,
            the_venue_writes_its_books(),
            desk()
        )
        .is_none());
        // And the two are two channels.
        let one_channel = Desk {
            party: code("party", "the desk"),
            principal: principal(),
            instructs_on: held("the principal's statements"),
            sends_on: held("the custodian's ties"),
            wall: WallClock {
                clock: code("clock", "the host's wall clock"),
                within_ns: Mag::zero(),
            },
        };
        assert!(View::of_desk(descriptions(), the_venue_writes_its_books(), one_channel).is_none());
    }

    /// A desk is not its own principal: where the party that instructs is the party that
    /// mandates, there is no desk.
    #[test]
    fn a_desk_is_not_its_own_principal() {
        let speaking_as = |party: &str| Desk {
            party: code("party", party),
            ..desk()
        };
        let known = || the_venue_writes_its_books();
        assert!(View::of_desk(descriptions(), known(), speaking_as("the desk")).is_some());
        assert!(View::of_desk(descriptions(), known(), speaking_as("the principal")).is_none());
    }

    fn usd() -> Asset {
        Asset::of(Scoped::of(b"iso4217", b"USD"))
    }

    fn instant(ticks: u64) -> UtcInstant {
        UtcInstant::on(
            Clock::of(Scoped::of(b"clock", b"utc")),
            Int::of(Sign::Pos, Mag::from_u64(ticks)),
            Precision::of(PosMag::one()),
        )
    }

    fn a_route() -> Route {
        let account = Agreement::of(Scoped::of(b"accounts", b"A"));
        Route {
            account: account.clone(),
            agreements: vec![account],
            listing: Agreement::of(Scoped::of(b"listing", b"KXBTC")),
        }
    }

    fn fetching() -> ActScope {
        ActScope::DeskWork {
            kind: DeskWorkKind::Fetch,
            cost_asset: usd(),
        }
    }

    fn ordering() -> ActScope {
        ActScope::OrderOnRoute {
            route: a_route(),
            protocol: Protocol::of(Scoped::of(b"protocol", b"a book")),
            step: Step::of(Scoped::of(b"step", b"create")),
        }
    }

    /// A mandate for fetches and for orders on a route: a loss of 10 in all, 10 an act, two
    /// attempts, valid from one nanosecond to another.
    fn a_mandate(valid_from: u64, valid_until: u64) -> Statement {
        Statement {
            follows: Opt::None,
            said: Said::Mandate {
                mandate: Mandate {
                    covered_acts: vec![fetching(), ordering()],
                    bounds: MandateBounds::of(
                        Q::from_u64(10),
                        PosQ::whole(PosMag::from_u64(10).expect("ten")),
                        PosMag::from_u64(2).expect("two"),
                        instant(valid_from),
                        instant(valid_until),
                        Admits::CertifiedOnly,
                    )
                    .expect("the loss allowed is not negative"),
                },
            },
        }
    }

    fn signed_by(party: &str, id: u8) -> Opt<Signed> {
        Opt::Some {
            value: Signed {
                signer: code("party", party),
                digest: digest(id),
            },
        }
    }

    /// The desk's work of a kind under a ceiling.
    fn work(kind: DeskWorkKind, max_cost: u64) -> Intent {
        Intent::DeskWork {
            kind,
            cost_asset: usd(),
            max_cost: Q::from_u64(max_cost),
        }
    }

    fn an_order() -> Intent {
        Intent::Order {
            route: a_route(),
            protocol: Protocol::of(Scoped::of(b"protocol", b"a book")),
            step: Step::of(Scoped::of(b"step", b"create")),
            listing: Agreement::of(Scoped::of(b"listing", b"KXBTC")),
            side: Side::Buy,
            price: Q::from_u64(1),
            quantity: Q::from_u64(1),
        }
    }

    /// The desk's first instruction of an act, under the mandate of digest 1, as work that
    /// costs nothing.
    fn instructing(act: Intent) -> Instruction {
        Instruction {
            follows: Opt::None,
            act,
            mandate: digest(1),
            claim: Claim::CostsNothing,
        }
    }

    /// A fetch under a ceiling of zero, issued after the instruction of this digest where
    /// after any.
    fn a_fetch(follows: Opt<Digest>) -> Instruction {
        Instruction {
            follows,
            ..instructing(work(DeskWorkKind::Fetch, 0))
        }
    }

    /// Attested by the desk, as the signed bytes of this digest.
    fn by_desk(id: u8) -> Opt<Signed> {
        signed_by("the desk", id)
    }

    /// A record on the desk's channel of instructions, stamped at 1,700 on the wall clock,
    /// with the signature verified on it where any was.
    fn instructed(position: u64, signer: Opt<Signed>, frame: Projected) -> Arrived {
        Arrived::from_delivered(
            Mag::from_u64(position),
            Flow::Stated {
                channel: held("the desk's instructions"),
            },
            clocks(),
            signer,
            frame,
        )
    }

    /// The desk's frame of an instruction: the instruction beside its attestation's bytes.
    fn stating(instruction: &Instruction) -> Projected {
        Projected::Tree {
            root: Node::Array {
                items: vec![instruction_to(instruction), text("a signature")],
            },
        }
    }

    /// A desk's view after the principal's mandate of digest 1, attested by this party.
    fn mandated_by(party: &str, valid_from: u64, valid_until: u64) -> View {
        after(
            a_desk_s_view(),
            stated(
                0,
                signed_by(party, 1),
                framed(&a_mandate(valid_from, valid_until)),
            ),
        )
    }

    fn mandated() -> View {
        mandated_by("the principal", 0, 10_000)
    }

    fn attempts(seen: &View) -> Mag {
        seen.authority_state()
            .expect("the desk has a principal")
            .attempts_used(&digest(1))
    }

    /// An instruction the fold admits charges its mandate and releases its hand-off, once.
    /// The same signed bytes again give nothing new; the same act issued again after it is
    /// another act; and an instruction past the mandate's attempts is held and not admitted.
    #[test]
    fn an_instruction_admitted_is_charged_and_handed_off_once() {
        let first = a_fetch(Opt::None);
        let (seen, gave) = applied(mandated(), instructed(1, by_desk(11), stating(&first)));
        match released_by(gave) {
            Opt::Some { value } => {
                assert!(*value.act() == first.act);
                assert!(*value.mandate() == digest(1));
                assert!(*value.instruction() == digest(11));
                assert!(*value.instructed_at() == Mag::from_u64(1));
            }
            Opt::None => panic!("the instruction is admitted"),
        }
        assert!(attempts(&seen) == Mag::from_u64(1));
        let held_log = |seen: &View| {
            let log = seen.instructed().expect("the view is a desk's");
            log.iter().map(|entry| entry.admitted()).collect::<Vec<_>>()
        };
        assert!(held_log(&seen) == [true]);
        // The same signed bytes again are the instruction held.
        let (seen, gave) = applied(seen, instructed(2, by_desk(11), stating(&first)));
        assert!(matches!(released_by(gave), Opt::None));
        assert!(attempts(&seen) == Mag::from_u64(1));
        assert!(held_log(&seen) == [true]);
        // The same act, issued after the first, is another act: it uses the mandate's second
        // attempt, and a third has none left.
        let second = a_fetch(Opt::Some { value: digest(11) });
        let (seen, gave) = applied(seen, instructed(3, by_desk(12), stating(&second)));
        assert!(matches!(
            released_by(gave),
            Opt::Some { value } if *value.instruction() == digest(12)
        ));
        let third = a_fetch(Opt::Some { value: digest(12) });
        let (seen, gave) = applied(seen, instructed(4, by_desk(13), stating(&third)));
        assert!(matches!(released_by(gave), Opt::None));
        assert!(attempts(&seen) == Mag::from_u64(2));
        assert!(held_log(&seen) == [true, true, false]);
        assert!(*seen.next() == Mag::from_u64(5));
    }

    /// The fold believes nothing an instruction says: where the desk did not attest it, with
    /// no mandate, a mandate another party attested, a mandate it does not name, a claim that
    /// does not hold of its act, an instant outside the mandate's window, or a stop, nothing
    /// is charged and nothing is released.
    #[test]
    fn the_fold_believes_nothing_an_instruction_says() {
        let refused = |seen: View, signer: Opt<Signed>, instruction: Instruction| {
            let (seen, gave) = applied(seen, instructed(5, signer, stating(&instruction)));
            let nothing_released = matches!(released_by(gave), Opt::None);
            let nothing_charged = attempts(&seen) == Mag::zero();
            let held_as_not_admitted = {
                let log = seen.instructed().expect("the view is a desk's");
                log.len() == 1 && !log[0].admitted()
            };
            nothing_released && nothing_charged && held_as_not_admitted
        };
        let fetch = || a_fetch(Opt::None);
        // The control: the mandate, and a fetch under a ceiling of zero the desk attested.
        assert!(!refused(mandated(), by_desk(11), fetch()));
        // Appending to the tape is not instructing: nobody attested it, or the principal or
        // another party did.
        assert!(refused(mandated(), Opt::None, fetch()));
        assert!(refused(mandated(), signed_by("the principal", 11), fetch()));
        assert!(refused(mandated(), signed_by("another", 11), fetch()));
        assert!(refused(a_desk_s_view(), by_desk(11), fetch()));
        assert!(refused(
            mandated_by("another", 0, 10_000),
            by_desk(11),
            fetch()
        ));
        let under_another = Instruction {
            mandate: digest(2),
            ..fetch()
        };
        assert!(refused(mandated(), by_desk(11), under_another));
        // The mandate covers orders and allows a loss of 10, and the claim is what fails: an
        // order moves cash, and work under a ceiling of 5 may cost 5.
        assert!(refused(mandated(), by_desk(11), instructing(an_order())));
        assert!(refused(
            mandated(),
            by_desk(11),
            instructing(work(DeskWorkKind::Fetch, 5))
        ));
        // The mandate does not cover inquiries.
        assert!(refused(
            mandated(),
            by_desk(11),
            instructing(work(DeskWorkKind::Inquire, 0))
        ));
        // The record's stamp is 1,700 on a clock held within 1,000: the act's instant is 700
        // to 2,700, and the mandate's window must hold all of it.
        assert!(!refused(
            mandated_by("the principal", 700, 2_700),
            by_desk(11),
            fetch()
        ));
        assert!(refused(
            mandated_by("the principal", 701, 2_700),
            by_desk(11),
            fetch()
        ));
        assert!(refused(
            mandated_by("the principal", 700, 2_699),
            by_desk(11),
            fetch()
        ));
        // A stop the principal issued after the mandate.
        let stopped = after(
            mandated(),
            stated(
                1,
                signed_by("the principal", 2),
                framed(&a_stop(Opt::Some { value: digest(1) })),
            ),
        );
        assert!(refused(stopped, by_desk(11), fetch()));
    }

    /// A hand-off may be put on the wire while the mandate it was charged to stands for its
    /// act: until a stop, and within the mandate's window.
    #[test]
    fn a_hand_off_may_be_sent_while_its_mandate_stands() {
        let (seen, gave) = applied(
            mandated(),
            instructed(1, by_desk(11), stating(&a_fetch(Opt::None))),
        );
        let handoff = match released_by(gave) {
            Opt::Some { value } => value,
            Opt::None => panic!("the instruction is admitted"),
        };
        let at_wall = |wall_ns: u64| Stamp {
            wall_ns: Mag::from_u64(wall_ns),
            monotonic_ns: Mag::zero(),
        };
        assert!(seen.may_still_send(&handoff, &at_wall(1_800)));
        // Past the window's end.
        assert!(!seen.may_still_send(&handoff, &at_wall(20_000)));
        // After a stop, and from a view that is no desk's.
        let stopped = after(
            seen,
            stated(
                2,
                signed_by("the principal", 2),
                framed(&a_stop(Opt::Some { value: digest(1) })),
            ),
        );
        assert!(!stopped.may_still_send(&handoff, &at_wall(1_800)));
        let no_desk = View::under(descriptions(), the_venue_writes_its_books());
        assert!(!no_desk.may_still_send(&handoff, &at_wall(1_800)));
        assert!(no_desk.instructed().is_none());
    }

    /// A frame on the desk's channel that is not an instruction beside its attestation is a
    /// repair owed, read against that form, and one not of its codec's grammar, against the
    /// codec's.
    #[test]
    fn a_frame_on_the_desk_s_channel_that_is_no_instruction_is_owed() {
        let level = a_level("KXBTC", "7");
        let (seen, gave) = applied(mandated(), instructed(1, Opt::None, level));
        assert!(matches!(owed_by(&gave).reading(), Reading::Statement));
        // An instruction with no attestation beside it is not the frame's form.
        let bare = Projected::Tree {
            root: instruction_to(&a_fetch(Opt::None)),
        };
        let (seen, gave) = applied(seen, instructed(2, by_desk(11), bare));
        assert!(matches!(owed_by(&gave).reading(), Reading::Statement));
        let not_of_it = Projected::NotOfItsGrammar;
        let (seen, gave) = applied(seen, instructed(3, Opt::None, not_of_it));
        assert!(matches!(owed_by(&gave).reading(), Reading::Codec));
        assert!(seen.instructed().expect("the view is a desk's").is_empty());
    }

    /// A record on the custodian's channel of ties.
    fn tied_at(position: u64, frame: Projected) -> Arrived {
        Arrived::from_delivered(
            Mag::from_u64(position),
            Flow::Stated {
                channel: held("the custodian's ties"),
            },
            clocks(),
            Opt::None,
            frame,
        )
    }

    /// The custodian's tie of the instruction of a digest, under a key of the venue's.
    fn a_tie(instruction: u8, key: &str) -> Projected {
        Projected::Tree {
            root: tie_to(&Tie {
                instruction: digest(instruction),
                key: Scoped::of(b"client order ids", key.as_bytes()),
            }),
        }
    }

    /// A tie spends the hand-off it names: once the custodian has stated the key its act goes
    /// under, the hand-off may never be sent again, whatever follows. A tie of another act
    /// spends nothing of this one, and a frame there that is not a tie is a repair owed.
    #[test]
    fn a_tied_hand_off_is_never_sent_again() {
        let fetch = stating(&a_fetch(Opt::None));
        let (seen, gave) = applied(mandated(), instructed(1, by_desk(11), fetch));
        let handoff = match released_by(gave) {
            Opt::Some { value } => value,
            Opt::None => panic!("the instruction is admitted"),
        };
        let now = Stamp {
            wall_ns: Mag::from_u64(1_800),
            monotonic_ns: Mag::zero(),
        };
        assert!(seen.may_still_send(&handoff, &now));
        let (seen, gave) = applied(seen, tied_at(2, a_tie(12, "B")));
        assert!(matches!(gave, Gave::Tied { .. }));
        assert!(seen.may_still_send(&handoff, &now));
        let (seen, gave) = applied(seen, tied_at(3, a_tie(11, "A")));
        assert!(matches!(gave, Gave::Tied { tie } if tie.instruction == digest(11)));
        assert!(!seen.may_still_send(&handoff, &now));
        let (seen, gave) = applied(seen, tied_at(4, a_level("KXBTC", "7")));
        assert!(matches!(owed_by(&gave).reading(), Reading::Statement));
        assert!(!seen.may_still_send(&handoff, &now));
    }

    /// The principal's channel, the desk's and the custodian's are three channels.
    #[test]
    fn the_desk_s_three_channels_are_three() {
        let on = |states: &str, instructs: &str, sends: &str| Desk {
            principal: Principal {
                party: code("party", "the principal"),
                states_on: held(states),
            },
            instructs_on: held(instructs),
            sends_on: held(sends),
            ..desk()
        };
        let known = || the_venue_writes_its_books();
        assert!(View::of_desk(descriptions(), known(), on("s", "i", "t")).is_some());
        assert!(View::of_desk(descriptions(), known(), on("s", "s", "t")).is_none());
        assert!(View::of_desk(descriptions(), known(), on("s", "i", "s")).is_none());
        assert!(View::of_desk(descriptions(), known(), on("s", "i", "i")).is_none());
        let with_a_row_of_the_custodian_s = in_force(
            vec![Channel {
                flow: Flow::Stated { channel: held("t") },
                party: code("party", "the custodian"),
                telling: Telling::Row { row: 0 },
            }],
            vec![level()],
        )
        .expect("the descriptions are in force");
        let described = View::of_desk(with_a_row_of_the_custodian_s, known(), on("s", "i", "t"));
        assert!(described.is_none());
    }
}
