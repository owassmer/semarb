//! The view at a cut: what the desk holds of the world's logs, and what it replies to a read.
//!
//! The desk does not hold the world. It holds a prefix of its tape. The view is what that
//! prefix establishes, record by record, and it is the one fold of the world in the desk:
//! capture carries bytes, the learned state trains on a projection of this, and every law
//! reads the world through a reply given here.
//!
//! What the view holds, and what each thing is:
//!
//! - **Assertions, each with its force and the cut it is usable from.** An assertion is what
//!   one record established (`evidence`). Its **force** is derived and never stated by a row:
//!   it is constitutive where the party who speaks on the record's channel is the writer of
//!   the log the assertion is about, and reportive otherwise. A venue's statement of its own
//!   book makes it so. A relay's statement of that book describes it. It is **usable** from
//!   the cut just after its record where the record's writer took it at receipt. An imported
//!   writer's records were written elsewhere at another time, so what they establish is held
//!   and is not usable: having a record is not having had it then.
//! - **Who writes each log** (`Writers`): a reader's statements, each with its passage. The
//!   logs of a kind whose subject is named in a registry are written by one party, whole.
//!   There is no rule by a prefix of a name. A publisher writes its own log. Where no writer
//!   is stated, nothing about that log is constitutive.
//! - **Repairs owed.** A record whose frame is not as described established nothing. That is
//!   a defect of the desk's description, held as what it is, with the reading and the place.
//!   It is no state of the world, and no reply reads it as one.
//!
//! ## A read, and its reply
//!
//! A law is a program of reads (`Selection.lean`'s `Law`), and everything its answer depends
//! on is a reply given here: the view's fields are private to this module, so there is no
//! other way to it. A read is of the entry one mechanism wrote under one key, or of every
//! entry it wrote under the keys of a range. A reply is one of two things:
//!
//! - **fixed**: the entries. Every history compatible with what the desk holds gives the same;
//! - **not fixed**, with what would fix it: the writer's own read-back, where two usable
//!   constitutive statements disagree under one key; or the writer's whole log over the keys
//!   read, where nothing the desk holds licenses reading them whole.
//!
//! Not fixed is not a failure. It is what the evidence in hand does not settle, and it is
//! genuine: the world's log is not in hand, or not yet agreed.
//!
//! A read under a key is fixed by one usable constitutive entry under it. The same entry
//! stated twice is one entry. A keeper's attestation is an entry of the keeper's log like any
//! other, so it fixes the read of its own key, which is how a balance is read with no whole
//! log. A reportive statement fixes nothing by itself.
//!
//! A range is the keys of one of the writer's registries, up to an instant where one is given.
//! A writer files one entry to a key, so a fill and a print are under different keys, and the
//! registry of an entry's key is already the part of the log it belongs to. Coverage of a
//! venue's prints therefore says nothing of its fills, by the form of a range.
//!
//! No record yet gives coverage (a paged read through its end, one exchange complete), so in
//! this part no read of a range is fixed. That is the true reply until coverage is held.
//!
//! ## The fold
//!
//! `View::under` is the view of the empty prefix under the descriptions and the writers given.
//! `apply` extends it by one record, where the record is after every record applied. The
//! descriptions and the writers are given for the whole prefix: that they arrive as records
//! of the reader's own channel, and that a record which changes them means the prefix is read
//! again, comes when the desk's own channels are read.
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

use alloc::vec::Vec;

use crate::authority::{principal_stated, AuthorityState, Statement};
use crate::description::{Citation, Code};
use crate::evidence::{
    establishes, Arrived, Assertion, Descriptions, Establishes, Flow, Reading, Taken,
};
use crate::history::{EntryKey, Mechanism, Occurrence};
use crate::instant::UtcInstant;
use crate::name::{Party, Scoped};
use crate::num::{Cmp, Mag};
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

/// An assertion the desk holds: what a record established, its force, and the cut from which
/// it is usable, where it is.
pub struct Held {
    stated: Assertion,
    force: Force,
    usable_from: Opt<Mag>,
}

impl Held {
    pub fn stated(&self) -> &Assertion {
        &self.stated
    }

    pub fn force(&self) -> Force {
        self.force
    }

    /// The cut from which this is usable: the number of records the prefix must hold. None
    /// where the record's writer was imported and its availability is not yet read.
    pub fn usable_from(&self) -> &Opt<Mag> {
        &self.usable_from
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
    /// Two usable constitutive statements disagree under this key: the writer's own read-back
    /// of it.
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

/// The principal's authority as the view holds it: the channel the principal states on, and
/// what has been stated there and charged.
struct Own {
    states_on: Text,
    state: AuthorityState,
}

/// What the desk holds at a cut.
pub struct View {
    descriptions: Descriptions,
    known: Writers,
    own: Opt<Own>,
    next: Mag,
    held: Vec<Held>,
    owed: Vec<Owed>,
}

/// A view extended by a record, or as it was where the record is not after those applied.
pub enum Applied {
    After { now: View },
    NotAfter { as_it_was: View },
}

/// The cut from which what a record establishes is usable: the cut just after it, where its
/// writer took it at receipt.
fn usable_from_of(taken: Taken, after: &Mag) -> Opt<Mag> {
    match taken {
        Taken::AtReceipt => Opt::Some {
            value: after.clone(),
        },
        Taken::Imported => Opt::None,
    }
}

fn with_assertions(
    so_far: Vec<Held>,
    assertions: Vec<Assertion>,
    known: &Writers,
    usable_from: &Opt<Mag>,
) -> Vec<Held> {
    let mut held = so_far;
    for stated in assertions {
        let force = force_of(known, &stated);
        held.push(Held {
            stated,
            force,
            usable_from: usable_from.clone(),
        });
    }
    held
}

fn with_owed(so_far: Vec<Owed>, repair: Owed) -> Vec<Owed> {
    let mut owed = so_far;
    owed.push(repair);
    owed
}

/// The view with one more record that is a frame of a described flow, or of none.
fn with_frame(
    descriptions: Descriptions,
    known: Writers,
    own: Opt<Own>,
    held: Vec<Held>,
    owed: Vec<Owed>,
    arrived: Arrived,
) -> View {
    let after = arrived.position().add(&Mag::one());
    let usable_from = usable_from_of(arrived.taken(), &after);
    match establishes(&descriptions, &arrived) {
        Establishes::What { assertions } => {
            let held = with_assertions(held, assertions, &known, &usable_from);
            View {
                descriptions,
                known,
                own,
                next: after,
                held,
                owed,
            }
        }
        Establishes::NotAsDescribed { of, place } => {
            let owed = with_owed(
                owed,
                Owed {
                    position: arrived.position().clone(),
                    flow: arrived.flow().clone(),
                    reading: of,
                    place,
                },
            );
            View {
                descriptions,
                known,
                own,
                next: after,
                held,
                owed,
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
    match arrived.root() {
        None => Heard::Nothing { of: Reading::Codec },
        Some(root) => match principal_stated(root) {
            Some(statement) => Heard::Statement { statement },
            None => Heard::Nothing {
                of: Reading::Statement,
            },
        },
    }
}

/// The view with one more record that is on the principal's channel.
fn with_statement(
    descriptions: Descriptions,
    known: Writers,
    own: Own,
    held: Vec<Held>,
    owed: Vec<Owed>,
    arrived: Arrived,
) -> View {
    let after = arrived.position().add(&Mag::one());
    let Own { states_on, state } = own;
    match heard(&arrived) {
        Heard::Statement { statement } => {
            let state = state.stating(statement, arrived.attested().clone(), after.clone());
            View {
                descriptions,
                known,
                own: Opt::Some {
                    value: Own { states_on, state },
                },
                next: after,
                held,
                owed,
            }
        }
        Heard::Nothing { of } => {
            let owed = with_owed(
                owed,
                Owed {
                    position: arrived.position().clone(),
                    flow: arrived.flow().clone(),
                    reading: of,
                    place: Vec::new(),
                },
            );
            View {
                descriptions,
                known,
                own: Opt::Some {
                    value: Own { states_on, state },
                },
                next: after,
                held,
                owed,
            }
        }
    }
}

/// The view with one more record, which is after every record it has applied.
fn extended(before: View, arrived: Arrived) -> View {
    let View {
        descriptions,
        known,
        own,
        next: _,
        held,
        owed,
    } = before;
    match own {
        Opt::None => with_frame(descriptions, known, Opt::None, held, owed, arrived),
        Opt::Some { value } => {
            if is_stated_on(&value.states_on, arrived.flow()) {
                with_statement(descriptions, known, value, held, owed, arrived)
            } else {
                with_frame(
                    descriptions,
                    known,
                    Opt::Some { value },
                    held,
                    owed,
                    arrived,
                )
            }
        }
    }
}

/// Whether an assertion is usable at a cut.
fn usable_at(held: &Held, next: &Mag) -> bool {
    match &held.usable_from {
        Opt::Some { value } => match value.compare(next) {
            Cmp::Less | Cmp::Equal => true,
            Cmp::Greater => false,
        },
        Opt::None => false,
    }
}

/// Whether an assertion is a usable constitutive statement of an entry under this key of this
/// mechanism's log.
fn states(held: &Held, next: &Mag, mechanism: &Mechanism, key: &EntryKey) -> bool {
    let constitutive = held.force == Force::Constitutive;
    let usable = usable_at(held, next);
    let occurrence = held.stated.occurrence();
    let of_log = occurrence.written.mechanism() == *mechanism;
    let of_key = occurrence.key == *key;
    both(both(constitutive, usable), both(of_log, of_key))
}

/// What is stated under a key: nothing, one entry, or two that disagree.
#[allow(
    clippy::large_enum_variant,
    reason = "one of these is carried along a single pass over what is held"
)]
enum Under {
    Nothing,
    One { entry: Occurrence },
    Two,
}

/// What was found under the key so far, and this assertion where it states an entry there.
/// The same entry stated again is the one entry.
fn met(so_far: Under, held: &Held, next: &Mag, mechanism: &Mechanism, key: &EntryKey) -> Under {
    if states(held, next, mechanism, key) {
        match so_far {
            Under::Nothing => Under::One {
                entry: held.stated.occurrence().clone(),
            },
            Under::One { entry } => {
                if entry.written == held.stated.occurrence().written {
                    Under::One { entry }
                } else {
                    Under::Two
                }
            }
            Under::Two => Under::Two,
        }
    } else {
        so_far
    }
}

fn under_key(held: &[Held], next: &Mag, mechanism: &Mechanism, key: &EntryKey) -> Under {
    let mut found = Under::Nothing;
    let mut i: usize = 0;
    while i < held.len() {
        found = met(found, &held[i], next, mechanism, key);
        i += 1;
    }
    found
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
            held: Vec::new(),
            owed: Vec::new(),
        }
    }

    /// The view of the empty prefix of a desk: under these descriptions and writers, with
    /// this principal, who has stated nothing. None where a description is of the principal's
    /// channel: its statements have one reading, which is the kernel's own.
    pub fn of_desk(
        descriptions: Descriptions,
        known: Writers,
        principal: Principal,
    ) -> Option<View> {
        let Principal { party, states_on } = principal;
        let described = descriptions.describes(&Flow::Stated {
            channel: states_on.clone(),
        });
        if described {
            None
        } else {
            Some(View {
                descriptions,
                known,
                own: Opt::Some {
                    value: Own {
                        states_on,
                        state: AuthorityState::of(&party),
                    },
                },
                next: Mag::zero(),
                held: Vec::new(),
                owed: Vec::new(),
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

    /// The cut: every record before this position has been applied or passed.
    pub fn next(&self) -> &Mag {
        &self.next
    }

    /// Every assertion held, in the order its record was applied.
    pub fn held(&self) -> &Vec<Held> {
        &self.held
    }

    /// Every repair owed, in the order its record was applied.
    pub fn owed(&self) -> &Vec<Owed> {
        &self.owed
    }

    /// The view with this record, where the record is after every record applied. A record at
    /// or before one applied does not extend a prefix, and the view is given back as it was.
    pub fn apply(self, arrived: Arrived) -> Applied {
        match arrived.position().compare(&self.next) {
            Cmp::Less => Applied::NotAfter { as_it_was: self },
            Cmp::Equal | Cmp::Greater => Applied::After {
                now: extended(self, arrived),
            },
        }
    }

    /// The reply to a read.
    pub fn reply(&self, read: &Read) -> Reply {
        match read {
            Read::Some { mechanism, key } => {
                match under_key(&self.held, &self.next, mechanism, key) {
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
    //! Claims about what the desk holds and what it replies, on records as they arrive.

    use super::{
        writers, Applied, Force, LogKind, Principal, Range, Read, Reply, View, Wanted, Writes,
    };
    use crate::amount::ScalarExpr;
    use crate::authority::{statement_to, Said, Statement, StopScope};
    use crate::decimal::Exponents;
    use crate::description::{
        Additional, Binding, Citation, Code, Condition, Description, Group, Key, KeyAt, Measure,
        NameSlot, NumberAt, NumberSlot, Output, Part, Presence, Shape, SideSlot, Telling, Template,
        VenueTemplate, Written,
    };
    use crate::evidence::{
        in_force, Arrived, Channel, Descriptions, Flow, Projected, Reading, Signed, Stamp, Taken,
    };
    use crate::history::{EntryKey, Mechanism, Side, VenueEntry, Written as Entry};
    use crate::name::{Agreement, Scoped};
    use crate::num::{Mag, PosQ, Q};
    use crate::opt::Opt;
    use crate::schema::{ByteSpan, Digest};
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
                        always(
                            "id",
                            token(Binding::Key {
                                registry: held("listing"),
                                written: Written::Text,
                            }),
                        ),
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

    fn received(channel: &str) -> Flow {
        Flow::Received {
            origin: held("an origin"),
            channel: held(channel),
        }
    }

    /// Two channels of the one row: the venue speaks on one, and a relay on the other.
    fn descriptions() -> Descriptions {
        let channel = |name: &str, party: &str| Channel {
            flow: received(name),
            party: code("party", party),
            telling: Telling::Row { row: 0 },
        };
        in_force(
            vec![
                channel("the venue's feed", "the venue"),
                channel("a relay's feed", "a relay"),
            ],
            vec![level()],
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
            Taken::AtReceipt,
            clocks(),
            Opt::None,
            frame,
        )
    }

    fn after(seen: View, record: Arrived) -> View {
        match seen.apply(record) {
            Applied::After { now } => now,
            Applied::NotAfter { .. } => panic!("the record is after those applied"),
        }
    }

    fn book_of(id: &str) -> Mechanism {
        Mechanism::Venue {
            listing: Agreement::of(Scoped::of(b"listing", id.as_bytes())),
        }
    }

    /// The key a level of this listing is filed under: its one part after its length.
    fn level_key(id: &str) -> EntryKey {
        let identifier = format!("{}:{}", id.len(), id);
        EntryKey {
            id: Scoped::of(b"levels", identifier.as_bytes()),
            at_utc: Opt::None,
            seq: Opt::None,
        }
    }

    fn the_level(id: &str) -> Read {
        Read::Some {
            mechanism: book_of(id),
            key: level_key(id),
        }
    }

    /// The quantity of the one level a reply fixes.
    fn fixed_qty(reply: &Reply) -> Option<Q> {
        match reply {
            Reply::Fixed { entries } => {
                assert!(entries.len() == 1);
                match &entries[0].written {
                    Entry::Venue { listing: _, entry } => match entry {
                        VenueEntry::LevelNow { qty, .. } => Some(qty.clone()),
                        VenueEntry::BookSnapshot { .. }
                        | VenueEntry::LevelChange { .. }
                        | VenueEntry::RowInserted { .. }
                        | VenueEntry::RowUpdated { .. }
                        | VenueEntry::RowDeleted { .. }
                        | VenueEntry::Trade { .. }
                        | VenueEntry::Fill { .. }
                        | VenueEntry::InterestStep { .. }
                        | VenueEntry::Refusal { .. }
                        | VenueEntry::ListingTerms { .. }
                        | VenueEntry::Attestation { .. } => panic!("the entry is a level"),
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
        let forces = |known: super::Writers| {
            let seen = View::under(descriptions(), known);
            let seen = after(seen, arrived(0, "the venue's feed", a_level("KXBTC", "7")));
            let seen = after(seen, arrived(1, "a relay's feed", a_level("KXBTC", "7")));
            (seen.held()[0].force(), seen.held()[1].force())
        };
        assert!(forces(the_venue_writes_its_books()) == (Force::Constitutive, Force::Reportive));
        // No writer established: nothing is constitutive.
        let none = writers(Vec::new()).expect("no statement");
        assert!(forces(none) == (Force::Reportive, Force::Reportive));
        // The venue as keeper of the accounts in that registry is not the writer of its books.
        let keeper = writers(vec![venue_writes(LogKind::Keeper)]).expect("one statement");
        assert!(forces(keeper) == (Force::Reportive, Force::Reportive));
    }

    /// A read under a key is fixed by one usable constitutive entry there. A relay's statement
    /// fixes nothing, a key nothing was stated under is not fixed, and no range is read whole
    /// without coverage.
    #[test]
    fn one_constitutive_statement_fixes_the_read_of_its_key() {
        let seen = View::under(descriptions(), the_venue_writes_its_books());
        let seen = after(seen, arrived(0, "the venue's feed", a_level("KXBTC", "7")));
        let seen = after(seen, arrived(1, "a relay's feed", a_level("KXETH", "9")));
        assert!(fixed_qty(&seen.reply(&the_level("KXBTC"))) == Some(Q::from_u64(7)));
        // The relay said a level of KXETH. It does not write that book.
        assert!(wants_coverage(&seen.reply(&the_level("KXETH"))));
        // Nothing was said of KXSOL, and nothing licenses its absence.
        assert!(wants_coverage(&seen.reply(&the_level("KXSOL"))));
        // The key is of its own listing's book: KXBTC's level is not under KXETH's key.
        let crossed = Read::Some {
            mechanism: book_of("KXBTC"),
            key: level_key("KXETH"),
        };
        assert!(wants_coverage(&seen.reply(&crossed)));
        // And a key is read in the log asked: KXBTC's key in KXETH's book holds nothing.
        let other_book = Read::Some {
            mechanism: book_of("KXETH"),
            key: level_key("KXBTC"),
        };
        assert!(wants_coverage(&seen.reply(&other_book)));
        let whole = Read::Whole {
            mechanism: book_of("KXBTC"),
            range: Range {
                registry: held("levels"),
                through: Opt::None,
            },
        };
        assert!(wants_coverage(&seen.reply(&whole)));
    }

    /// Two constitutive statements that disagree under one key fix neither value: what would
    /// fix it is the writer's read-back. The same entry stated twice is one entry.
    #[test]
    fn two_statements_that_disagree_fix_nothing() {
        let twice = |second: &str| {
            let seen = View::under(descriptions(), the_venue_writes_its_books());
            let seen = after(seen, arrived(0, "the venue's feed", a_level("KXBTC", "7")));
            after(
                seen,
                arrived(1, "the venue's feed", a_level("KXBTC", second)),
            )
        };
        let agreed = twice("7");
        assert!(agreed.held().len() == 2);
        assert!(fixed_qty(&agreed.reply(&the_level("KXBTC"))) == Some(Q::from_u64(7)));
        let disagreed = twice("8");
        assert!(matches!(
            disagreed.reply(&the_level("KXBTC")),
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
        assert!(seen.held().len() == 1 && *seen.next() == Mag::from_u64(6));
        let earlier = arrived(3, "the venue's feed", a_level("KXBTC", "8"));
        assert!(matches!(seen.apply(earlier), Applied::NotAfter { .. }));
    }

    /// What an imported writer's record establishes is held and is not usable: the desk has
    /// the record now, and did not have it then.
    #[test]
    fn an_imported_record_is_held_and_not_usable() {
        let imported = Arrived::from_delivered(
            Mag::from_u64(0),
            received("the venue's feed"),
            Taken::Imported,
            clocks(),
            Opt::None,
            a_level("KXBTC", "7"),
        );
        let seen = after(
            View::under(descriptions(), the_venue_writes_its_books()),
            imported,
        );
        assert!(seen.held().len() == 1);
        assert!(seen.held()[0].force() == Force::Constitutive);
        assert!(matches!(seen.held()[0].usable_from(), Opt::None));
        assert!(wants_coverage(&seen.reply(&the_level("KXBTC"))));
        // At receipt, it is usable from the cut just after its record.
        let seen = after(
            View::under(descriptions(), the_venue_writes_its_books()),
            arrived(4, "the venue's feed", a_level("KXBTC", "7")),
        );
        assert!(
            *seen.held()[0].usable_from()
                == Opt::Some {
                    value: Mag::from_u64(5)
                }
        );
    }

    /// A record whose frame is not as described establishes nothing and is a repair owed,
    /// with its position. The prefix still holds it.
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
        let seen = after(
            View::under(descriptions(), the_venue_writes_its_books()),
            arrived(2, "the venue's feed", unknown),
        );
        assert!(seen.held().is_empty());
        assert!(seen.owed().len() == 1);
        assert!(*seen.owed()[0].position() == Mag::from_u64(2));
        assert!(*seen.next() == Mag::from_u64(3));
        // A frame on a flow no description is of is owed one too.
        let seen = after(
            seen,
            arrived(3, "an undescribed feed", a_level("KXBTC", "7")),
        );
        assert!(seen.held().is_empty() && seen.owed().len() == 2);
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

    fn principal() -> Principal {
        Principal {
            party: code("party", "the principal"),
            states_on: held("the principal's statements"),
        }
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
            Taken::AtReceipt,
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
        let seen = View::of_desk(descriptions(), the_venue_writes_its_books(), principal())
            .expect("no description is of the principal's channel");
        let signed = Opt::Some {
            value: Signed {
                signer: code("party", "the principal"),
                digest: digest(1),
            },
        };
        let seen = after(seen, stated(4, signed, framed(&a_stop(Opt::None))));
        let auth = seen.authority_state().expect("the desk has a principal");
        assert!(auth.issued().len() == 1);
        assert!(*auth.issued()[0].after() == Mag::from_u64(5));
        assert!(matches!(
            auth.issued()[0].attested(),
            Opt::Some { value }
                if *value.party() == *auth.principal() && *value.digest() == digest(1)
        ));
        assert!(seen.held().is_empty() && seen.owed().is_empty());
        // A record there that nobody attested is a statement nobody attested.
        let after_the_first = a_stop(Opt::Some { value: digest(1) });
        let seen = after(seen, stated(5, Opt::None, framed(&after_the_first)));
        let auth = seen.authority_state().expect("the desk has a principal");
        assert!(auth.issued().len() == 2);
        assert!(matches!(auth.issued()[1].attested(), Opt::None));
        // A frame there that is not a statement's form is read against that form, and owed.
        let seen = after(seen, stated(6, Opt::None, a_level("KXBTC", "7")));
        assert!(seen.owed().len() == 1);
        assert!(matches!(seen.owed()[0].reading(), Reading::Statement));
        // And one that is not of its codec's grammar, against the codec's.
        let seen = after(seen, stated(7, Opt::None, Projected::NotOfItsGrammar));
        assert!(seen.owed().len() == 2);
        assert!(matches!(seen.owed()[1].reading(), Reading::Codec));
        let auth = seen.authority_state().expect("the desk has a principal");
        assert!(auth.issued().len() == 2);
        // The venue's frames are read as before.
        let seen = after(seen, arrived(8, "the venue's feed", a_level("KXBTC", "7")));
        assert!(seen.held().len() == 1);
        assert!(*seen.next() == Mag::from_u64(9));
    }

    /// A view with no principal holds no authority, and a statement's frame is then a frame
    /// of a flow no description is of.
    #[test]
    fn a_view_with_no_principal_holds_no_authority() {
        let seen = View::under(descriptions(), the_venue_writes_its_books());
        assert!(seen.authority_state().is_none());
        let seen = after(seen, stated(0, Opt::None, framed(&a_stop(Opt::None))));
        assert!(seen.authority_state().is_none());
        assert!(seen.owed().len() == 1);
        assert!(matches!(seen.owed()[0].reading(), Reading::Channel));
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
        assert!(
            View::of_desk(with_a_row_of_it, the_venue_writes_its_books(), principal()).is_none()
        );
        assert!(View::of_desk(descriptions(), the_venue_writes_its_books(), principal()).is_some());
    }
}
