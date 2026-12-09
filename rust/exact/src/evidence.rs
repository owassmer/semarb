//! What a record establishes.
//!
//! `establishes(descriptions, arrived)` is the one evaluator of a frame. It asks one question,
//! once: is this frame the message its description says it is? And it gives exactly one of two
//! things (evidence statement, sections 1 and 4):
//!
//! - **what the record establishes**: an assertion for each entry its row gives over what the
//!   frame bound, each with the record's position on the tape and the party who speaks on its
//!   channel;
//! - **that the frame is not as described**: the codec said it is not of its grammar, no
//!   description is of its flow, its channel's telling leads to no row for it, or it is not the
//!   message its row describes.
//!
//! There is nothing between the two, and no frame the desk passes over. A frame of a kind its
//! channel's table does not have is not as described, whatever its source tells a client it
//! may ignore: what a message the desk did not read would have established is not known, and a
//! function that answered "nothing" for it would be answering for the desk's own description.
//!
//! That a frame is not as described is not a state of the source's message. The frame's bytes
//! are in the desk's hands. It is the desk's description of the source that is wrong, or the
//! source that has left its protocol: a defect of the desk's construction, to be repaired.
//! Nothing is read of such a frame. With the answer goes which description was being read and
//! a place, for whoever repairs it; nothing reads either.
//!
//! The function is total and deterministic, and it reads the frame and the descriptions and
//! nothing else: no clock, no earlier record. It assigns no force and no time of use. Force is
//! derived in the view from who writes the mechanism's log, and the cut from which a record's
//! assertions are usable is the view's, from the tape.
//!
//! ## What is a fact here
//!
//! Three types of this module have no public field and one way to be made.
//!
//! **The descriptions in force** (`Descriptions`) are made by `in_force`. What it establishes
//! is what lets `establishes` be total, and one frame have one reading:
//!
//! - every description is a row (`row::compile`);
//! - one description is of a flow: no two channels are of the same frames;
//! - every row a telling names is one of the rows;
//! - a telling's table has no token twice, and a table of keys no key twice;
//! - on each way a telling leads to a row, the row's shape has the telling's part exactly where
//!   the telling reads a token, and nowhere else; and where the telling reads which key an
//!   object holds, the row's shape has that key always and none of the table's others.
//!
//! **A record that arrived** (`Arrived`) is made by `Arrived::from_delivered`, from what the
//! tape's reader delivered and what the codec of its channel made of its bytes. Rust has no
//! visibility that admits one other crate, so that function is public, and what holds it to
//! one caller is the gate's count of its call sites (kernel spec, section 6).
//!
//! **An assertion** (`Assertion`) is made by `establishes` and by nothing else, so to hold one
//! is to hold that the record at its position established it.

use alloc::vec::Vec;

use crate::description::{
    Code, Description, Output, Part, Presence, Shape, Telling, Told, ToldByKey,
};
use crate::establish::{establish, requested, Delivery, Given};
use crate::fit::{fit, kind_of, Fitted, Kinded};
use crate::history::{DeskEntry, Occurrence};
use crate::instant::{Precision, UtcInstant};
use crate::name::{Party, Scoped};
use crate::num::{Mag, PosMag};
use crate::opt::Opt;
use crate::row::{compile, same_token, Row};
use crate::schema::Digest;
use crate::text::Text;
use crate::tree::{held_under, Held, Member, Node, Segment};

/// The frames a description is of, and that a record is one of.
#[derive(Clone)]
pub enum Flow {
    /// What an origin sent on the streams of that origin and channel, each by the bytes the
    /// tape's `opened` record states.
    Received { origin: Text, channel: Text },
    /// What the desk sent that origin on those streams.
    Sent { origin: Text, channel: Text },
    /// What a writer stated on this channel of its own.
    Stated { channel: Text },
}

/// A channel as it is described: the frames it is of, the party who speaks in them, how its kinds
/// of message are told apart, and whether each frame answers a request the desk sent (an
/// exchange's reply) or its origin sends on its streams unasked (a subscription's messages).
pub struct Channel {
    pub flow: Flow,
    pub party: Code,
    pub telling: Telling,
    pub answers: bool,
}

/// The descriptions in force: rows, the channels whose tellings lead to them, and how the lists
/// some reply rows belong to are paged.
pub struct Descriptions {
    rows: Vec<Row>,
    channels: Vec<Channel>,
    pages: Vec<PagedRow>,
}

/// How the list a reply row belongs to is paged, as the catalog states it for the request that
/// asks it (`takes`): where in the reply's exchange the value its request asked sits (a cursor or
/// an offset), and how the next value and the list's end follow from the reply. Each place is a
/// path of members' keys from the exchange's root.
pub struct Pages {
    pub asked: Vec<Text>,
    pub by: PagedBy,
}

/// How a list's next page follows from a page's reply.
pub enum PagedBy {
    /// By a cursor: left out of the list's first request, each later request asking the cursor
    /// the reply before returned, at `returned`; the list ends as `ends` says.
    Cursor { returned: Vec<Text>, ends: ListEnds },
    /// By an offset, the count of the list's items its request skips: the first request asks
    /// none skipped, each later one the offset before and the items its page's list held, at
    /// `list`; and the list ends at a page whose list holds none, since a page that holds fewer
    /// than its request allowed says nothing where the venue states no most it returns.
    Offset { list: Vec<Text> },
}

/// How a list paged by a cursor states its end.
pub enum ListEnds {
    /// The returned cursor is empty.
    Empty,
    /// The reply returns no cursor.
    Absent,
    /// The returned cursor is empty, or the reply returns none.
    EmptyOrAbsent,
    /// A flag of the reply, at a path of members' keys, holds `is`.
    Flag { path: Vec<Text>, is: bool },
}

/// The paging of one reply row: the row, by its place among the descriptions; the row of the
/// request that asks its pages, by its place; and its pages.
pub struct PagedRow {
    pub row: usize,
    pub asked_by: usize,
    pub pages: Pages,
}

/// One page of a paged list, as its reply states it: the reply row, by its place among the
/// descriptions; the selection its request asked, which is the members of the object that holds
/// its cursor or offset with that left out, ordered by key and each key's values kept in their
/// order, so one selection asked in two orders is one; the value its request asked, where it
/// asked one; the value the next page asks, where there is one (the cursor its reply returned, or
/// the offset past its items, written in decimal); whether it is its list's first page (it asked
/// no cursor, or no item skipped); whether the list ended at it, as the list states its end; and
/// the record that states it.
#[derive(Clone, PartialEq, Eq)]
pub struct Page {
    pub row: usize,
    pub selection: Node,
    pub asked: Opt<Text>,
    pub returned: Opt<Text>,
    pub first: bool,
    pub ended: bool,
    pub at: Mag,
}

/// What a codec made of a frame: its tree, or that the frame is not of the codec's grammar.
/// Every channel has its reader, so every frame is one of these two: there is no frame that
/// was not read.
pub enum Projected {
    Tree { root: Node },
    NotOfItsGrammar,
}

/// When a record happened, on its writer's two clocks, as the tape holds it: nanoseconds on
/// the host's wall clock, and nanoseconds on the writer's monotonic clock (`BootClock`). Every
/// record on a tape was taken at receipt by its writer, so its place on the tape is when the
/// desk had it, and its stamp is when that was on the writer's clocks.
#[derive(Clone, PartialEq, Eq)]
pub struct Stamp {
    pub wall_ns: Mag,
    pub monotonic_ns: Mag,
}

/// The clock a record's monotonic reading is of: a clock of one boot of one host, which is
/// never set and counts through sleep, as the run that wrote the record names it (its host,
/// its boot, and the clock: `CLOCK_MONOTONIC_RAW` on macOS, `CLOCK_BOOTTIME` on Linux). A
/// reading is exact on its own clock, and two readings of one clock are ordered as their
/// values are. Two boots of one host are two clocks: a host runs one boot at a time and never
/// returns to one, so a reading of a later boot's clock proves that no clock of an earlier
/// boot will be read again.
#[derive(Clone, PartialEq, Eq)]
pub struct BootClock {
    pub host: Text,
    pub boot: Text,
    pub clock: Text,
}

/// The run of the tape's appender that placed a record, by the tape's name for it (the place of
/// the record that began the run), and the clock that run stamps with. A tape has one appender at
/// a time, so its runs are successive.
#[derive(Clone, PartialEq, Eq)]
pub struct Writer {
    pub run: Mag,
    pub clock: BootClock,
}

/// A record that arrived: its position on the tape, which is the number of records before it;
/// the frames it is one of, and the tape's stream it came on where it came on one; when, on its
/// writer's clocks, and which run wrote it; what it is called, where it is a statement of the
/// desk's own (the SHA-256 of its bytes); the credential that authenticated its unit, where one
/// did; and what its codec made of its bytes.
pub struct Arrived {
    position: Mag,
    flow: Flow,
    stream: Opt<Mag>,
    stamp: Stamp,
    writer: Writer,
    identity: Opt<Digest>,
    credential: Opt<Text>,
    frame: Projected,
}

impl Arrived {
    /// A record the tape's reader delivered: its place, its flow, the stream it came on by the
    /// tape's name for it (the place of the record that opened it), none for a statement on a
    /// writer's own channel, its stamp, and the run that wrote it; the SHA-256 of its bytes,
    /// which the caller supplies for a statement of the desk's own; the public identifier of the
    /// key that authenticated its unit, as wire's marker records it (an asymmetric key's SPKI
    /// SHA-256 in lowercase hex), which framing gives from the exchange's request, the stream's
    /// opening or the subscription, and none where the protocol leaves it not unique; and what
    /// the codec of its channel made of its bytes. An `Arrived` is made in no other way.
    #[allow(
        clippy::too_many_arguments,
        reason = "each part is a fact the tape's reader delivered, and the record is made once"
    )]
    pub fn from_delivered(
        position: Mag,
        flow: Flow,
        stream: Opt<Mag>,
        stamp: Stamp,
        writer: Writer,
        identity: Opt<Digest>,
        credential: Opt<Text>,
        frame: Projected,
    ) -> Arrived {
        Arrived {
            position,
            flow,
            stream,
            stamp,
            writer,
            identity,
            credential,
            frame,
        }
    }

    /// The tape's stream it came on, where it came on one.
    pub fn stream(&self) -> &Opt<Mag> {
        &self.stream
    }

    /// The credential that authenticated its unit, where one did.
    pub fn credential(&self) -> &Opt<Text> {
        &self.credential
    }

    pub fn position(&self) -> &Mag {
        &self.position
    }

    pub fn flow(&self) -> &Flow {
        &self.flow
    }

    pub fn stamp(&self) -> &Stamp {
        &self.stamp
    }

    /// The run that wrote it, and the clock its stamp's monotonic reading is of.
    pub fn writer(&self) -> &Writer {
        &self.writer
    }

    /// What it is called, where it is a statement of the desk's own: the SHA-256 of its bytes.
    pub fn identity(&self) -> &Opt<Digest> {
        &self.identity
    }

    /// What was made of its bytes.
    pub(crate) fn frame(&self) -> &Projected {
        &self.frame
    }
}

/// What a record that is no frame says has ended: nothing; one stream, on which nothing is
/// received after the record; or every stream of a run, which put no more records on the tape.
/// Each by the tape's name for it, the place of the record that opened or began it.
#[derive(Clone, PartialEq, Eq)]
pub enum Ends {
    Nothing,
    Stream { stream: Mag },
    Run { run: Mag },
}

/// A record of the tape that is no frame of a flow: a part of a unit not yet whole, the tape's
/// own custody, a run's beginning or its stop. It establishes nothing of the world, and its
/// reading still advances what the tape proves of time: its position, its stamp, the run that
/// wrote it, whether it is the beginning of that run, and what it says has ended.
pub struct Unframed {
    position: Mag,
    stamp: Stamp,
    writer: Writer,
    begins: bool,
    ends: Ends,
}

impl Unframed {
    /// A record the tape's reader delivered that is no frame of a flow. Made in no other way.
    pub fn from_delivered(
        position: Mag,
        stamp: Stamp,
        writer: Writer,
        begins: bool,
        ends: Ends,
    ) -> Unframed {
        Unframed {
            position,
            stamp,
            writer,
            begins,
            ends,
        }
    }

    /// What it says has ended.
    pub fn ends(&self) -> &Ends {
        &self.ends
    }

    pub fn position(&self) -> &Mag {
        &self.position
    }

    pub fn stamp(&self) -> &Stamp {
        &self.stamp
    }

    pub fn writer(&self) -> &Writer {
        &self.writer
    }

    /// Whether it is the beginning of its writer's run.
    pub fn begins(&self) -> bool {
        self.begins
    }
}

/// Where a frame stands among its writer's deliveries: the tape's stream it came on, the
/// subscription it is delivered on there where its writer delivers by subscription, and its
/// number where its writer numbers its deliveries. Only a numbered frame stands in a sequence
/// whose numbers witness that nothing between was missed.
#[derive(Clone, PartialEq, Eq)]
pub struct Sequenced {
    pub stream: Mag,
    pub subscription: Opt<Mag>,
    pub number: Opt<Mag>,
}

/// How the stream a statement came on states the later changes of what it states whole, as the
/// statement's output says (`description::Changes`, whose passages say so): each change, or the
/// changes within each step of the venue's schedule combined and sent at its end.
#[derive(Clone, PartialEq, Eq)]
pub enum Carriage {
    Every,
    Conflated { step: Precision },
}

/// One thing a record establishes: an occurrence in a mechanism's log, the instant it is valid
/// at where the message says one, the position, the flow and the stamp of the record that
/// established it, the party who speaks on that record's channel, and where its frame stands in
/// its writer's sequence of deliveries where its row says the frame states it.
pub struct Assertion {
    occurrence: Occurrence,
    valid: Opt<UtcInstant>,
    position: Mag,
    flow: Flow,
    stamp: Stamp,
    party: Party,
    sequence: Opt<Sequenced>,
    changes: Opt<Carriage>,
}

impl Assertion {
    pub fn occurrence(&self) -> &Occurrence {
        &self.occurrence
    }

    pub fn valid(&self) -> &Opt<UtcInstant> {
        &self.valid
    }

    pub fn position(&self) -> &Mag {
        &self.position
    }

    /// The frames its record is one of.
    pub fn flow(&self) -> &Flow {
        &self.flow
    }

    /// When its record happened, on its writer's clocks.
    pub fn stamp(&self) -> &Stamp {
        &self.stamp
    }

    pub fn party(&self) -> &Party {
        &self.party
    }

    /// Where its frame stands in its writer's sequence of deliveries, where its row says the
    /// frame states it, the frame states it, and the frame came on a stream.
    pub fn sequence(&self) -> &Opt<Sequenced> {
        &self.sequence
    }

    /// How the stream its record came on states the later changes of what it states whole, where
    /// its output says; none where the output says nothing of it, so it is a statement at its
    /// instant that no stream carries past it.
    pub fn changes(&self) -> &Opt<Carriage> {
        &self.changes
    }
}

/// Which description was being read where a frame is not as described.
pub enum Reading {
    /// The codec's grammar.
    Codec,
    /// The channel's: no description is of the record's flow, or its telling leads to no row.
    Channel,
    /// A row.
    Row { index: usize },
    /// The kernel's own form of a statement on one of the desk's own channels: an instruction
    /// of the desk's, or a statement of the custodian's (`instruct`).
    Statement,
}

/// What a record establishes, or that its frame is not as described.
pub enum Establishes {
    What { assertions: Vec<Assertion> },
    NotAsDescribed { of: Reading, place: Vec<Segment> },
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

fn same_stream(origin: &Text, channel: &Text, other_origin: &Text, other_channel: &Text) -> bool {
    let of_origin = origin.is(other_origin.bytes());
    let of_channel = channel.is(other_channel.bytes());
    both(of_origin, of_channel)
}

/// Two flows are of the same frames: the same way, on the same origin and channel bytes.
fn same_flow(left: &Flow, right: &Flow) -> bool {
    match left {
        Flow::Received { origin, channel } => match right {
            Flow::Received {
                origin: other_origin,
                channel: other_channel,
            } => same_stream(origin, channel, other_origin, other_channel),
            Flow::Sent {
                origin: _,
                channel: _,
            }
            | Flow::Stated { channel: _ } => false,
        },
        Flow::Sent { origin, channel } => match right {
            Flow::Sent {
                origin: other_origin,
                channel: other_channel,
            } => same_stream(origin, channel, other_origin, other_channel),
            Flow::Received {
                origin: _,
                channel: _,
            }
            | Flow::Stated { channel: _ } => false,
        },
        Flow::Stated { channel } => match right {
            Flow::Stated {
                channel: other_channel,
            } => channel.is(other_channel.bytes()),
            Flow::Received {
                origin: _,
                channel: _,
            }
            | Flow::Sent {
                origin: _,
                channel: _,
            } => false,
        },
    }
}

fn described_before(channels: &[Channel], before: usize, flow: &Flow) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_flow(&channels[j].flow, flow);
        found = either(found, same);
        j += 1;
    }
    found
}

/// One description is of a flow.
fn flows_are_distinct(channels: &[Channel]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < channels.len() {
        let again = described_before(channels, i, &channels[i].flow);
        twice = either(twice, again);
        i += 1;
    }
    !twice
}

fn told_before(kinds: &[Told], before: usize, told: &Told) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_token(&kinds[j].token, &told.token);
        found = either(found, same);
        j += 1;
    }
    found
}

fn tokens_are_distinct(kinds: &[Told]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < kinds.len() {
        let again = told_before(kinds, i, &kinds[i]);
        twice = either(twice, again);
        i += 1;
    }
    !twice
}

fn keyed_before(kinds: &[ToldByKey], before: usize, key: &[u8]) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = kinds[j].key.is(key);
        found = either(found, same);
        j += 1;
    }
    found
}

fn keys_are_distinct(kinds: &[ToldByKey]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < kinds.len() {
        let again = keyed_before(kinds, i, kinds[i].key.bytes());
        twice = either(twice, again);
        i += 1;
    }
    !twice
}

// A row's shape against the way a telling led to it.

/// Where a member of this key is among an object's members, so far.
#[derive(Clone, Copy)]
enum Found {
    NotYet,
    At { place: usize },
}

fn looked(found: Found, place: usize, is_it: bool) -> Found {
    match found {
        Found::At { place: at } => Found::At { place: at },
        Found::NotYet => {
            if is_it {
                Found::At { place }
            } else {
                Found::NotYet
            }
        }
    }
}

fn member_of(members: &[Part], key: &[u8]) -> Found {
    let mut found = Found::NotYet;
    let mut i: usize = 0;
    while i < members.len() {
        let is_it = members[i].key().is(key);
        found = looked(found, i, is_it);
        i += 1;
    }
    found
}

/// What a path is to end at in a row's shape: the telling's part, or an object that holds one
/// key of a table and none of its others.
enum Wanted {
    TellingPart,
    Holding { keys: Vec<Text>, chosen: usize },
}

/// Whether the shape a path ends at is the one wanted.
fn is_wanted(shape: &Shape, wanted: &Wanted) -> bool {
    match wanted {
        Wanted::TellingPart => match shape {
            Shape::Telling => true,
            Shape::Object {
                members: _,
                additional: _,
            }
            | Shape::List { element: _ }
            | Shape::Map { key: _, element: _ }
            | Shape::Tuple { parts: _ }
            | Shape::Token {
                read: _,
                also: _,
                unsaid: _,
            }
            | Shape::NotHeld { form: _ } => false,
        },
        Wanted::Holding { keys, chosen } => match shape {
            Shape::Object {
                members,
                additional: _,
            } => chosen_only(members, keys, *chosen),
            Shape::Telling
            | Shape::List { element: _ }
            | Shape::Map { key: _, element: _ }
            | Shape::Tuple { parts: _ }
            | Shape::Token {
                read: _,
                also: _,
                unsaid: _,
            }
            | Shape::NotHeld { form: _ } => false,
        },
    }
}

// Whether a path leads, through objects by key and tuples by position, to the shape wanted.
// These call one another, and neither goes over a sequence.

fn under_member(part: &Part, path: &[Segment], from: usize, wanted: &Wanted) -> bool {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => leads_to(shape, path, from, wanted),
        Part::ListOrNone {
            key: _,
            element: _,
            by: _,
        } => false,
        Part::Carries {
            key: _,
            coordinate: _,
        } => false,
    }
}

fn under_key(members: &[Part], key: &[u8], path: &[Segment], from: usize, wanted: &Wanted) -> bool {
    match member_of(members, key) {
        Found::At { place } => under_member(&members[place], path, from, wanted),
        Found::NotYet => false,
    }
}

fn at_position(
    parts: &[Shape],
    position: usize,
    path: &[Segment],
    from: usize,
    wanted: &Wanted,
) -> bool {
    if position < parts.len() {
        leads_to(&parts[position], path, from, wanted)
    } else {
        false
    }
}

fn leads_to(shape: &Shape, path: &[Segment], from: usize, wanted: &Wanted) -> bool {
    if from < path.len() {
        match shape {
            Shape::Object {
                members,
                additional: _,
            } => match &path[from] {
                Segment::Key { name: key } => {
                    under_key(members, key.bytes(), path, from + 1, wanted)
                }
                Segment::Position { position: _ } => false,
            },
            Shape::Tuple { parts } => match &path[from] {
                Segment::Position { position } => {
                    at_position(parts, *position, path, from + 1, wanted)
                }
                Segment::Key { name: _ } => false,
            },
            Shape::List { element: _ }
            | Shape::Map { key: _, element: _ }
            | Shape::Token {
                read: _,
                also: _,
                unsaid: _,
            }
            | Shape::Telling
            | Shape::NotHeld { form: _ } => false,
        }
    } else {
        is_wanted(shape, wanted)
    }
}

// How many telling parts a shape has within its own group. These call one another, so each
// goes over a sequence by calling itself on the rest (see `fit`).

fn telling_parts(shape: &Shape, so_far: usize) -> usize {
    match shape {
        Shape::Telling => so_far + 1,
        Shape::Object {
            members,
            additional: _,
        } => telling_parts_of_members(members, 0, so_far),
        Shape::Tuple { parts } => telling_parts_of_parts(parts, 0, so_far),
        Shape::List { element: _ }
        | Shape::Map { key: _, element: _ }
        | Shape::Token {
            read: _,
            also: _,
            unsaid: _,
        }
        | Shape::NotHeld { form: _ } => so_far,
    }
}

fn telling_parts_of_part(part: &Part, so_far: usize) -> usize {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => telling_parts(shape, so_far),
        Part::ListOrNone {
            key: _,
            element: _,
            by: _,
        } => so_far,
        Part::Carries {
            key: _,
            coordinate: _,
        } => so_far,
    }
}

fn telling_parts_of_members(members: &[Part], from: usize, so_far: usize) -> usize {
    if from < members.len() {
        telling_parts_of_members(
            members,
            from + 1,
            telling_parts_of_part(&members[from], so_far),
        )
    } else {
        so_far
    }
}

fn telling_parts_of_parts(parts: &[Shape], from: usize, so_far: usize) -> usize {
    if from < parts.len() {
        telling_parts_of_parts(parts, from + 1, telling_parts(&parts[from], so_far))
    } else {
        so_far
    }
}

fn always_there(part: &Part) -> bool {
    match part {
        Part::Of {
            key: _,
            presence,
            shape: _,
        } => *presence == Presence::Always,
        Part::ListOrNone {
            key: _,
            element: _,
            by: _,
        } => false,
        Part::Carries {
            key: _,
            coordinate: _,
        } => false,
    }
}

// A telling against the rows. `routes` is what the telling has read on the way to where it
// stands. These call one another, so each goes over a table by calling itself on the rest.

fn telling_is_sound(telling: &Telling, rows: &[Row], routes: &Routes) -> bool {
    match telling {
        Telling::Row { row: index } => {
            if *index < rows.len() {
                way_is_as_told(&rows[*index].written().message.shape, routes)
            } else {
                false
            }
        }
        Telling::ByToken { path, kinds } => {
            let distinct = tokens_are_distinct(kinds);
            let within = tokens_are_sound(kinds, 0, rows, &with_token(routes, path));
            both(distinct, within)
        }
        Telling::ByKey { path, kinds } => {
            let distinct = keys_are_distinct(kinds);
            let within = keys_are_sound(path, kinds, 0, rows, routes);
            both(distinct, within)
        }
    }
}

fn tokens_are_sound(kinds: &[Told], from: usize, rows: &[Row], routes: &Routes) -> bool {
    if from < kinds.len() {
        let this = telling_is_sound(&kinds[from].telling, rows, routes);
        let rest = tokens_are_sound(kinds, from + 1, rows, routes);
        both(this, rest)
    } else {
        true
    }
}

fn keys_are_sound(
    path: &[Segment],
    kinds: &[ToldByKey],
    from: usize,
    rows: &[Row],
    routes: &Routes,
) -> bool {
    if from < kinds.len() {
        let this = telling_is_sound(
            &kinds[from].telling,
            rows,
            &with_key(routes, path, kinds, from),
        );
        let rest = keys_are_sound(path, kinds, from + 1, rows, routes);
        both(this, rest)
    } else {
        true
    }
}

/// What a telling has read on the way to where it stands: the paths of the tokens it read, and
/// for each object it told by key, the path, the table's keys and which of them led here.
struct Routes {
    tokens: Vec<Vec<Segment>>,
    keyed: Vec<Keyed>,
}

struct Keyed {
    path: Vec<Segment>,
    keys: Vec<Text>,
    chosen: usize,
}

fn copied(path: &[Segment]) -> Vec<Segment> {
    let mut out: Vec<Segment> = Vec::new();
    let mut i: usize = 0;
    while i < path.len() {
        out.push(path[i].clone());
        i += 1;
    }
    out
}

fn copied_paths(paths: &[Vec<Segment>]) -> Vec<Vec<Segment>> {
    let mut out: Vec<Vec<Segment>> = Vec::new();
    let mut i: usize = 0;
    while i < paths.len() {
        out.push(copied(&paths[i]));
        i += 1;
    }
    out
}

fn copied_keys(keys: &[Text]) -> Vec<Text> {
    let mut out: Vec<Text> = Vec::new();
    let mut i: usize = 0;
    while i < keys.len() {
        out.push(keys[i].clone());
        i += 1;
    }
    out
}

fn copied_keyed(keyed: &[Keyed]) -> Vec<Keyed> {
    let mut out: Vec<Keyed> = Vec::new();
    let mut i: usize = 0;
    while i < keyed.len() {
        out.push(Keyed {
            path: copied(&keyed[i].path),
            keys: copied_keys(&keyed[i].keys),
            chosen: keyed[i].chosen,
        });
        i += 1;
    }
    out
}

fn with_token(routes: &Routes, path: &[Segment]) -> Routes {
    let mut tokens = copied_paths(&routes.tokens);
    tokens.push(copied(path));
    Routes {
        tokens,
        keyed: copied_keyed(&routes.keyed),
    }
}

fn keys_of(kinds: &[ToldByKey]) -> Vec<Text> {
    let mut out: Vec<Text> = Vec::new();
    let mut i: usize = 0;
    while i < kinds.len() {
        out.push(kinds[i].key.clone());
        i += 1;
    }
    out
}

fn with_key(routes: &Routes, path: &[Segment], kinds: &[ToldByKey], chosen: usize) -> Routes {
    let mut keyed = copied_keyed(&routes.keyed);
    keyed.push(Keyed {
        path: copied(path),
        keys: keys_of(kinds),
        chosen,
    });
    Routes {
        tokens: copied_paths(&routes.tokens),
        keyed,
    }
}

fn is_always_member(members: &[Part], key: &[u8]) -> bool {
    match member_of(members, key) {
        Found::At { place } => always_there(&members[place]),
        Found::NotYet => false,
    }
}

fn is_member(members: &[Part], key: &[u8]) -> bool {
    match member_of(members, key) {
        Found::At { place: _ } => true,
        Found::NotYet => false,
    }
}

/// The chosen key is always a member, and no other key of the table is a member.
fn chosen_only(members: &[Part], keys: &[Text], chosen: usize) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < keys.len() {
        let as_told = key_is_as_told(members, keys[i].bytes(), i == chosen);
        all = both(all, as_told);
        i += 1;
    }
    all
}

/// The chosen key is always a member; any other key of the table is no member.
fn key_is_as_told(members: &[Part], key: &[u8], is_chosen: bool) -> bool {
    if is_chosen {
        is_always_member(members, key)
    } else {
        !is_member(members, key)
    }
}

/// A row's shape is as the way to it needs: a telling part at each path a token was read at,
/// no telling part anywhere else, and each object told by key holding its key and no other.
fn way_is_as_told(shape: &Shape, routes: &Routes) -> bool {
    let mut all = telling_parts(shape, 0) == routes.tokens.len();
    let mut i: usize = 0;
    while i < routes.tokens.len() {
        let part = leads_to(shape, &routes.tokens[i], 0, &Wanted::TellingPart);
        all = both(all, part);
        i += 1;
    }
    let mut j: usize = 0;
    while j < routes.keyed.len() {
        let holding = Wanted::Holding {
            keys: copied_keys(&routes.keyed[j].keys),
            chosen: routes.keyed[j].chosen,
        };
        let keyed = leads_to(shape, &routes.keyed[j].path, 0, &holding);
        all = both(all, keyed);
        j += 1;
    }
    all
}

fn channels_are_sound(channels: &[Channel], rows: &[Row]) -> bool {
    let mut all = flows_are_distinct(channels);
    let mut i: usize = 0;
    while i < channels.len() {
        let start = Routes {
            tokens: Vec::new(),
            keyed: Vec::new(),
        };
        let sound = telling_is_sound(&channels[i].telling, rows, &start);
        let carried = carriage_is_sound(&channels[i], rows);
        all = both(all, both(sound, carried));
        i += 1;
    }
    all
}

// A frame that answers a request the desk sent states what was asked and nothing after it, so no
// row of a channel whose frames answer requests says its stream states a book's later changes.
// These call one another, so each goes over a table by calling itself on the rest.

fn carriage_is_sound(channel: &Channel, rows: &[Row]) -> bool {
    if channel.answers {
        rows_state_no_changes(&channel.telling, rows)
    } else {
        true
    }
}

fn rows_state_no_changes(telling: &Telling, rows: &[Row]) -> bool {
    match telling {
        Telling::Row { row: index } => {
            if *index < rows.len() {
                outputs_state_no_changes(&rows[*index].written().outputs)
            } else {
                false
            }
        }
        Telling::ByToken { path: _, kinds } => told_state_no_changes(kinds, 0, rows),
        Telling::ByKey { path: _, kinds } => keyed_state_no_changes(kinds, 0, rows),
    }
}

fn told_state_no_changes(kinds: &[Told], from: usize, rows: &[Row]) -> bool {
    if from < kinds.len() {
        let this = rows_state_no_changes(&kinds[from].telling, rows);
        let rest = told_state_no_changes(kinds, from + 1, rows);
        both(this, rest)
    } else {
        true
    }
}

fn keyed_state_no_changes(kinds: &[ToldByKey], from: usize, rows: &[Row]) -> bool {
    if from < kinds.len() {
        let this = rows_state_no_changes(&kinds[from].telling, rows);
        let rest = keyed_state_no_changes(kinds, from + 1, rows);
        both(this, rest)
    } else {
        true
    }
}

fn outputs_state_no_changes(outputs: &[Output]) -> bool {
    let mut none = true;
    let mut i: usize = 0;
    while i < outputs.len() {
        let this = states_no_changes(&outputs[i]);
        none = both(none, this);
        i += 1;
    }
    none
}

fn states_no_changes(output: &Output) -> bool {
    match &output.changes {
        Opt::None => true,
        Opt::Some { value: _ } => false,
    }
}

/// The rows compiled so far, and one more description as a row, where each is one.
fn and_row(so_far: Option<Vec<Row>>, written: Description) -> Option<Vec<Row>> {
    match so_far {
        None => None,
        Some(rows) => match compile(written) {
            None => None,
            Some(compiled) => {
                let mut rows = rows;
                rows.push(compiled);
                Some(rows)
            }
        },
    }
}

fn compiled(descriptions: Vec<Description>) -> Option<Vec<Row>> {
    let mut so_far: Option<Vec<Row>> = Some(Vec::new());
    for written in descriptions {
        so_far = and_row(so_far, written);
    }
    so_far
}

/// These channels and descriptions as the descriptions in force, where they are a set that one
/// frame has one reading under.
pub fn in_force(channels: Vec<Channel>, descriptions: Vec<Description>) -> Option<Descriptions> {
    match compiled(descriptions) {
        None => None,
        Some(rows) => {
            if channels_are_sound(&channels, &rows) {
                Some(Descriptions {
                    rows,
                    channels,
                    pages: Vec::new(),
                })
            } else {
                None
            }
        }
    }
}

/// Whether a channel's description is of the frames a record is one of.
fn is_of(channel: &Channel, flow: &Flow) -> bool {
    same_flow(&channel.flow, flow)
}

fn channel_of(channels: &[Channel], flow: &Flow) -> Found {
    let mut found = Found::NotYet;
    let mut i: usize = 0;
    while i < channels.len() {
        let is_it = is_of(&channels[i], flow);
        found = looked(found, i, is_it);
        i += 1;
    }
    found
}

fn nowhere() -> Vec<Segment> {
    Vec::new()
}

/// The name a description's code is, as a party.
fn party_of(code: &Code) -> Party {
    Party::of(Scoped::of(code.registry.bytes(), code.code.bytes()))
}

/// Where a frame that states its place among its writer's deliveries stands, where it came on a
/// stream.
fn sequenced(delivery: Opt<Delivery>, stream: &Opt<Mag>) -> Opt<Sequenced> {
    match delivery {
        Opt::None => Opt::None,
        Opt::Some { value } => match stream {
            Opt::None => Opt::None,
            Opt::Some { value: stream } => Opt::Some {
                value: Sequenced {
                    stream: stream.clone(),
                    subscription: value.subscription,
                    number: value.number,
                },
            },
        },
    }
}

/// Each entry a row gave, as an assertion of this record, spoken by this party.
fn stamped(entries: Vec<Given>, arrived: &Arrived, party: &Party) -> Vec<Assertion> {
    let mut assertions: Vec<Assertion> = Vec::new();
    for entry in entries {
        let Given {
            occurrence,
            valid,
            sequence,
            changes,
        } = entry;
        assertions.push(Assertion {
            occurrence,
            valid,
            position: arrived.position.clone(),
            flow: arrived.flow.clone(),
            stamp: arrived.stamp.clone(),
            party: party.clone(),
            sequence: sequenced(sequence, &arrived.stream),
            changes,
        });
    }
    assertions
}

/// What a frame fitted to its row establishes.
fn of_row(
    described: &Row,
    index: usize,
    arrived: &Arrived,
    party: &Party,
    root: &Node,
) -> Establishes {
    match fit(described, root, &arrived.credential) {
        Fitted::As { scope } => Establishes::What {
            assertions: stamped(establish(described, &scope).entries, arrived, party),
        },
        Fitted::Not { place } => Establishes::NotAsDescribed {
            of: Reading::Row { index },
            place,
        },
    }
}

fn of_tree(
    descriptions: &Descriptions,
    channel: &Channel,
    arrived: &Arrived,
    root: &Node,
) -> Establishes {
    match kind_of(&channel.telling, root) {
        Kinded::Row { row: index } => {
            let party = party_of(&channel.party);
            of_row(&descriptions.rows[index], index, arrived, &party, root)
        }
        Kinded::Not { place } => Establishes::NotAsDescribed {
            of: Reading::Channel,
            place,
        },
    }
}

impl Descriptions {
    /// Whether a description is of these frames.
    pub(crate) fn describes(&self, flow: &Flow) -> bool {
        match channel_of(&self.channels, flow) {
            Found::At { place: _ } => true,
            Found::NotYet => false,
        }
    }

    /// These descriptions with the paging of their reply rows: none where a row named is not
    /// among them, or is named twice.
    pub fn with_pages(self, paged: Vec<PagedRow>) -> Option<Descriptions> {
        let Descriptions {
            rows,
            channels,
            pages,
        } = self;
        let mut all = pages;
        for each in paged {
            if each.row >= rows.len() || each.asked_by >= rows.len() || is_paged(&all, each.row, 0)
            {
                return None;
            }
            all.push(each);
        }
        Some(Descriptions {
            rows,
            channels,
            pages: all,
        })
    }

    /// The paging of the list a request row asks, where the descriptions page one: the reply row
    /// its pages are filed under, the request row, and how they are paged.
    pub fn paging_asked_by(&self, request: usize) -> Option<&PagedRow> {
        asked_by_from(&self.pages, request, 0)
    }

    /// The row a frame the desk sends on a flow is, by its place among the descriptions, where
    /// its channel's telling leads to one.
    pub fn sent_row(&self, flow: &Flow, frame: &Node) -> Option<usize> {
        match channel_of(&self.channels, flow) {
            Found::NotYet => None,
            Found::At { place } => match kind_of(&self.channels[place].telling, frame) {
                Kinded::Not { place: _ } => None,
                Kinded::Row { row } => Some(row),
            },
        }
    }

    /// The page a frame states, where it is a frame of a reply row whose list is paged, its
    /// cursors are each absent or text, and the object holding its asked cursor is an object.
    /// The view asks it only of a frame read as described.
    pub fn page_of(&self, arrived: &Arrived) -> Option<Page> {
        match channel_of(&self.channels, &arrived.flow) {
            Found::NotYet => None,
            Found::At { place } => match &arrived.frame {
                Projected::NotOfItsGrammar => None,
                Projected::Tree { root } => match kind_of(&self.channels[place].telling, root) {
                    Kinded::Not { place: _ } => None,
                    Kinded::Row { row } => match paging_of(&self.pages, row, 0) {
                        None => None,
                        Some(paged) => page_at(row, &paged.pages, root, arrived.position()),
                    },
                },
            },
        }
    }

    /// Whether each frame of these answers a request the desk sent, as its channel is described:
    /// a stream of such a channel states nothing its origin was not asked for.
    pub fn answers(&self, flow: &Flow) -> bool {
        match channel_of(&self.channels, flow) {
            Found::At { place } => channel_answers(&self.channels, place),
            Found::NotYet => false,
        }
    }
}

/// The page a reply of a paged row states, where the object holding its asked value is an
/// object and the values it asks and returns are each of their form.
fn page_at(row: usize, pages: &Pages, root: &Node, at: &Mag) -> Option<Page> {
    let length = pages.asked.len();
    if length == 0 {
        return None;
    }
    let last = &pages.asked[length - 1];
    match at_path_to(root, &pages.asked, 0, length - 1) {
        Some(Node::Object { members }) => match cursor_of(at_path(root, &pages.asked, 0)) {
            None => None,
            Some(asked) => {
                let of = Of {
                    row,
                    members,
                    last,
                    at,
                };
                paged_by(&of, &pages.by, asked, root)
            }
        },
        Some(
            Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null,
        )
        | None => None,
    }
}

/// What a page of a reply states beside its values: its row, the members of the object its
/// selection is made of, the key of the value its request asked, and its record.
struct Of<'a> {
    row: usize,
    members: &'a [Member],
    last: &'a Text,
    at: &'a Mag,
}

/// The page a reply states, by how its list is paged.
fn paged_by(of: &Of<'_>, by: &PagedBy, asked: Opt<Text>, root: &Node) -> Option<Page> {
    match by {
        PagedBy::Cursor { returned, ends } => {
            cursor_page(of, asked, cursor_of(at_path(root, returned, 0)), ends, root)
        }
        PagedBy::Offset { list } => offset_page(of, asked, at_path(root, list, 0)),
    }
}

/// The page of a list paged by a cursor: the cursor its reply returned, where it is absent or text.
fn cursor_page(
    of: &Of<'_>,
    asked: Opt<Text>,
    returned: Option<Opt<Text>>,
    ends: &ListEnds,
    root: &Node,
) -> Option<Page> {
    match returned {
        None => None,
        Some(returned) => {
            let ended = list_ended(ends, &returned, root);
            let first = matches!(asked, Opt::None);
            Some(Page {
                row: of.row,
                selection: selection_of(of.members, of.last),
                asked,
                returned,
                first,
                ended,
                at: of.at.clone(),
            })
        }
    }
}

/// The page of a list paged by an offset: one that asked an offset in its one decimal form.
fn offset_page(of: &Of<'_>, asked: Opt<Text>, list: Option<&Node>) -> Option<Page> {
    match &asked {
        Opt::None => None,
        Opt::Some { value } => match decimal_of(value.bytes(), 0, Mag::zero()) {
            None => None,
            Some(skipped) => offset_page_of(of, &asked, skipped, list),
        },
    }
}

/// The page of a list paged by an offset that skipped this many items, where its reply holds a
/// list at the place its paging names: the next asks the offset past the items it held, and it
/// ends the list where it holds none.
fn offset_page_of(
    of: &Of<'_>,
    asked: &Opt<Text>,
    skipped: Mag,
    list: Option<&Node>,
) -> Option<Page> {
    match list {
        Some(Node::Array { items }) => {
            let held = count_of(items, 0, Mag::zero());
            let next = skipped.add(&held);
            Some(Page {
                row: of.row,
                selection: selection_of(of.members, of.last),
                asked: asked.clone(),
                returned: Opt::Some {
                    value: Text::from_bytes(&decimal(&next)),
                },
                first: skipped.is_zero(),
                ended: held.is_zero(),
                at: of.at.clone(),
            })
        }
        Some(
            Node::Object { members: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null,
        )
        | None => None,
    }
}

/// What a tree holds at the steps of a path from `from` up to `to`: none where a step names no
/// member, or a key held twice.
fn at_path_to<'a>(node: &'a Node, path: &[Text], from: usize, to: usize) -> Option<&'a Node> {
    if from < to {
        match node {
            Node::Object { members } => match held_under(members, path[from].bytes()) {
                Held::Once { value } => at_path_to(value, path, from + 1, to),
                Held::Never | Held::Twice => None,
            },
            Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => None,
        }
    } else {
        Some(node)
    }
}

/// How many items a list holds, from `from` on, counted onto `so_far`.
fn count_of(items: &[Node], from: usize, so_far: Mag) -> Mag {
    if from < items.len() {
        count_of(items, from + 1, so_far.add(&Mag::one()))
    } else {
        so_far
    }
}

/// Whether a byte is a decimal digit.
fn is_digit(byte: u8) -> bool {
    let at_least_zero = byte >= 48;
    let at_most_nine = byte <= 57;
    at_least_zero && at_most_nine
}

/// Whether a byte at a place of a numeral leaves it in its one written form: not after a zero
/// that stands first.
fn in_one_form(bytes: &[u8], from: usize) -> bool {
    if from == 1 {
        bytes[0] != 48
    } else {
        true
    }
}

/// A natural number written in decimal digits, from byte `from` on, given the value of those
/// before: none where a byte is no digit, or where it is written with no digit or with a zero
/// before others, so each number has one written form.
fn decimal_of(bytes: &[u8], from: usize, before: Mag) -> Option<Mag> {
    if from < bytes.len() {
        let byte = bytes[from];
        if is_digit(byte) && in_one_form(bytes, from) {
            let ten = Mag::from_u64(10);
            let digit = Mag::from_u64(u64::from(byte - 48));
            decimal_of(bytes, from + 1, before.mul(&ten).add(&digit))
        } else {
            None
        }
    } else if bytes.is_empty() {
        None
    } else {
        Some(before)
    }
}

/// The byte that writes a digit, the remainder of a division by ten.
fn digit_byte(digit: u64) -> u8 {
    match digit {
        0 => b'0',
        1 => b'1',
        2 => b'2',
        3 => b'3',
        4 => b'4',
        5 => b'5',
        6 => b'6',
        7 => b'7',
        8 => b'8',
        9 => b'9',
        _ => unreachable!("a remainder of ten is a digit"),
    }
}

/// A natural number in its one decimal form: its digits, the most significant first, with no
/// zero before others.
fn decimal(number: &Mag) -> Vec<u8> {
    let ten = match PosMag::from_u64(10) {
        Some(ten) => ten,
        None => unreachable!("ten is positive"),
    };
    let parts = number.div_rem(&ten);
    let mut out = if parts.quot.is_zero() {
        Vec::new()
    } else {
        decimal(&parts.quot)
    };
    out.push(digit_byte(parts.rem.limb_at(0)));
    out
}

/// Whether a row is among those paged, from `from` on.
fn is_paged(paged: &[PagedRow], row: usize, from: usize) -> bool {
    if from < paged.len() {
        either(paged[from].row == row, is_paged(paged, row, from + 1))
    } else {
        false
    }
}

/// The paging a request row asks, from `from` on.
fn asked_by_from(paged: &[PagedRow], request: usize, from: usize) -> Option<&PagedRow> {
    if from < paged.len() {
        if paged[from].asked_by == request {
            Some(&paged[from])
        } else {
            asked_by_from(paged, request, from + 1)
        }
    } else {
        None
    }
}

/// The cursor a request the desk sends asks, as its frame holds it at the place its list's
/// paging names in the reply's exchange (whose first step is the exchange's `request`): absent
/// where it asks none, and none where what it holds there is no cursor.
pub fn cursor_asked(pages: &Pages, request: &Node) -> Option<Opt<Text>> {
    cursor_of(at_path(request, &pages.asked, 1))
}

/// The paging of a row, from `from` on.
fn paging_of(paged: &[PagedRow], row: usize, from: usize) -> Option<&PagedRow> {
    if from < paged.len() {
        if paged[from].row == row {
            Some(&paged[from])
        } else {
            paging_of(paged, row, from + 1)
        }
    } else {
        None
    }
}

/// What a tree holds at a path of members' keys, from step `from` on: none where a step names
/// no member, or a key held twice.
fn at_path<'a>(node: &'a Node, path: &[Text], from: usize) -> Option<&'a Node> {
    if from < path.len() {
        match node {
            Node::Object { members } => match held_under(members, path[from].bytes()) {
                Held::Once { value } => at_path(value, path, from + 1),
                Held::Never | Held::Twice => None,
            },
            Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => None,
        }
    } else {
        Some(node)
    }
}

/// A cursor or an offset as a frame holds it: absent where nothing is held; its written form, text
/// or a number, held alone or as the one part of a request's query member; and none where what is
/// held is neither.
fn cursor_of(held: Option<&Node>) -> Option<Opt<Text>> {
    match held {
        None => Some(Opt::None),
        Some(Node::Text { bytes } | Node::Number { bytes }) => Some(Opt::Some {
            value: bytes.clone(),
        }),
        Some(Node::Array { items }) => {
            if items.len() == 1 {
                match &items[0] {
                    Node::Text { bytes } | Node::Number { bytes } => Some(Opt::Some {
                        value: bytes.clone(),
                    }),
                    Node::Object { members: _ }
                    | Node::Array { items: _ }
                    | Node::Flag { value: _ }
                    | Node::Null => None,
                }
            } else {
                None
            }
        }
        Some(Node::Object { members: _ } | Node::Flag { value: _ } | Node::Null) => None,
    }
}

/// Whether a list ended at a reply, as the list states its end.
fn list_ended(ends: &ListEnds, returned: &Opt<Text>, root: &Node) -> bool {
    let empty = match returned {
        Opt::Some { value } => value.bytes().is_empty(),
        Opt::None => false,
    };
    let absent = match returned {
        Opt::Some { value: _ } => false,
        Opt::None => true,
    };
    match ends {
        ListEnds::Empty => empty,
        ListEnds::Absent => absent,
        ListEnds::EmptyOrAbsent => either(empty, absent),
        ListEnds::Flag { path, is } => match at_path(root, path, 0) {
            Some(Node::Flag { value }) => *value == *is,
            Some(
                Node::Object { members: _ }
                | Node::Array { items: _ }
                | Node::Text { bytes: _ }
                | Node::Number { bytes: _ }
                | Node::Null,
            )
            | None => false,
        },
    }
}

/// Whether one key's bytes come after another's, byte by byte, a key that is a prefix of another
/// before it.
fn key_after(a: &[u8], b: &[u8], from: usize) -> bool {
    if from < a.len() {
        if from < b.len() {
            if a[from] == b[from] {
                key_after(a, b, from + 1)
            } else {
                a[from] > b[from]
            }
        } else {
            true
        }
    } else {
        false
    }
}

/// Members in order of their keys, one more put after every member whose key is not after its
/// own, so members of one key keep the order they came in.
fn inserted(sorted: Vec<Member>, member: Member) -> Vec<Member> {
    let mut out: Vec<Member> = Vec::new();
    let mut placed = false;
    for held in sorted {
        if !placed && key_after(held.key.bytes(), member.key.bytes(), 0) {
            out.push(Member {
                key: member.key.clone(),
                value: member.value.clone(),
            });
            placed = true;
        }
        out.push(held);
    }
    if !placed {
        out.push(member);
    }
    out
}

/// An object's members but the one keyed `left_out`, in order of their keys.
fn sorted_without(members: &[Member], left_out: &Text) -> Vec<Member> {
    let mut sorted: Vec<Member> = Vec::new();
    for member in members {
        if !member.key.is(left_out.bytes()) {
            sorted = inserted(
                sorted,
                Member {
                    key: member.key.clone(),
                    value: member.value.clone(),
                },
            );
        }
    }
    sorted
}

/// The selection a request of a paged list asks, as a page of the list files it: the members of
/// the object that holds its cursor, the cursor left out, in order of their keys and each key's
/// values kept in their order, so one selection asked in two orders is one.
pub fn selection_of(holder: &[Member], cursor: &Text) -> Node {
    Node::Object {
        members: sorted_without(holder, cursor),
    }
}

fn channel_answers(channels: &[Channel], place: usize) -> bool {
    channels[place].answers
}

// An act's frame leaves out every place that carries one of the act's coordinates. These call one
// another, so each goes over a sequence by calling itself on the rest (see `fit`).

/// Whether a node of a frame that fitted its shape holds no key that carries the record or the
/// identity, within the root group: what the desk does not write. A credential's key is in no
/// frame that fitted.
fn leaves_carried(shape: &Shape, node: &Node) -> bool {
    match shape {
        Shape::Object {
            members,
            additional: _,
        } => match node {
            Node::Object { members: held } => members_leave_carried(members, 0, held),
            Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => true,
        },
        Shape::Tuple { parts } => match node {
            Node::Array { items } => parts_leave_carried(parts, items, 0),
            Node::Object { members: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => true,
        },
        Shape::List { element: _ }
        | Shape::Map { key: _, element: _ }
        | Shape::Token {
            read: _,
            also: _,
            unsaid: _,
        }
        | Shape::Telling
        | Shape::NotHeld { form: _ } => true,
    }
}

fn member_leaves_carried(part: &Part, held: &[Member]) -> bool {
    match part {
        Part::Carries { key, coordinate: _ } => match held_under(held, key.bytes()) {
            Held::Never => true,
            Held::Once { value: _ } | Held::Twice => false,
        },
        Part::Of {
            key,
            presence: _,
            shape,
        } => match held_under(held, key.bytes()) {
            Held::Once { value } => leaves_carried(shape, value),
            Held::Never | Held::Twice => true,
        },
        Part::ListOrNone {
            key: _,
            element: _,
            by: _,
        } => true,
    }
}

fn members_leave_carried(members: &[Part], from: usize, held: &[Member]) -> bool {
    if from < members.len() {
        let this = member_leaves_carried(&members[from], held);
        let rest = members_leave_carried(members, from + 1, held);
        both(this, rest)
    } else {
        true
    }
}

fn parts_leave_carried(parts: &[Shape], items: &[Node], from: usize) -> bool {
    if from < parts.len() {
        let this = if from < items.len() {
            leaves_carried(&parts[from], &items[from])
        } else {
            true
        };
        let rest = parts_leave_carried(parts, items, from + 1);
        both(this, rest)
    } else {
        true
    }
}

/// What an act's frame asks of its origin, read as a frame the desk sends on its flow, under the
/// credential it goes under: the request its row reads of it, where the frame is as that flow's
/// description says, leaves out every place that carries one of the act's coordinates, and is of
/// a row that says what its frames ask. Otherwise nothing is asked that a law can read.
pub fn asks(
    descriptions: &Descriptions,
    flow: &Flow,
    credential: &Opt<Text>,
    root: &Node,
) -> Option<DeskEntry> {
    match channel_of(&descriptions.channels, flow) {
        Found::NotYet => None,
        Found::At { place } => match kind_of(&descriptions.channels[place].telling, root) {
            Kinded::Not { place: _ } => None,
            Kinded::Row { row: index } => asked_of_row(&descriptions.rows[index], credential, root),
        },
    }
}

fn asked_of_row(described: &Row, credential: &Opt<Text>, root: &Node) -> Option<DeskEntry> {
    match fit(described, root, credential) {
        Fitted::Not { place: _ } => None,
        Fitted::As { scope } => {
            if leaves_carried(&described.written().message.shape, root) {
                requested(described, &scope)
            } else {
                None
            }
        }
    }
}

/// What a record establishes under the descriptions in force.
pub fn establishes(descriptions: &Descriptions, arrived: &Arrived) -> Establishes {
    match channel_of(&descriptions.channels, &arrived.flow) {
        Found::NotYet => Establishes::NotAsDescribed {
            of: Reading::Channel,
            place: nowhere(),
        },
        Found::At { place } => of_frame(descriptions, &descriptions.channels[place], arrived),
    }
}

/// What a frame on a described flow establishes. The flow is asked first: the description of
/// a record's channel is what says which codec reads it, so the channel's reading is before
/// the codec's.
fn of_frame(descriptions: &Descriptions, channel: &Channel, arrived: &Arrived) -> Establishes {
    match &arrived.frame {
        Projected::Tree { root } => of_tree(descriptions, channel, arrived, root),
        Projected::NotOfItsGrammar => Establishes::NotAsDescribed {
            of: Reading::Codec,
            place: nowhere(),
        },
    }
}

#[cfg(test)]
mod offset_tests {
    //! Claims about a list paged by an offset.

    use super::{decimal, decimal_of, page_at, PagedBy, Pages};
    use crate::num::Mag;
    use crate::opt::Opt;
    use crate::text::Text;
    use crate::tree::{Member, Node};

    fn held(text: &str) -> Text {
        Text::from_bytes(text.as_bytes())
    }

    fn object(members: Vec<(&str, Node)>) -> Node {
        Node::Object {
            members: members
                .into_iter()
                .map(|(key, value)| Member {
                    key: held(key),
                    value,
                })
                .collect(),
        }
    }

    /// An exchange of a list paged by an offset: its request's query skipping `offset` items,
    /// written as a number in a list of one part, and its reply's list of `count` markets.
    fn exchange(offset: &str, count: usize) -> Node {
        object(vec![
            (
                "request",
                object(vec![(
                    "query",
                    object(vec![
                        (
                            "offset",
                            Node::Array {
                                items: vec![Node::Number {
                                    bytes: held(offset),
                                }],
                            },
                        ),
                        (
                            "closed",
                            Node::Array {
                                items: vec![Node::Text {
                                    bytes: held("false"),
                                }],
                            },
                        ),
                    ]),
                )]),
            ),
            (
                "body",
                object(vec![(
                    "markets",
                    Node::Array {
                        items: vec![Node::Null; count],
                    },
                )]),
            ),
        ])
    }

    fn pages() -> Pages {
        Pages {
            asked: vec![held("request"), held("query"), held("offset")],
            by: PagedBy::Offset {
                list: vec![held("body"), held("markets")],
            },
        }
    }

    /// A natural number has one decimal form, read and written back as itself.
    #[test]
    fn a_number_has_one_decimal_form() {
        for written in ["0", "7", "10", "1000", "18446744073709551616"] {
            let read = decimal_of(written.as_bytes(), 0, Mag::zero()).expect("a decimal");
            assert_eq!(decimal(&read), written.as_bytes());
        }
        for not in ["", "07", "1a", "-1"] {
            assert!(
                decimal_of(not.as_bytes(), 0, Mag::zero()).is_none(),
                "{not:?}"
            );
        }
    }

    /// The first page skips none; the next page asks the offset past the items a page held; and
    /// the list ends only at a page that holds none, whatever a page held short of its request.
    #[test]
    fn a_list_paged_by_an_offset_goes_on_past_the_items_each_page_held() {
        let first = page_at(3, &pages(), &exchange("0", 100), &Mag::from_u64(1)).expect("a page");
        assert!(first.first, "a page that skips none is its list's first");
        assert!(!first.ended);
        assert!(first.returned == Opt::Some { value: held("100") });
        assert!(first.asked == Opt::Some { value: held("0") });
        let short = page_at(3, &pages(), &exchange("100", 37), &Mag::from_u64(2)).expect("a page");
        assert!(!short.first);
        assert!(!short.ended, "a short page is no end");
        assert!(short.returned == Opt::Some { value: held("137") });
        assert!(
            short.selection == first.selection,
            "one selection, the offset left out"
        );
        let last = page_at(3, &pages(), &exchange("137", 0), &Mag::from_u64(3)).expect("a page");
        assert!(last.ended, "a page that holds none ends the list");
        assert!(page_at(3, &pages(), &exchange("007", 1), &Mag::from_u64(4)).is_none());
    }
}

#[cfg(test)]
mod tests {
    //! Claims about what a record establishes, and about which descriptions can be in force.

    use super::{
        establishes, in_force, Arrived, Assertion, BootClock, Channel, Descriptions, Establishes,
        Flow, Projected, Reading, Stamp, Writer,
    };
    use crate::amount::ScalarExpr;
    use crate::decimal::Exponents;
    use crate::description::{
        Additional, Binding, Code, Condition, Description, Form, Group, Key, KeyAt, Measure,
        NameSlot, NumberAt, NumberSlot, Output, Part, Presence, Shape, SideSlot, Telling, Template,
        Token, Told, ToldByKey, VenueTemplate, Written,
    };
    use crate::history::{Side, VenueEntry};
    use crate::num::{Mag, PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
    use crate::schema::Digest;
    use crate::text::Text;
    use crate::tree::{Member, Node, Segment};

    fn held(text: &str) -> Text {
        Text::from_bytes(text.as_bytes())
    }

    fn text(value: &str) -> Node {
        Node::Text { bytes: held(value) }
    }

    fn object(members: Vec<(&str, Node)>) -> Node {
        Node::Object {
            members: members
                .into_iter()
                .map(|(key, value)| Member {
                    key: held(key),
                    value,
                })
                .collect(),
        }
    }

    fn code(registry: &str, code: &str) -> Code {
        Code {
            registry: held(registry),
            code: held(code),
        }
    }

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("not zero"))
    }

    fn always(key: &str, shape: Shape) -> Part {
        Part::Of {
            key: held(key),
            presence: Presence::Always,
            shape,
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

    fn the_number(at: usize) -> NumberSlot {
        NumberSlot {
            inputs: vec![NumberAt { out: 0, at }],
            expr: ScalarExpr::Input { name: 0 },
        }
    }

    /// A level of a book, in an object whose first member is `kind_part`.
    fn level(kind_part: Part) -> Description {
        Description {
            request: Opt::None,
            message: Group {
                shape: Shape::Object {
                    members: vec![
                        kind_part,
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
                changes: Opt::None,
                sequence: Opt::None,
                by: vec![crate::description::Citation {
                    source: code("sources", "a venue's documents"),
                    version: crate::schema::Digest::from_bytes(&[7u8; 32])
                        .expect("32 bytes are a digest"),
                    span: crate::schema::ByteSpan::of(
                        crate::num::Mag::from_u64(1),
                        crate::num::Mag::from_u64(9),
                    )
                    .expect("a span"),
                }],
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

    /// The level's row as a channel that tells its kinds by `type` reaches it.
    fn typed() -> Description {
        level(always("type", Shape::Telling))
    }

    /// The level's row with no telling part: its `type` is a part the desk does not hold.
    fn untyped() -> Description {
        level(always("type", Shape::NotHeld { form: Form::Any }))
    }

    fn by_type(row: usize) -> Telling {
        Telling::ByToken {
            path: vec![Segment::Key { name: held("type") }],
            kinds: vec![Told {
                token: Token::Text {
                    bytes: held("level"),
                },
                telling: Telling::Row { row },
            }],
        }
    }

    /// A table that tells no kind.
    fn no_kinds() -> Telling {
        Telling::ByToken {
            path: vec![Segment::Key { name: held("type") }],
            kinds: Vec::new(),
        }
    }

    /// A telling by which of these keys the root holds, each leading to the first row.
    fn by_keys(keys: &[&str]) -> Telling {
        Telling::ByKey {
            path: Vec::new(),
            kinds: keys
                .iter()
                .map(|key| ToldByKey {
                    key: held(key),
                    telling: Telling::Row { row: 0 },
                })
                .collect(),
        }
    }

    fn received(name: &str) -> Flow {
        Flow::Received {
            origin: held("a venue"),
            channel: held(name),
        }
    }

    fn sent(name: &str) -> Flow {
        Flow::Sent {
            origin: held("a venue"),
            channel: held(name),
        }
    }

    fn stated(name: &str) -> Flow {
        Flow::Stated {
            channel: held(name),
        }
    }

    /// What a venue sends on one of its channels, as it is described.
    fn channel(name: &str, telling: Telling) -> Channel {
        Channel {
            flow: received(name),
            party: code("party", "a venue"),
            telling,
            answers: false,
        }
    }

    /// A record's two clock readings.
    fn clocks(wall_ns: u64, monotonic_ns: u64) -> Stamp {
        Stamp {
            wall_ns: Mag::from_u64(wall_ns),
            monotonic_ns: Mag::from_u64(monotonic_ns),
        }
    }

    /// The run that began at place 1 of a tape, on one boot of a host.
    fn the_writer() -> Writer {
        Writer {
            run: Mag::from_u64(1),
            clock: BootClock {
                host: held("a host"),
                boot: held("a boot"),
                clock: held("CLOCK_MONOTONIC_RAW"),
            },
        }
    }

    /// A record at a position, on a flow, which is no statement of the desk's own.
    fn at(position: u64, flow: Flow, frame: Projected) -> Arrived {
        Arrived::from_delivered(
            Mag::from_u64(position),
            flow,
            Opt::Some {
                value: Mag::from_u64(3),
            },
            clocks(1_700, 9),
            the_writer(),
            Opt::None,
            Opt::None,
            frame,
        )
    }

    /// The record at position 41 of the tape, received from the venue on a channel.
    fn arrived(name: &str, frame: Projected) -> Arrived {
        at(41, received(name), frame)
    }

    fn tree(members: Vec<(&str, Node)>) -> Projected {
        Projected::Tree {
            root: object(members),
        }
    }

    fn a_level() -> Vec<(&'static str, Node)> {
        vec![
            ("type", text("level")),
            ("id", text("KXBTC")),
            ("price", text("0.42")),
            ("qty", text("7")),
        ]
    }

    /// A frame of a kind the channel's table does not have.
    fn an_auction() -> Vec<(&'static str, Node)> {
        let mut frame = a_level();
        frame[0] = ("type", text("auction"));
        frame
    }

    fn is_set(channels: Vec<Channel>, rows: Vec<Description>) -> bool {
        in_force(channels, rows).is_some()
    }

    /// One channel, whose `type` tells one kind, and that kind's row.
    fn closed() -> Descriptions {
        in_force(vec![channel("levels", by_type(0))], vec![typed()])
            .expect("the descriptions are a set")
    }

    /// The one assertion a record establishes.
    fn the_one(set: &Descriptions, record: Arrived) -> Assertion {
        match establishes(set, &record) {
            Establishes::What { assertions } => {
                let mut assertions = assertions;
                assert!(assertions.len() == 1);
                assertions.remove(0)
            }
            Establishes::NotAsDescribed { .. } => panic!("the frame is as described"),
        }
    }

    fn not_as_described(set: &Descriptions, record: Arrived) -> (Reading, usize) {
        match establishes(set, &record) {
            Establishes::NotAsDescribed { of, place } => (of, place.len()),
            Establishes::What { .. } => panic!("it is not as described"),
        }
    }

    /// A frame on a described flow, of a kind its channel tells, that is as its row describes,
    /// gives what the row establishes.
    #[test]
    fn a_record_establishes_what_its_row_gives() {
        let assertion = the_one(&closed(), arrived("levels", tree(a_level())));
        assert!(matches!(
            &assertion.occurrence().written,
            crate::history::Written::Venue {
                listing,
                entry: VenueEntry::LevelNow {
                    side: Side::Buy,
                    price,
                    qty,
                    ..
                },
            } if listing.id().code() == b"KXBTC" && *price == ratio(42, 100) && *qty == ratio(7, 1)
        ));
        assert!(matches!(assertion.valid(), Opt::None));
    }

    /// An assertion is of the record that established it: it has that record's position, its
    /// flow and its stamp.
    #[test]
    fn an_assertion_is_at_its_record_s_position() {
        let assertion = the_one(&closed(), arrived("levels", tree(a_level())));
        assert!(*assertion.position() == Mag::from_u64(41));
        assert!(matches!(
            assertion.flow(),
            Flow::Received { origin, channel } if origin.is(b"a venue") && channel.is(b"levels")
        ));
        assert!(*assertion.stamp() == clocks(1_700, 9));
    }

    /// A record carries the run that wrote it, with that run's clock, and what its caller says it
    /// is called: the SHA-256 of a statement of the desk's own, and nothing for a frame of the
    /// world.
    #[test]
    fn a_record_carries_its_writer_and_what_it_is_called() {
        let of_the_world = arrived("levels", tree(a_level()));
        assert!(*of_the_world.writer() == the_writer());
        assert!(matches!(of_the_world.identity(), Opt::None));
        let of_the_desk = Arrived::from_delivered(
            Mag::from_u64(41),
            stated("instructions"),
            Opt::None,
            clocks(1_700, 9),
            the_writer(),
            Opt::Some {
                value: Digest::from_bytes(&[7u8; 32]).expect("32 bytes are a digest"),
            },
            Opt::None,
            tree(a_level()),
        );
        match of_the_desk.identity() {
            Opt::Some { value } => assert_eq!(value.bytes(), &[7u8; 32]),
            Opt::None => panic!("the caller said what it is called"),
        }
    }

    /// And it is spoken by the party its channel's description names.
    #[test]
    fn an_assertion_is_spoken_by_its_channel_s_party() {
        let assertion = the_one(&closed(), arrived("levels", tree(a_level())));
        assert_eq!(assertion.party().id().registry(), b"party");
        assert_eq!(assertion.party().id().code(), b"a venue");
    }

    /// A frame that is not as described is given as that, with the description that was being
    /// read: the codec's grammar, the channel's (no description is of the flow, or its telling
    /// has no row for the kind), or the row's. A kind the table does not have is one of these,
    /// and not a frame the desk passes over.
    #[test]
    fn a_frame_not_as_described_goes_with_the_description_that_was_read() {
        let set = closed();
        assert!(matches!(
            not_as_described(&set, arrived("levels", Projected::NotOfItsGrammar)),
            (Reading::Codec, 0)
        ));
        assert!(matches!(
            not_as_described(&set, arrived("trades", tree(a_level()))),
            (Reading::Channel, 0)
        ));
        // The flow is asked first: the channel's reading is before the codec's.
        assert!(matches!(
            not_as_described(&set, arrived("trades", Projected::NotOfItsGrammar)),
            (Reading::Channel, 0)
        ));
        assert!(matches!(
            not_as_described(&set, arrived("levels", tree(an_auction()))),
            (Reading::Channel, 1)
        ));
        let mut no_quantity = a_level();
        no_quantity.pop();
        assert!(matches!(
            not_as_described(&set, arrived("levels", tree(no_quantity))),
            (Reading::Row { index: 0 }, 1)
        ));
    }

    /// A description is of one flow. What the desk sent an origin is not what the origin sent,
    /// and neither is what a writer stated on a channel of that name.
    #[test]
    fn a_description_is_of_one_flow() {
        let set = closed();
        let as_sent = at(42, sent("levels"), tree(a_level()));
        assert!(matches!(
            not_as_described(&set, as_sent),
            (Reading::Channel, 0)
        ));
        let as_stated = at(43, stated("levels"), tree(a_level()));
        assert!(matches!(
            not_as_described(&set, as_stated),
            (Reading::Channel, 0)
        ));
        // So the two ways of one stream are two flows, each with its own description, and a
        // statement is read under the description of its channel's statements.
        let of = |flow: Flow| Channel {
            flow,
            party: code("party", "the desk"),
            telling: by_type(0),
            answers: false,
        };
        let each = in_force(
            vec![
                channel("levels", by_type(0)),
                of(sent("levels")),
                of(stated("levels")),
            ],
            vec![typed()],
        )
        .expect("the descriptions are a set");
        let as_stated = at(44, stated("levels"), tree(a_level()));
        let assertion = the_one(&each, as_stated);
        assert_eq!(assertion.party().id().code(), b"the desk");
        // And it is of the flow its record was on: the statements, not the stream of that name.
        assert!(matches!(assertion.flow(), Flow::Stated { channel } if channel.is(b"levels")));
    }

    /// Every description in force is a row.
    #[test]
    fn a_description_that_is_no_row_is_not_in_force() {
        assert!(is_set(Vec::new(), vec![typed()]));
        // An output filed under a key the message does not bind.
        let mut reads_no_binding = typed();
        reads_no_binding.outputs[0].key.first = KeyAt { out: 0, at: 7 };
        assert!(!is_set(Vec::new(), vec![reads_no_binding]));
    }

    /// One description is of a flow, and one row may serve two.
    #[test]
    fn one_description_is_of_a_flow() {
        assert!(is_set(
            vec![
                channel("levels", by_type(0)),
                channel("levels of another key", by_type(0)),
            ],
            vec![typed()]
        ));
        assert!(!is_set(
            vec![channel("levels", by_type(0)), channel("levels", by_type(0))],
            vec![typed()]
        ));
    }

    /// Every row a telling names is one of the rows.
    #[test]
    fn a_telling_names_a_row_there_is() {
        assert!(is_set(vec![channel("levels", by_type(0))], vec![typed()]));
        assert!(!is_set(vec![channel("levels", by_type(1))], vec![typed()]));
    }

    /// A table with a token twice has two readings of one frame.
    #[test]
    fn a_table_of_tokens_has_no_token_twice() {
        let level_told = || Told {
            token: Token::Text {
                bytes: held("level"),
            },
            telling: Telling::Row { row: 0 },
        };
        let twice = Telling::ByToken {
            path: vec![Segment::Key { name: held("type") }],
            kinds: vec![level_told(), level_told()],
        };
        assert!(!is_set(vec![channel("levels", twice)], vec![typed()]));
    }

    /// So has a table of keys with a key twice, whatever follows the key.
    #[test]
    fn a_table_of_keys_has_no_key_twice() {
        let keyed = |keys: &[&str]| Telling::ByKey {
            path: Vec::new(),
            kinds: keys
                .iter()
                .map(|key| ToldByKey {
                    key: held(key),
                    telling: no_kinds(),
                })
                .collect(),
        };
        assert!(is_set(
            vec![channel("levels", keyed(&["type", "error"]))],
            Vec::new()
        ));
        assert!(!is_set(
            vec![channel("levels", keyed(&["type", "type"]))],
            Vec::new()
        ));
    }

    /// A row reached by a token has the telling's part where the telling read that token.
    #[test]
    fn a_row_has_the_telling_s_part_where_the_telling_reads() {
        assert!(is_set(vec![channel("levels", by_type(0))], vec![typed()]));
        // No telling part.
        assert!(!is_set(
            vec![channel("levels", by_type(0))],
            vec![untyped()]
        ));
        // One telling part, at another key than the telling reads.
        let mut elsewhere = untyped();
        if let Shape::Object { members, .. } = &mut elsewhere.message.shape {
            members.push(always("subtype", Shape::Telling));
        }
        assert!(!is_set(
            vec![channel("levels", by_type(0))],
            vec![elsewhere]
        ));
    }

    /// And it has a telling's part nowhere else: a second one, or one in a row that every frame
    /// of its channel is of, is a part no telling read.
    #[test]
    fn a_row_has_a_telling_s_part_nowhere_else() {
        assert!(is_set(
            vec![channel("levels", Telling::Row { row: 0 })],
            vec![untyped()]
        ));
        assert!(!is_set(
            vec![channel("levels", Telling::Row { row: 0 })],
            vec![typed()]
        ));
        let mut marked_twice = typed();
        if let Shape::Object { members, .. } = &mut marked_twice.message.shape {
            members.push(always("subtype", Shape::Telling));
        }
        assert!(!is_set(
            vec![channel("levels", by_type(0))],
            vec![marked_twice]
        ));
    }

    /// A row reached by a key holds that key, always.
    #[test]
    fn a_row_told_by_a_key_holds_that_key_always() {
        assert!(is_set(
            vec![channel("levels", by_keys(&["type"]))],
            vec![untyped()]
        ));
        // Told by `type` or by `error`, and the row does not hold `error`.
        assert!(!is_set(
            vec![channel("levels", by_keys(&["type", "error"]))],
            vec![untyped()]
        ));
        // The key that told it is one its source may leave out.
        let may_leave_out = level(Part::Of {
            key: held("type"),
            presence: Presence::MayBeLeftOut,
            shape: Shape::NotHeld { form: Form::Any },
        });
        assert!(!is_set(
            vec![channel("levels", by_keys(&["type"]))],
            vec![may_leave_out]
        ));
    }

    /// And it holds no other key of the table, or two entries of the table would be of one frame.
    #[test]
    fn a_row_told_by_a_key_holds_no_other_key_of_the_table() {
        // The level's row holds `type` and `id`, always.
        assert!(!is_set(
            vec![channel("levels", by_keys(&["type", "id"]))],
            vec![untyped()]
        ));
    }
}
