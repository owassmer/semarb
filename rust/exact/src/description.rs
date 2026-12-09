//! What a kind of message is: a channel's telling, and a row's shape.
//!
//! A source's messages on a channel are described in two parts (evidence statement, section 3).
//! The channel's **telling** says how the source itself tells its kinds of message apart: by the
//! token at a path, and a table from tokens to what follows. A row's **shape** says what a
//! message of one kind is, whole: every part of the frame is in the shape, as a part the desk
//! reads (a binding), a part that tells the kind, or a part the row says the desk does not hold.
//!
//! These types are a description as it is written: plain data, which anyone may put together.
//! Nothing here is a name, and nothing outside this crate can make one. A description writes a
//! name as two runs of bytes (`Code`), and the kernel makes the name where it builds an entry.
//!
//! What the types cannot say is as much the point as what they can:
//!
//! - **A telling leads to one row.** It is a table and not a list of conditions, so no two rows
//!   are of one frame and there is no frame of which it cannot be told. A source tells its kinds
//!   apart by a token at a path, by which of several keys an object holds, or by the
//!   publisher's HTTP response table.
//! - **A kind outside the table is of no row.** The source has sent a kind of message the
//!   description does not have, and the frame is not as described. There is no kind the desk
//!   passes over: what a message it did not read would have established is not known, whatever
//!   its source tells a client it may ignore.
//! - **A shape is of the whole message.** An object's shape lists its members, and a frame
//!   holding a key the shape lacks is not the message described. The one exception is the
//!   source's own: where its protocol says it may add keys and that a client does not read a key
//!   it does not know, the shape says so with the passage that states it
//!   (`Additional::Unread`), and such a key is then no part of the message.
//! - **A part the desk does not hold still has its form.** Where the row says such a part is
//!   text, a numeral or a flag, a frame in which it is anything else is not the message
//!   described, and nothing of it is bound. So a description made from a source's schema alone,
//!   with no meaning written yet, is held to the frame in every part, and gives no number a
//!   measure that nobody stated.
//! - **A member is there, or its source may leave it out, or write null for it**, as the row
//!   says its source does (`Presence`). A list whose absence means it has no elements is its own
//!   kind of member (`Part::ListOrNone`), said of nothing but a list and only with the passage
//!   that states it, since it reads a part that is not there as a statement.
//! - **A binding gives a value of one type**, and says what token is of it. A token may be read
//!   as more than one binding: a result's token is its label, and by a table its basis.
//! - **A token its source writes where it has nothing to say is not said.** A zero that means
//!   "unspecified", an empty string for an identifier not yet given: the shape lists those
//!   tokens with the passage that says what they mean (`Unsaid`), and none is read as a value.
//! - **An object whose keys are data is a map** (`Shape::Map`): each member is a group of its
//!   own, its key read as a binding. That keys are data is the message's structure, so it is
//!   said here and not arranged for in a codec.
//!
//! ## Groups, and places
//!
//! What is bound once is a **group**: the root's, or one for each element of a list. A binding
//! has no number. It is known by its **place**: which one it is among the bindings of its type
//! in its group, in the order the shape lists them (an object's members in the shape's order, a
//! token's readings in theirs, a tuple's parts in theirs; a list is one place among its group's
//! lists, and what is within it is its own group's). A place is read from a group or from one
//! around it: `out` is how many groups outward, and `at` is which one of its type there.
//!
//! The type of a place is the type of what it gives (`NumberAt`, `SideAt`, ...), so what reads
//! a place cannot be given a value of another type. That a place is one its group has is what
//! compiling a description establishes.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::decimal::Exponents;
use crate::history::{BookExtent, FixBasis, Side};
use crate::instant::{Offset, Precision};
use crate::num::{Mag, PosQ, Q};
use crate::opt::Opt;
use crate::schema::{ByteSpan, Digest};
use crate::text::Text;
use crate::tree::Segment;

/// A code in a registry, as a description writes one.
#[derive(Clone, PartialEq, Eq)]
pub struct Code {
    pub registry: Text,
    pub code: Text,
}

/// A passage of a version of a source, as a description cites one.
#[derive(Clone)]
pub struct Citation {
    pub source: Code,
    pub version: Digest,
    pub span: ByteSpan,
}

macro_rules! places {
    ($( $(#[$about:meta])* $name:ident; )+) => {
        $(
            $(#[$about])*
            #[derive(Clone, Copy)]
            pub struct $name {
                pub out: usize,
                pub at: usize,
            }
        )+
    };
}

places! {
    /// The place of a binding that gives a code in a registry.
    KeyAt;
    /// The place of a binding that gives a number.
    NumberAt;
    /// The place of a binding that gives a natural number.
    CountAt;
    /// The place of a binding that gives text.
    TextAt;
    /// The place of a binding that gives a flag.
    FlagAt;
    /// The place of a binding that gives a side.
    SideAt;
    /// The place of a binding that gives the basis of a fix.
    BasisAt;
    /// The place of a binding that gives the direction of an offset.
    DirectionAt;
    /// The place of a binding that gives a digest.
    DigestAt;
    /// The place of an instant among those made in a group.
    InstantAt;
}

/// A token as a table names it: text by its bytes, a number by its value, a flag, or null.
pub enum Token {
    Text { bytes: Text },
    Number { value: Q },
    Flag { value: bool },
    Null,
}

/// How a channel's kinds of message are told apart.
pub enum Telling {
    /// Every frame that reaches here is of this row's kind.
    Row { row: usize },
    /// By the token at a path from the frame's root.
    ByToken {
        path: Vec<Segment>,
        kinds: Vec<Told>,
    },
    /// By the HTTP response code, with OpenAPI's exact, class, then default precedence.
    ByStatus {
        path: Vec<Segment>,
        kinds: Vec<ToldByStatus>,
    },
    /// By which one of these keys the object at a path holds. The object holds exactly one of
    /// them, once.
    ByKey {
        path: Vec<Segment>,
        kinds: Vec<ToldByKey>,
    },
}

/// One entry of a telling's table: a token, and what follows for a frame that has it.
pub struct Told {
    pub token: Token,
    pub telling: Telling,
}

/// One status or class, or the default for every remaining valid HTTP status.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum HttpStatus {
    Code { code: u16 },
    Class { digit: u16 },
    Default,
}

impl HttpStatus {
    pub(crate) fn is_valid(&self) -> bool {
        match self {
            HttpStatus::Code { code } => *code >= 100 && *code <= 599,
            HttpStatus::Class { digit } => *digit >= 1 && *digit <= 5,
            HttpStatus::Default => true,
        }
    }
}

/// A published response selector. Its response may be in a media type the desk cannot read.
pub struct ToldByStatus {
    pub status: HttpStatus,
    pub row: Opt<usize>,
}

/// One entry of a telling by key: a key, and what follows for a frame whose object holds it.
pub struct ToldByKey {
    pub key: Text,
    pub telling: Telling,
}

/// Tokens a source writes where it has nothing to say, by the passage that says what they mean.
pub struct Unsaid {
    pub tokens: Vec<Token>,
    pub by: Citation,
}

/// How a source writes a member of an object.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Presence {
    /// The key, once, with the part.
    Always,
    /// The key once with the part, or no such key.
    MayBeLeftOut,
    /// The key once, with the part or with null.
    MayBeNull,
    /// Any of those.
    MayBeLeftOutOrNull,
}

/// What an object may hold beside the members its shape lists.
pub enum Additional {
    /// Nothing: a key the shape lacks is not of the message described.
    Absent,
    /// Keys its source's protocol lets it add, which by that protocol a client does not read.
    /// `by` is the passage of the source that states it.
    Unread { by: Citation },
}

/// What is bound once: the shape that binds it, and the instants made of what it binds.
pub struct Group {
    pub shape: Shape,
    pub instants: Vec<Instant>,
}

/// The description of one kind of message, as it is written: a proposal, which anyone may put
/// together. `row::compile` is what makes one a row.
pub struct Description {
    /// The message, whole: its shape, and the instants made of what the shape binds.
    pub message: Group,
    /// What a message of this kind establishes.
    pub outputs: Vec<Output>,
    /// What a message of this kind asks of its origin, where the desk sends it: one step of one
    /// protocol. A message the desk receives asks nothing of it.
    pub request: Opt<Request>,
}

/// What a frame the desk sends asks of its origin: one step of one protocol, as the origin's
/// documents name them; on the interest the step acts on, where it acts on one (a cancel's
/// order); for the account the origin acts for, where it acts for one (named by the credential
/// the frame goes under); on a listing and a side, where the frame names them; with the step's
/// named numbers; and with the terms the step asks the interest to have, typed as a listing's
/// parameters are (how long an order lives, whether it may only reduce a position). Every place
/// it reads is of the root group: a frame asks one step.
pub struct Request {
    pub protocol: Code,
    pub step: Code,
    /// Whether the origin requires the frame to be authenticated, by the operation's own
    /// security requirement. A frame of such a request sent under no credential asks nothing:
    /// the origin answers it for no one.
    pub authenticated: bool,
    pub interest: Opt<NameSlot>,
    pub account: Opt<NameSlot>,
    pub listing: Opt<NameSlot>,
    pub side: Opt<SideSlot>,
    pub fields: Vec<NamedSlot>,
    pub terms: Vec<ParamSlot>,
}

// What a message establishes.
//
// An output is given once for each group of its scope: the root's, or each element's of a list
// (or each member's of a map) reached from the root by a chain of lists. Its places are read
// from that group, `out` counting outward from it. It is given at a group where its condition
// holds and every binding its key, its names and its slots that are not optional read is said.
// That need is not written a second time as a condition: it is what the output reads.

/// A place of any type, for asking whether its binding was said.
#[derive(Clone, Copy)]
pub enum Place {
    Key { at: KeyAt },
    Number { at: NumberAt },
    Count { at: CountAt },
    Text { at: TextAt },
    Flag { at: FlagAt },
    Side { at: SideAt },
    Basis { at: BasisAt },
    Direction { at: DirectionAt },
    Digest { at: DigestAt },
    Instant { at: InstantAt },
}

/// When an output is given, beside what it needs being said. A test of what a binding gives
/// is false where the binding is not said.
pub enum Condition {
    Always,
    Said {
        place: Place,
    },
    NotSaid {
        place: Place,
    },
    IsSide {
        side: SideAt,
        is: Side,
    },
    IsFlag {
        flag: FlagAt,
        is: bool,
    },
    IsBasis {
        basis: BasisAt,
        is: FixBasis,
    },
    IsDirection {
        direction: DirectionAt,
        is: Direction,
    },
    IsCount {
        count: CountAt,
        is: Mag,
    },
    /// The number binding reads exactly zero (`is` true), or exactly a number other than zero
    /// (`is` false); neither where the number is not said. Kalshi's reply to an order taken
    /// immediate-or-cancel states its final remaining count, zero where the order filled whole.
    IsZero {
        number: NumberAt,
        is: bool,
    },
    /// The key binding gives this code, in the binding's own registry.
    IsCode {
        key: KeyAt,
        is: Text,
    },
    Both {
        left: Box<Condition>,
        right: Box<Condition>,
    },
    Either {
        left: Box<Condition>,
        right: Box<Condition>,
    },
}

/// The key an entry is filed under: its writer's identifier for it, in a registry the row
/// states, made of a key binding and the parts after it, each a key binding or a number's value
/// (each part's bytes after their length, so that no two lists of parts make one identifier);
/// and the instant and the sequence number the writer states with it, where it states them.
pub struct Key {
    pub registry: Text,
    pub first: KeyAt,
    pub more: Vec<KeyPart>,
    pub at: Opt<InstantAt>,
    pub seq: Opt<CountAt>,
}

/// A part of a key after its first: a key binding's bytes as the frame writes them, or a number's
/// value, written so that one value is one part however a frame writes it (`0.70`, `0.7000`, and
/// `1 − 0.30` read from another scale, alike).
pub enum KeyPart {
    At { key: KeyAt },
    Number { slot: NumberSlot },
}

/// What fills a name: a key binding, a code the row states, or the credential that authenticated
/// the frame's unit. The kind of thing named is the kind of the part being filled. A measure
/// names an asset, an instrument or a quantity the same way, its place read from the binding's
/// own group.
#[derive(Clone)]
pub enum NameSlot {
    At {
        key: KeyAt,
    },
    Stated {
        code: Code,
    },
    /// The public identifier of the key that authenticated the frame's unit, as the record
    /// carries it (`evidence::Arrived`), in this registry: the account an origin acts for where
    /// its frames never name one, which is the account its signing key acts for. Said where the
    /// record carries a credential.
    Credential {
        registry: Text,
    },
    /// A name made of parts, in this registry: each part's bytes after their length, so that no
    /// two lists of parts make one name, and said only where every part is said. It names an
    /// account where the key alone does not: the credential, and each selector the keeper's
    /// terms say picks a ledger under it.
    Parts {
        registry: Text,
        parts: Vec<NamePart>,
    },
}

/// One part of a name made of parts, filled as the name slot of its kind is filled: a key
/// binding, a code the row states, or the credential that authenticated the frame's unit. A part
/// is never itself made of parts.
#[derive(Clone)]
pub enum NamePart {
    At { key: KeyAt },
    Stated { code: Code },
    Credential { registry: Text },
}

/// What fills a number: an expression over number bindings. `Input { name: i }` is the binding
/// at `inputs[i]`. A constant in the expression is a pure number, and a row states no quantity
/// of its own: a number the frame does not carry is a term of something, and is read there.
pub struct NumberSlot {
    pub inputs: Vec<NumberAt>,
    pub expr: ScalarExpr<usize>,
}

pub enum SideSlot {
    At { side: SideAt },
    Stated { side: Side },
}

pub enum CountSlot {
    At { count: CountAt },
    Stated { count: Mag },
}

/// What fills a reference to another entry by its writer's code.
pub enum CodeSlot {
    At { key: KeyAt },
    Stated { code: Code },
}

/// A level of a book: a price and a quantity.
pub struct LevelSlots {
    pub price: NumberSlot,
    pub qty: NumberSlot,
}

/// How a row reads the levels of one side of a book. Either way the side is a list of levels; the
/// row reads it from a list of the frame, or from members of the output's own group where the
/// venue states a side by its best level alone.
pub enum Levels {
    /// The elements of a list of the output's group at which `when` holds, each read as a level.
    /// Their places are read from the element's group, so the output's own group is one group
    /// outward there.
    List {
        list: usize,
        when: Condition,
        each: LevelSlots,
    },
    /// At most one level, read from the output's own group: the side's best level, where `when`
    /// holds and the level rests something. Where `when` does not hold, or no contract rests at
    /// the best price, the side has no level, since no order rests on it at any price.
    One { when: Condition, level: LevelSlots },
}

/// What a leg of a trade delivered.
pub struct LegSlots {
    pub instrument: NameSlot,
    pub signed_qty: NumberSlot,
    pub price: Opt<NumberSlot>,
}

/// The legs of a trade or a fill: the elements of a list of the output's group, each a leg.
pub struct Legs {
    pub list: usize,
    pub each: LegSlots,
}

pub enum FlagSlot {
    At { flag: FlagAt },
    Stated { flag: bool },
}

/// How far a book's statement reaches on each side, as the row states it from the venue's
/// document: every level, or the venue's top levels.
pub enum ExtentSlot {
    Stated { extent: BookExtent },
}

pub enum BasisSlot {
    At { basis: BasisAt },
    Stated { basis: FixBasis },
}

/// Text a writer attached, which no law reads: a text binding, or text the row states.
pub enum TextSlot {
    At { at: TextAt },
    Stated { stated: Text },
}

/// The unit an entry carries with its number, where nothing else fixes it: the dimensions the
/// row states, an asset among them by a code or by a key binding, at a scale of one.
pub struct UnitSlot {
    pub numerator: StatedDimension,
    pub denominator: Opt<StatedDimension>,
}

/// A provision by its source and its issuer's own locator for it.
pub struct ProvisionSlot {
    pub source: NameSlot,
    pub locator: TextSlot,
}

/// Where a posting lands.
pub enum TargetSlot {
    Balance,
    Encumbrance { purpose: ProvisionSlot },
}

/// A version of a source: the source's name, and the digest of the version's bytes.
pub struct VersionSlot {
    pub source: NameSlot,
    pub digest: DigestAt,
}

/// One named number of a step: the quantity it is, and what it holds. A step's fields are a
/// list of these, and the entry holds those of them that are said.
pub struct NamedSlot {
    pub quantity: NameSlot,
    pub value: NumberSlot,
}

/// What a parameter of an agreement holds, as a slot.
pub enum ValueSlot {
    Number { value: NumberSlot },
    Instant { at: InstantAt },
    Asset { asset: NameSlot },
    Quantity { quantity: NameSlot },
    Flag { flag: FlagSlot },
    Agreement { agreement: NameSlot },
    Source { source: NameSlot },
    Inline { source: NameSlot, text: TextSlot },
}

/// One parameter of an agreement: the quantity it is, and what it holds. An entry's parameters
/// are a list of these, and the entry holds those of them that are said.
pub struct ParamSlot {
    pub quantity: NameSlot,
    pub value: ValueSlot,
}

// The templates. Each is generated from its table in `table.rs`, one variant a line. A legs
// part that the row does not fill, or that the message does not say, is not said: that is not
// an entry of no legs.
venue_entries!(template_of);
report_entries!(template_of);
exercise_entries!(template_of);
keeper_entries!(template_of);
issuer_entries!(template_of);
parties_entries!(template_of);

/// A mechanism and an entry of its kind, as slots: `history::Written`'s. The rail's entry and
/// the entries that hold an agreement's parameters are not here yet.
#[allow(
    clippy::large_enum_variant,
    reason = "a description is built once and read by reference"
)]
pub enum Template {
    Publisher {
        party: NameSlot,
        quantity: NameSlot,
        entry: ReportTemplate,
    },
    Power {
        agreement: NameSlot,
        provision: ProvisionSlot,
        entry: ExerciseTemplate,
    },
    Venue {
        listing: NameSlot,
        entry: VenueTemplate,
    },
    Keeper {
        account: NameSlot,
        entry: KeeperTemplate,
    },
    Issuer {
        source: NameSlot,
        entry: IssuerTemplate,
    },
    Parties {
        agreement: NameSlot,
        entry: PartiesTemplate,
    },
}

/// Where a frame states its place among its writer's deliveries on its stream: the subscription it
/// is delivered on, where the writer delivers a stream's messages by subscription (Kalshi's
/// `sid`), and its number, where the writer numbers its deliveries (Kalshi numbers each `sid`'s
/// orderbook messages from one, and states no number on its ticker). A writer that numbers its
/// deliveries consecutively makes a number skipped a delivery missed, and that is what lets a book
/// folded from changes be the venue's book (`view`'s book law); the subscription is what a
/// statement of a book is carried by, and what a delivery on it is a delivery of.
pub struct SequenceSlot {
    pub subscription: Opt<CountAt>,
    pub number: Opt<CountAt>,
}

/// How a venue states that the stream delivering an output states the later changes of what the
/// output states whole, with the passages that say so.
pub enum Changes {
    /// Each change, sent as it happens.
    Every { by: Vec<Citation> },
    /// The changes within each step of the venue's schedule, combined and sent at the step's end
    /// as the current values (Kalshi's ticker: "Changes are combined and sent on a flush scheduled
    /// every second").
    Conflated { step: Precision, by: Vec<Citation> },
}

/// One thing a message of a kind establishes.
pub struct Output {
    /// The chain of lists from the root to the group this is given once for each of: each a
    /// place among the lists of the group before it. Empty for the root.
    pub scope: Vec<usize>,
    pub condition: Condition,
    pub key: Key,
    /// The instant the entry is valid at, where the message says one.
    pub valid: Opt<InstantAt>,
    pub written: Template,
    /// Where the frame states its place among its writer's deliveries on its stream, where it does.
    pub sequence: Opt<SequenceSlot>,
    /// How the stream that delivers this output states the later changes of what it states whole,
    /// as the venue states it; none where the venue states nothing of it, so a statement of it is
    /// the book at its instant, which no stream carries past it.
    pub changes: Opt<Changes>,
    /// The passages that license what this output establishes: at least one.
    pub by: Vec<Citation>,
}

/// What a part the desk does not hold is, so far as its row says.
pub enum Form {
    /// Any node: an object, an array or a token.
    Any,
    /// A text token.
    Text,
    /// A decimal numeral, as its source writes numbers.
    Numeral {
        written: Written,
        exponents: Exponents,
    },
    /// A flag.
    Flag,
}

/// What a kind of message is, at one node of its frame.
pub enum Shape {
    /// An object of these members, and of what else its source's protocol provides for.
    Object {
        members: Vec<Part>,
        additional: Additional,
    },
    /// An array, each element a group of its own.
    List { element: Box<Group> },
    /// An array of exactly these, in order.
    Tuple { parts: Vec<Shape> },
    /// A token, read as a binding, and as each further binding the row reads it as; and the
    /// tokens its source writes here where it has nothing to say.
    Token {
        read: Binding,
        also: Vec<Binding>,
        unsaid: Opt<Unsaid>,
    },
    /// An object whose keys are data: each member a group of its own, in which its key is read
    /// as this binding (the first of its type there) and what it holds is of the element's shape.
    Map { key: Binding, element: Box<Group> },
    /// The token the channel's telling read.
    Telling,
    /// A part the row says the desk does not hold. The frame's node is of the form the row
    /// says, and nothing of it is bound.
    NotHeld { form: Form },
}

/// One of the act's own coordinates, which the desk does not write into its frame: its frame
/// leaves the place out, and someone else fills it in the unit that is sent.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Coordinate {
    /// The place on the tape of the unit's first sent part, which framing writes in the unit it
    /// reads back. A natural numeral there.
    Record,
    /// The instruction's identity, the SHA-256 of its bytes, in the protocol's form of a key,
    /// which the custodian writes as it encodes the unit: an instruction cannot hold the digest
    /// of its own bytes.
    Identity { form: KeyForm },
    /// A token made under the act's credential, which the signer writes. On the tape it stands
    /// as wire's marker, which framing reads into the record's credential and leaves out of the
    /// tree: so no tree holds it.
    Credential,
    /// The act's number among the commands its connection carries, counted from 1 on each
    /// connection, which the custodian writes as it encodes the unit: the venue answers a command
    /// under the number it was sent with. A natural numeral there.
    Sequence,
    /// The instant the unit departs, by the sending host's clock, in the protocol's form of a
    /// timestamp, which the custodian writes as it sends the unit: an NTP client's transmit
    /// timestamp, which its server copies into its reply so the reply can be matched to the
    /// request it answers (RFC 4330 section 5). A natural numeral there.
    Departure { form: InstantForm },
}

/// How a protocol writes an instant: the form a timestamp takes there.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum InstantForm {
    /// NTP's 64-bit timestamp (RFC 5905 section 6): the seconds since 0h 1 January 1900 UTC in
    /// its high 32 bits and their fraction in its low 32 bits, as one unsigned integer.
    Ntp64,
}

/// How a protocol writes a key: the form a digest takes there.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum KeyForm {
    /// 64 lowercase hexadecimal digits, each byte as two, the high one first.
    LowerHex,
}

/// One member of an object's shape.
pub enum Part {
    /// A key, how its source writes it, and its shape.
    Of {
        key: Text,
        presence: Presence,
        shape: Shape,
    },
    /// A key holding a list, which its source leaves out where the list has no elements. `by` is
    /// the passage of the source that states it.
    ListOrNone {
        key: Text,
        element: Group,
        by: Citation,
    },
    /// A key that carries one of the act's coordinates, in the root group of what the desk
    /// sends. The act the desk instructs leaves it out; the unit read back holds the record and
    /// the identity there, each bound where it is held (a count, a digest); and no tree holds a
    /// credential's token.
    Carries { key: Text, coordinate: Coordinate },
}

impl Part {
    pub fn key(&self) -> &Text {
        match self {
            Part::Of {
                key,
                presence: _,
                shape: _,
            } => key,
            Part::ListOrNone {
                key,
                element: _,
                by: _,
            } => key,
            Part::Carries { key, coordinate: _ } => key,
        }
    }
}

/// How a source writes a number or a key: as a number token, as text, or as either.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Written {
    Number,
    Text,
    Either,
}

/// The direction of an offset from universal time.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Direction {
    Universal,
    Ahead,
    Behind,
}

/// One entry of a choice's table: a token, and what the table gives for it.
pub struct Choice<S> {
    pub token: Token,
    pub symbol: S,
}

/// A dimension a row states: `Schema.lean`'s `BaseDimension`, with an asset as a row says one:
/// one it names, or the one a key binding names, so that a frame that names its own currency is
/// read in it.
#[derive(Clone)]
pub enum StatedDimension {
    Asset { asset: NameSlot },
    Nanoseconds,
    Ratio,
    Probability,
    Count,
}

/// What a number binding's number is in (evidence statement, section 3.5): what the field is,
/// by its source's own document. A dimension is said once, by what fixes it, so a row names an
/// asset only where nothing else does.
///
/// A slot of an entry takes a dimension too, which is what that part of the entry is
/// (`table.rs`). Compiling a row holds each slot's expression, over the measures of the
/// bindings it reads, to the dimension its slot takes. So a row that wires a quantity into a
/// price, one currency's amount into another's posting, or one term's number into another
/// term, is not a row.
#[derive(Clone)]
pub enum Measure {
    /// A price of the subject of the entry it fills, in what the subject's terms make a price.
    SubjectPrice,
    /// A quantity of that subject.
    SubjectQuantity,
    /// The quantity of a name, of that subject, in what the subject's terms make it: a field
    /// of a protocol's step, a parameter, a quantity its venue states of its own logs. The
    /// name is one the row states, or the one a key of the frame gives.
    SubjectNamed { quantity: NameSlot },
    /// A price of an instrument the row names beside it, as a leg's is.
    PriceOf { instrument: NameSlot },
    /// A unit the row states, over another or over nothing.
    Stated {
        numerator: StatedDimension,
        denominator: Opt<StatedDimension>,
    },
}

/// A kind of binding: what token is of it, and what it gives.
pub enum Binding {
    /// A writer's code for a thing: the token's bytes, in this registry. What kind of thing it
    /// names is said by what it fills.
    Key { registry: Text, written: Written },
    /// A decimal numeral: its value times the scale, in the measure the row names.
    Number {
        written: Written,
        exponents: Exponents,
        scale: PosQ,
        measure: Measure,
        /// Whether the publisher uses the same text field for values that have no numeric form.
        unbound_text: bool,
    },
    /// A decimal numeral whose value is a natural number.
    Count {
        written: Written,
        exponents: Exponents,
    },
    /// A text token's bytes, which no law reads.
    Text,
    /// A flag.
    Flag,
    /// A text token of 32 bytes.
    Digest,
    /// A token in a closed table, which gives a code in this registry.
    KeyOf {
        registry: Text,
        table: Vec<Choice<Text>>,
    },
    /// A token in a closed table, which gives a natural number.
    CountOf { table: Vec<Choice<Mag>> },
    /// A token in a closed table, which gives a flag.
    FlagOf { table: Vec<Choice<bool>> },
    /// A token in a closed table, which gives a side.
    SideOf { table: Vec<Choice<Side>> },
    /// A token in a closed table, which gives the basis of a fix.
    BasisOf { table: Vec<Choice<FixBasis>> },
    /// A token in a closed table, which gives the direction of an offset.
    DirectionOf { table: Vec<Choice<Direction>> },
}

/// How far what a source wrote is from universal time.
#[derive(Clone)]
pub enum OffsetFrom {
    /// As the row states: universal time, or a fixed offset.
    Stated { offset: Offset },
    /// As the message gives: a direction, and hours and minutes, which are read where the
    /// direction is ahead or behind.
    Message {
        direction: DirectionAt,
        hours: CountAt,
        minutes: CountAt,
    },
}

/// What an instant is made of.
#[derive(Clone)]
pub enum Made {
    /// A count of steps from the Unix epoch.
    Count { count: NumberAt, step: Precision },
    /// A date of the proleptic Gregorian calendar: the first instant of that day.
    Date {
        year: CountAt,
        month: CountAt,
        day: CountAt,
        offset: OffsetFrom,
    },
    /// A date and a time of day.
    DateTime {
        year: CountAt,
        month: CountAt,
        day: CountAt,
        hour: CountAt,
        minute: CountAt,
        second: NumberAt,
        offset: OffsetFrom,
    },
}

/// An instant a group's bindings make: a reading of a clock at a precision.
#[derive(Clone)]
pub struct Instant {
    pub clock: Code,
    pub precision: Precision,
    pub made: Made,
}
