//! The one question: is this frame the message its description says it is?
//!
//! It is asked once, here, and it has two answers (evidence statement, sections 0 and 4.1).
//!
//! - **It is.** Then every part of the frame is bound: a value for each binding of the row's
//!   shape, or that its source did not say it; each instant the row makes of them; and for each
//!   list one such set for each element. What the record establishes is a total function of
//!   this, with no case for a part that could not be read, because there is none.
//! - **It is not.** Then nothing of the frame is read.
//!
//! That a frame is not as described is not a state of the source's message. The frame's bytes
//! are in the desk's hands, and what they say is not uncertain in the world. It is the desk's
//! description of the source, its row or its codec, failing to describe what the source sent,
//! or the source having left its protocol: a defect of the desk's construction, to be repaired.
//! So it is not a value among the bound values, nothing downstream has a case for it, and this
//! module keeps no account of the ways a frame can fail to be a message.
//!
//! With the second answer goes a **place**: a path from the frame's root to a part where the
//! frame and its description part company. It is for whoever repairs the description, who has
//! the frame, the shape and that path, and so has the reason. Nothing reads it, and where a
//! frame parts from its description in several places nothing is claimed of which one is given.
//! Where what parts company is an instant (its parts are said and are no instant), the place is
//! the root.
//!
//! What it is for a node to be as a shape describes:
//!
//! - an **object**: the node is an object; it holds each member's key once, or not at all where
//!   the member's presence allows, and what it holds there is as the member's shape describes;
//!   and it holds no other key, unless the shape says its source's protocol provides for keys a
//!   client does not read;
//! - a **list**: the node is an array, each element as the list's group describes;
//! - a **tuple**: the node is an array of that many elements, each as its own shape describes;
//! - a **token**: the node is a token of each binding it is read as, in kind and form, or is
//!   one of the tokens its source writes there where it has nothing to say;
//! - a **map**: the node is an object, and each of its members has a key the object holds once,
//!   which is of the map's key binding, and holds what the map's element describes;
//! - a **telling part**: any node;
//! - a part **not held**: a node of the form its row says, which may be any node. Nothing of it
//!   is bound.
//!
//! And a frame is as a group describes when its node is as the group's shape describes and each
//! instant of the group whose parts are all said is an instant.
//!
//! ## What is bound
//!
//! A group's bindings are bound by type (`Values`): its keys together, its numbers together,
//! and so on, each in the order the shape lists them, so the place of a binding among those of
//! its type is the place of its value. What reads the third number of a group is given a number
//! or that it was not said, and can be given nothing else.
//!
//! ## Walking by recursion
//!
//! A shape is recursive, so fitting one is: a member's shape is fitted by the function that
//! fits its object's. Where a function in such a cycle goes over a sequence, it does so by
//! calling itself on the rest (`fit_parts`, `elements_from`, `rest_made`), not with a loop.
//! Lean takes a recursive definition only where it can show each recursive call is used
//! monotonely, and it cannot see through the combinator Aeneas writes a loop as (Lean 4.36:
//! "Could not prove ... to be monotone in its recursive calls"). A loop whose body calls nothing
//! in the cycle is as good as any other.
//!
//! A place may be in a group around the one it is read from. The groups around are read from
//! copies of their values, outermost first (`within`). Aeneas does not translate a vector of
//! borrows (nightly-2026.12.06: "unsupported nested borrows").

use alloc::vec::IntoIter;
use alloc::vec::Vec;

use crate::decimal::{read, Exponents};
use crate::description::{
    Additional, Binding, Choice, Code, Coordinate, CountAt, Direction, DirectionAt, Form, Group,
    HttpStatus, Instant, KeyForm, Made, NumberAt, OffsetFrom, Part, Presence, Shape, Telling,
    Token, Told, ToldByKey, ToldByStatus, Unsaid, Written,
};
use crate::history::{FixBasis, Side};
use crate::instant::{civil, counted, Date, Offset, Time, TimeOfDay, UtcInstant};
use crate::name::{Clock, Scoped};
use crate::num::{Int, Mag, Sign, Q};
use crate::opt::Opt;
use crate::row::Row;
use crate::schema::Digest;
use crate::text::Text;
use crate::tree::{held_under, Held, Member, Node, Segment};

/// What a group's bindings give, by type, each in the order the shape lists the bindings of
/// that type; and the instants made of them, in the order the group lists those.
#[derive(Clone)]
pub struct Values {
    pub keys: Vec<Opt<Scoped>>,
    pub numbers: Vec<Opt<Q>>,
    pub counts: Vec<Opt<Mag>>,
    pub texts: Vec<Opt<Text>>,
    pub flags: Vec<Opt<bool>>,
    pub sides: Vec<Opt<Side>>,
    pub bases: Vec<Opt<FixBasis>>,
    pub directions: Vec<Opt<Direction>>,
    pub digests: Vec<Opt<Digest>>,
    pub instants: Vec<Opt<UtcInstant>>,
    /// The public identifier of the key that authenticated the unit, in the root group's values,
    /// where the record carries one: a fact of the whole unit, so of its root group. A list's or
    /// a map's group holds none.
    pub credential: Opt<Text>,
}

/// What is bound in one group: its values, and for each of its lists the group of each
/// element, or that the list is within a part its source did not say.
pub struct Scope {
    pub values: Values,
    pub lists: Vec<Opt<Vec<Scope>>>,
}

/// Whether a frame is as its row describes: bound in every part, or not, with a place where it
/// is not.
#[allow(
    clippy::large_enum_variant,
    reason = "what is bound is the usual answer and is moved once; a box would be an allocation for every frame"
)]
pub enum Fitted {
    As { scope: Scope },
    Not { place: Vec<Segment> },
}

/// Which row is of a frame; or that the channel's telling leads to no row for it, with the
/// place the telling read.
pub enum Kinded {
    Row { row: usize },
    Not { place: Vec<Segment> },
}

/// The values of a group and of the groups around it, outermost first, so that the group
/// `out` groups outward from the last is at `len - 1 - out`.
pub(crate) fn within(around: &[Values], own: &Values) -> Vec<Values> {
    let mut env: Vec<Values> = Vec::new();
    let mut i: usize = 0;
    while i < around.len() {
        env.push(around[i].clone());
        i += 1;
    }
    env.push(own.clone());
    env
}

/// The values of the group `out` groups outward from the innermost.
pub(crate) fn group_at(env: &[Values], out: usize) -> &Values {
    &env[env.len() - 1 - out]
}

// What is bound while a shape is being walked: a group's values, and its lists. A list keeps
// the instants its elements' groups make until every group around them is whole, since an
// instant may be made of what a group around it binds.

struct Walking {
    values: Values,
    lists: Vec<WalkedList>,
}

struct WalkedList {
    instants: Vec<Instant>,
    elements: Opt<Vec<Walking>>,
}

/// Whether a node is as its shape describes, so far as the shape goes: bound, or not, with the
/// place gathered from the part outward.
#[allow(
    clippy::large_enum_variant,
    reason = "what is bound is the usual answer of each step; a box would be an allocation at every node"
)]
enum Walked {
    As { walking: Walking },
    Not { place: Vec<Segment> },
}

fn nothing_bound() -> Walking {
    Walking {
        values: Values {
            keys: Vec::new(),
            numbers: Vec::new(),
            counts: Vec::new(),
            texts: Vec::new(),
            flags: Vec::new(),
            sides: Vec::new(),
            bases: Vec::new(),
            directions: Vec::new(),
            digests: Vec::new(),
            instants: Vec::new(),
            credential: Opt::None,
        },
        lists: Vec::new(),
    }
}

/// The root group before its shape is walked: nothing bound, and the unit's credential.
fn root_bound(credential: &Opt<Text>) -> Walking {
    let mut walking = nothing_bound();
    walking.values.credential = credential.clone();
    walking
}

// One more binding bound, of each type.

fn with_key(walking: Walking, value: Opt<Scoped>) -> Walking {
    let mut walking = walking;
    walking.values.keys.push(value);
    walking
}

fn with_number(walking: Walking, value: Opt<Q>) -> Walking {
    let mut walking = walking;
    walking.values.numbers.push(value);
    walking
}

fn with_count(walking: Walking, value: Opt<Mag>) -> Walking {
    let mut walking = walking;
    walking.values.counts.push(value);
    walking
}

fn with_text(walking: Walking, value: Opt<Text>) -> Walking {
    let mut walking = walking;
    walking.values.texts.push(value);
    walking
}

fn with_flag(walking: Walking, value: Opt<bool>) -> Walking {
    let mut walking = walking;
    walking.values.flags.push(value);
    walking
}

fn with_side(walking: Walking, value: Opt<Side>) -> Walking {
    let mut walking = walking;
    walking.values.sides.push(value);
    walking
}

fn with_basis(walking: Walking, value: Opt<FixBasis>) -> Walking {
    let mut walking = walking;
    walking.values.bases.push(value);
    walking
}

fn with_direction(walking: Walking, value: Opt<Direction>) -> Walking {
    let mut walking = walking;
    walking.values.directions.push(value);
    walking
}

fn with_digest(walking: Walking, value: Opt<Digest>) -> Walking {
    let mut walking = walking;
    walking.values.digests.push(value);
    walking
}

fn copied_instants(instants: &[Instant]) -> Vec<Instant> {
    let mut out: Vec<Instant> = Vec::new();
    let mut i: usize = 0;
    while i < instants.len() {
        out.push(instants[i].clone());
        i += 1;
    }
    out
}

/// One more list bound: the instants its elements' groups make, and its elements.
fn with_list(walking: Walking, element: &Group, elements: Opt<Vec<Walking>>) -> Walking {
    let mut walking = walking;
    walking.lists.push(WalkedList {
        instants: copied_instants(&element.instants),
        elements,
    });
    walking
}

// A place is gathered on the way out of the shape, from the part outward, and only where the
// answer is that the frame is not as described: a frame that is, costs no path.

/// Not as described, at this very node.
fn not_here() -> Walked {
    Walked::Not { place: Vec::new() }
}

/// A member's answer as its object's: where it is not as described, the place is under the key.
fn under_key(walked: Walked, key: &Text) -> Walked {
    match walked {
        Walked::As { walking } => Walked::As { walking },
        Walked::Not { place } => {
            let mut place = place;
            place.push(Segment::Key { name: key.clone() });
            Walked::Not { place }
        }
    }
}

/// An element's answer as its array's: where it is not as described, the place is at the
/// position.
fn at_position(walked: Walked, position: usize) -> Walked {
    match walked {
        Walked::As { walking } => Walked::As { walking },
        Walked::Not { place } => {
            let mut place = place;
            place.push(Segment::Position { position });
            Walked::Not { place }
        }
    }
}

/// A place gathered from the part outward, as the path from the root.
fn from_the_root(outward: &[Segment]) -> Vec<Segment> {
    let mut place: Vec<Segment> = Vec::new();
    let mut left: usize = outward.len();
    while left > 0 {
        left -= 1;
        place.push(outward[left].clone());
    }
    place
}

/// The bytes of a token, where it is of a kind its source is said to write this in.
fn written_bytes(written: Written, node: &Node) -> Option<&[u8]> {
    match node {
        Node::Number { bytes } => match written {
            Written::Number | Written::Either => Some(bytes.bytes()),
            Written::Text => None,
        },
        Node::Text { bytes } => match written {
            Written::Text | Written::Either => Some(bytes.bytes()),
            Written::Number => None,
        },
        Node::Flag { value: _ }
        | Node::Null
        | Node::Object { members: _ }
        | Node::Array { items: _ } => None,
    }
}

/// The value of a token that is a numeral its source writes.
fn numeral(written: Written, exponents: Exponents, node: &Node) -> Option<Q> {
    match written_bytes(written, node) {
        Some(bytes) => read(bytes, exponents),
        None => None,
    }
}

/// A rational as a natural number, where it is one.
fn natural(value: Q) -> Option<Mag> {
    match value {
        Q::Zero => Some(Mag::zero()),
        Q::Of { sign, size } => match sign {
            Sign::Neg => None,
            Sign::Pos => {
                if size.denom().is_one() {
                    Some(size.numer().as_mag().clone())
                } else {
                    None
                }
            }
        },
    }
}

/// The value of a token that is a numeral of a natural number.
fn count(written: Written, exponents: Exponents, node: &Node) -> Option<Mag> {
    match numeral(written, exponents, node) {
        Some(value) => natural(value),
        None => None,
    }
}

/// Whether a frame's token is the token a table names. A number is the one named where its
/// bytes are a numeral with no exponent of that value.
fn is_token(token: &Token, node: &Node) -> bool {
    match token {
        Token::Text { bytes } => match node {
            Node::Text { bytes: held } => held.is(bytes.bytes()),
            Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ } => false,
        },
        Token::Number { value } => match node {
            Node::Number { bytes } => match read(bytes.bytes(), Exponents::None) {
                Some(held) => held == *value,
                None => false,
            },
            Node::Text { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ } => false,
        },
        Token::Flag { value } => match node {
            Node::Flag { value: held } => *held == *value,
            Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ } => false,
        },
        Token::Null => match node {
            Node::Null => true,
            Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Object { members: _ }
            | Node::Array { items: _ } => false,
        },
    }
}

/// Which entry of a table a token is, so far: none yet, or the one at this place.
#[derive(Clone, Copy)]
enum Entry {
    NotYet,
    At { place: usize },
}

/// One more entry looked at. No token is in a table twice, so the first that is it is the one.
fn looked(entry: Entry, place: usize, is_it: bool) -> Entry {
    match entry {
        Entry::At { place: found } => Entry::At { place: found },
        Entry::NotYet => {
            if is_it {
                Entry::At { place }
            } else {
                Entry::NotYet
            }
        }
    }
}

/// Which entry of a choice's table a frame's token is.
fn chosen<S>(table: &[Choice<S>], node: &Node) -> Entry {
    let mut entry = Entry::NotYet;
    let mut i: usize = 0;
    while i < table.len() {
        let is_it = is_token(&table[i].token, node);
        entry = looked(entry, i, is_it);
        i += 1;
    }
    entry
}

fn bound(walking: Walking) -> Walked {
    Walked::As { walking }
}

/// A token read as one binding: of the binding's kind and form, and bound; or not.
fn fit_reading(kind: &Binding, node: &Node, walking: Walking) -> Walked {
    match kind {
        Binding::Key { registry, written } => match written_bytes(*written, node) {
            Some(bytes) => bound(with_key(
                walking,
                Opt::Some {
                    value: Scoped::of(registry.bytes(), bytes),
                },
            )),
            None => not_here(),
        },
        Binding::Number {
            written,
            exponents,
            scale,
            measure: _,
            unbound_text,
        } => match numeral(*written, *exponents, node) {
            Some(value) => bound(with_number(
                walking,
                Opt::Some {
                    value: value.scaled(Sign::Pos, scale),
                },
            )),
            None => {
                if *unbound_text && matches!(node, Node::Text { .. }) {
                    bound(with_number(walking, Opt::None))
                } else {
                    not_here()
                }
            }
        },
        Binding::Count { written, exponents } => match count(*written, *exponents, node) {
            Some(value) => bound(with_count(walking, Opt::Some { value })),
            None => not_here(),
        },
        Binding::Text => match node {
            Node::Text { bytes } => bound(with_text(
                walking,
                Opt::Some {
                    value: bytes.clone(),
                },
            )),
            Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ } => not_here(),
        },
        Binding::Flag => match node {
            Node::Flag { value } => bound(with_flag(walking, Opt::Some { value: *value })),
            Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ } => not_here(),
        },
        Binding::Digest => match node {
            Node::Text { bytes } => match Digest::from_bytes(bytes.bytes()) {
                Some(digest) => bound(with_digest(walking, Opt::Some { value: digest })),
                None => not_here(),
            },
            Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ } => not_here(),
        },
        Binding::KeyOf { registry, table } => match chosen(table, node) {
            Entry::At { place } => bound(with_key(
                walking,
                Opt::Some {
                    value: Scoped::of(registry.bytes(), table[place].symbol.bytes()),
                },
            )),
            Entry::NotYet => not_here(),
        },
        Binding::CountOf { table } => match chosen(table, node) {
            Entry::At { place } => bound(with_count(
                walking,
                Opt::Some {
                    value: table[place].symbol.clone(),
                },
            )),
            Entry::NotYet => not_here(),
        },
        Binding::FlagOf { table } => match chosen(table, node) {
            Entry::At { place } => bound(with_flag(
                walking,
                Opt::Some {
                    value: table[place].symbol,
                },
            )),
            Entry::NotYet => not_here(),
        },
        Binding::SideOf { table } => match chosen(table, node) {
            Entry::At { place } => bound(with_side(
                walking,
                Opt::Some {
                    value: table[place].symbol,
                },
            )),
            Entry::NotYet => not_here(),
        },
        Binding::BasisOf { table } => match chosen(table, node) {
            Entry::At { place } => bound(with_basis(
                walking,
                Opt::Some {
                    value: table[place].symbol,
                },
            )),
            Entry::NotYet => not_here(),
        },
        Binding::DirectionOf { table } => match chosen(table, node) {
            Entry::At { place } => bound(with_direction(
                walking,
                Opt::Some {
                    value: table[place].symbol,
                },
            )),
            Entry::NotYet => not_here(),
        },
    }
}

/// What was read of a token so far, and one more binding it is read as.
fn and_reading(so_far: Walked, kind: &Binding, node: &Node) -> Walked {
    match so_far {
        Walked::Not { place } => Walked::Not { place },
        Walked::As { walking } => fit_reading(kind, node, walking),
    }
}

/// A token read as each of its bindings.
fn said_token(read: &Binding, also: &[Binding], node: &Node, walking: Walking) -> Walked {
    let mut so_far = fit_reading(read, node, walking);
    let mut i: usize = 0;
    while i < also.len() {
        so_far = and_reading(so_far, &also[i], node);
        i += 1;
    }
    so_far
}

/// Whether a node is one of these tokens.
fn among(tokens: &[Token], node: &Node) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < tokens.len() {
        let is_it = is_token(&tokens[i], node);
        found = either(found, is_it);
        i += 1;
    }
    found
}

/// Whether a frame's token is one its source writes where it has nothing to say.
fn is_unsaid(sentinels: &Opt<Unsaid>, node: &Node) -> bool {
    match sentinels {
        Opt::None => false,
        Opt::Some { value } => among(&value.tokens, node),
    }
}

/// Each binding of a token bound as not said.
fn unsaid_token(read: &Binding, also: &[Binding], walking: Walking) -> Walking {
    let mut walking = unsaid_reading(read, walking);
    let mut i: usize = 0;
    while i < also.len() {
        walking = unsaid_reading(&also[i], walking);
        i += 1;
    }
    walking
}

/// A token: not said, where it is one its source writes for that; read as each of its
/// bindings otherwise.
fn fit_token(
    read: &Binding,
    also: &[Binding],
    sentinels: &Opt<Unsaid>,
    node: &Node,
    walking: Walking,
) -> Walked {
    if is_unsaid(sentinels, node) {
        bound(unsaid_token(read, also, walking))
    } else {
        said_token(read, also, node, walking)
    }
}

/// One binding bound as not said.
fn unsaid_reading(kind: &Binding, walking: Walking) -> Walking {
    match kind {
        Binding::Key {
            registry: _,
            written: _,
        }
        | Binding::KeyOf {
            registry: _,
            table: _,
        } => with_key(walking, Opt::None),
        Binding::Number {
            written: _,
            exponents: _,
            scale: _,
            measure: _,
            unbound_text: _,
        } => with_number(walking, Opt::None),
        Binding::Count {
            written: _,
            exponents: _,
        }
        | Binding::CountOf { table: _ } => with_count(walking, Opt::None),
        Binding::Text => with_text(walking, Opt::None),
        Binding::Flag | Binding::FlagOf { table: _ } => with_flag(walking, Opt::None),
        Binding::Digest => with_digest(walking, Opt::None),
        Binding::SideOf { table: _ } => with_side(walking, Opt::None),
        Binding::BasisOf { table: _ } => with_basis(walking, Opt::None),
        Binding::DirectionOf { table: _ } => with_direction(walking, Opt::None),
    }
}

/// What a shape binds where its source did not say the part: each binding in it not said, and
/// each list in it not said.
fn unsaid(shape: &Shape, walking: Walking) -> Walking {
    match shape {
        Shape::Token {
            read,
            also,
            unsaid: _,
        } => unsaid_token(read, also, walking),
        Shape::List { element } => with_list(walking, element, Opt::None),
        Shape::Map { key: _, element } => with_list(walking, element, Opt::None),
        Shape::Object {
            members,
            additional: _,
        } => unsaid_members(members, 0, walking),
        Shape::Tuple { parts } => unsaid_parts(parts, 0, walking),
        Shape::Telling | Shape::NotHeld { form: _ } => walking,
    }
}

/// The members of an object's shape from `from` on, each bound as not said.
fn unsaid_members(members: &[Part], from: usize, walking: Walking) -> Walking {
    if from < members.len() {
        unsaid_members(members, from + 1, unsaid_part(&members[from], walking))
    } else {
        walking
    }
}

/// The parts of a tuple's shape from `from` on, each bound as not said.
fn unsaid_parts(parts: &[Shape], from: usize, walking: Walking) -> Walking {
    if from < parts.len() {
        unsaid_parts(parts, from + 1, unsaid(&parts[from], walking))
    } else {
        walking
    }
}

fn unsaid_part(part: &Part, walking: Walking) -> Walking {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => unsaid(shape, walking),
        Part::ListOrNone {
            key: _,
            element,
            by: _,
        } => with_list(walking, element, Opt::None),
        Part::Carries { key: _, coordinate } => unsaid_carried(*coordinate, walking),
    }
}

/// What a key that carries one of the act's coordinates binds where its frame leaves it out: the
/// record, the sequence, the departure and the identity, each as not said. A credential's token
/// binds nothing.
fn unsaid_carried(coordinate: Coordinate, walking: Walking) -> Walking {
    match coordinate {
        Coordinate::Record | Coordinate::Sequence | Coordinate::Departure { form: _ } => {
            with_count(walking, Opt::None)
        }
        Coordinate::Identity { form: _ } => with_digest(walking, Opt::None),
        Coordinate::Credential => walking,
    }
}

/// The digest a key written in its form is.
fn keyed_digest(form: KeyForm, node: &Node) -> Option<Digest> {
    match node {
        Node::Text { bytes } => match form {
            KeyForm::LowerHex => Digest::from_lower_hex(bytes.bytes()),
        },
        Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null
        | Node::Object { members: _ }
        | Node::Array { items: _ } => None,
    }
}

/// What a key that carries one of the act's coordinates binds where its frame holds it: the
/// record, the sequence and the departure, where each is a natural numeral, as a count; the
/// identity, where it is in its key's form, as a digest. No tree holds a credential's token, so a
/// frame that holds one is not as described.
fn fit_carried(coordinate: Coordinate, value: &Node, walking: Walking) -> Walked {
    match coordinate {
        Coordinate::Record | Coordinate::Sequence | Coordinate::Departure { form: _ } => {
            match count(Written::Number, Exponents::None, value) {
                Some(record) => bound(with_count(walking, Opt::Some { value: record })),
                None => not_here(),
            }
        }
        Coordinate::Identity { form } => match keyed_digest(form, value) {
            Some(identity) => bound(with_digest(walking, Opt::Some { value: identity })),
            None => not_here(),
        },
        Coordinate::Credential => not_here(),
    }
}

/// Whether a presence lets its source leave the key out, and whether it lets it write null.
fn may_be_left_out(presence: Presence) -> bool {
    match presence {
        Presence::MayBeLeftOut | Presence::MayBeLeftOutOrNull => true,
        Presence::Always | Presence::MayBeNull => false,
    }
}

fn may_be_null(presence: Presence) -> bool {
    match presence {
        Presence::MayBeNull | Presence::MayBeLeftOutOrNull => true,
        Presence::Always | Presence::MayBeLeftOut => false,
    }
}

fn is_null(node: &Node) -> bool {
    match node {
        Node::Null => true,
        Node::Text { bytes: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Object { members: _ }
        | Node::Array { items: _ } => false,
    }
}

/// A member of the shape whose key the node does not hold.
fn fit_left_out(part: &Part, walking: Walking) -> Walked {
    match part {
        Part::Of {
            key: _,
            presence,
            shape,
        } => {
            if may_be_left_out(*presence) {
                bound(unsaid(shape, walking))
            } else {
                not_here()
            }
        }
        Part::ListOrNone {
            key: _,
            element,
            by: _,
        } => bound(with_list(walking, element, Opt::Some { value: Vec::new() })),
        Part::Carries { key: _, coordinate } => bound(unsaid_carried(*coordinate, walking)),
    }
}

/// A member of the shape whose key the node holds once, with what it holds.
fn fit_held(part: &Part, value: &Node, walking: Walking) -> Walked {
    match part {
        Part::Of {
            key: _,
            presence,
            shape,
        } => {
            if is_null(value) {
                if may_be_null(*presence) {
                    bound(unsaid(shape, walking))
                } else {
                    fit_onto(shape, value, walking)
                }
            } else {
                fit_onto(shape, value, walking)
            }
        }
        Part::ListOrNone {
            key: _,
            element,
            by: _,
        } => fit_list(element, value, walking),
        Part::Carries { key: _, coordinate } => fit_carried(*coordinate, value, walking),
    }
}

/// One member of an object's shape against the members a node holds, by how often the node
/// holds its key.
fn fit_keyed(part: &Part, held: &[Member], walking: Walking) -> Walked {
    match held_under(held, part.key().bytes()) {
        Held::Twice => not_here(),
        Held::Never => fit_left_out(part, walking),
        Held::Once { value } => fit_held(part, value, walking),
    }
}

/// What was fitted so far, and one more member of the shape.
fn and_part(so_far: Walked, part: &Part, held: &[Member]) -> Walked {
    match so_far {
        Walked::Not { place } => Walked::Not { place },
        Walked::As { walking } => under_key(fit_keyed(part, held, walking), part.key()),
    }
}

fn either(left: bool, right: bool) -> bool {
    if left {
        true
    } else {
        right
    }
}

/// Whether an object's shape has a member of this key.
fn has_key(parts: &[Part], key: &[u8]) -> bool {
    let mut found = false;
    let mut i: usize = 0;
    while i < parts.len() {
        let is_it = parts[i].key().is(key);
        found = either(found, is_it);
        i += 1;
    }
    found
}

/// What was fitted so far, and one more member of the node, which the shape has or lacks.
fn and_described(so_far: Walked, member: &Member, parts: &[Part]) -> Walked {
    match so_far {
        Walked::Not { place } => Walked::Not { place },
        Walked::As { walking } => {
            if has_key(parts, member.key.bytes()) {
                Walked::As { walking }
            } else {
                under_key(not_here(), &member.key)
            }
        }
    }
}

/// What was fitted of an object, and that the node holds no key its shape lacks.
fn and_no_other(walked: Walked, parts: &[Part], held: &[Member]) -> Walked {
    let mut so_far = walked;
    let mut j: usize = 0;
    while j < held.len() {
        so_far = and_described(so_far, &held[j], parts);
        j += 1;
    }
    so_far
}

fn fit_object(
    parts: &[Part],
    additional: &Additional,
    held: &[Member],
    walking: Walking,
) -> Walked {
    let so_far = fit_parts(parts, held, 0, Walked::As { walking });
    match additional {
        Additional::Unread { by: _ } => so_far,
        Additional::Absent => and_no_other(so_far, parts, held),
    }
}

/// The members of an object's shape from `from` on, each fitted after those before it.
fn fit_parts(parts: &[Part], held: &[Member], from: usize, so_far: Walked) -> Walked {
    if from < parts.len() {
        fit_parts(parts, held, from + 1, and_part(so_far, &parts[from], held))
    } else {
        so_far
    }
}

/// The elements of a list fitted so far, or that one is not as described.
enum Elements {
    As { groups: Vec<Walking> },
    Not { place: Vec<Segment> },
}

fn and_element(so_far: Elements, element: &Group, item: &Node, position: usize) -> Elements {
    match so_far {
        Elements::Not { place } => Elements::Not { place },
        Elements::As { groups } => {
            match at_position(fit_onto(&element.shape, item, nothing_bound()), position) {
                Walked::As { walking } => {
                    let mut groups = groups;
                    groups.push(walking);
                    Elements::As { groups }
                }
                Walked::Not { place } => Elements::Not { place },
            }
        }
    }
}

/// The elements of a list from `from` up to `to`, each fitted after those before it: the one
/// where there is one, and otherwise each half in turn, so how far this recurses is the logarithm
/// of how many there are, and a list may be as long as its writer makes it.
fn elements_from(
    element: &Group,
    items: &[Node],
    from: usize,
    to: usize,
    so_far: Elements,
) -> Elements {
    if from < to {
        if to - from == 1 {
            and_element(so_far, element, &items[from], from)
        } else {
            let middle = from + (to - from) / 2;
            let before = elements_from(element, items, from, middle, so_far);
            elements_from(element, items, middle, to, before)
        }
    } else {
        so_far
    }
}

fn fit_elements(element: &Group, items: &[Node], walking: Walking) -> Walked {
    match elements_from(
        element,
        items,
        0,
        items.len(),
        Elements::As { groups: Vec::new() },
    ) {
        Elements::As { groups } => bound(with_list(walking, element, Opt::Some { value: groups })),
        Elements::Not { place } => Walked::Not { place },
    }
}

/// What a key bound, and what the key holds as a shape describes.
fn and_held(so_far: Walked, shape: &Shape, value: &Node) -> Walked {
    match so_far {
        Walked::Not { place } => Walked::Not { place },
        Walked::As { walking } => fit_onto(shape, value, walking),
    }
}

/// Whether an object holds this member's key once.
fn held_once(members: &[Member], member: &Member) -> bool {
    match held_under(members, member.key.bytes()) {
        Held::Once { value: _ } => true,
        Held::Never | Held::Twice => false,
    }
}

/// One member of a map as a group of its own: its key read as the map's key binding, then what
/// it holds as the element's shape describes. A key the object holds twice is not of a map.
/// Where the member is not as described, the place is under its key.
fn fit_member(key: &Binding, element: &Group, members: &[Member], member: &Member) -> Walked {
    if held_once(members, member) {
        let written = Node::Text {
            bytes: member.key.clone(),
        };
        under_key(
            and_held(
                fit_reading(key, &written, nothing_bound()),
                &element.shape,
                &member.value,
            ),
            &member.key,
        )
    } else {
        under_key(not_here(), &member.key)
    }
}

fn and_member(
    so_far: Elements,
    key: &Binding,
    element: &Group,
    members: &[Member],
    member: &Member,
) -> Elements {
    match so_far {
        Elements::Not { place } => Elements::Not { place },
        Elements::As { groups } => match fit_member(key, element, members, member) {
            Walked::As { walking } => {
                let mut groups = groups;
                groups.push(walking);
                Elements::As { groups }
            }
            Walked::Not { place } => Elements::Not { place },
        },
    }
}

/// The members of a map from `from` up to `to`, each fitted after those before it: the one where
/// there is one, and otherwise each half in turn, so how far this recurses is the logarithm of how
/// many there are.
fn members_from(
    key: &Binding,
    element: &Group,
    members: &[Member],
    from: usize,
    to: usize,
    so_far: Elements,
) -> Elements {
    if from < to {
        if to - from == 1 {
            and_member(so_far, key, element, members, &members[from])
        } else {
            let middle = from + (to - from) / 2;
            let before = members_from(key, element, members, from, middle, so_far);
            members_from(key, element, members, middle, to, before)
        }
    } else {
        so_far
    }
}

fn fit_map(key: &Binding, element: &Group, members: &[Member], walking: Walking) -> Walked {
    match members_from(
        key,
        element,
        members,
        0,
        members.len(),
        Elements::As { groups: Vec::new() },
    ) {
        Elements::As { groups } => bound(with_list(walking, element, Opt::Some { value: groups })),
        Elements::Not { place } => Walked::Not { place },
    }
}

fn fit_list(element: &Group, node: &Node, walking: Walking) -> Walked {
    match node {
        Node::Array { items } => fit_elements(element, items, walking),
        Node::Object { members: _ }
        | Node::Text { bytes: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => not_here(),
    }
}

/// What was fitted so far, and one more part of a tuple.
fn and_position(so_far: Walked, part: &Shape, item: &Node, position: usize) -> Walked {
    match so_far {
        Walked::Not { place } => Walked::Not { place },
        Walked::As { walking } => at_position(fit_onto(part, item, walking), position),
    }
}

fn fit_tuple(parts: &[Shape], items: &[Node], walking: Walking) -> Walked {
    if items.len() == parts.len() {
        positions_from(parts, items, 0, Walked::As { walking })
    } else {
        not_here()
    }
}

/// The parts of a tuple from `from` on, each fitted to the element at its position after those
/// before it. The tuple has as many elements as parts.
fn positions_from(parts: &[Shape], items: &[Node], from: usize, so_far: Walked) -> Walked {
    if from < parts.len() {
        positions_from(
            parts,
            items,
            from + 1,
            and_position(so_far, &parts[from], &items[from], from),
        )
    } else {
        so_far
    }
}

/// Whether a node is of the form its row says a part the desk does not hold has.
fn is_of_form(form: &Form, node: &Node) -> bool {
    match form {
        Form::Any => true,
        Form::Text => match node {
            Node::Text { bytes: _ } => true,
            Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ } => false,
        },
        Form::Numeral { written, exponents } => numeral(*written, *exponents, node).is_some(),
        Form::Flag => match node {
            Node::Flag { value: _ } => true,
            Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Null
            | Node::Object { members: _ }
            | Node::Array { items: _ } => false,
        },
    }
}

/// A part the desk does not hold: of the form its row says, with nothing bound; or not.
fn fit_not_held(form: &Form, node: &Node, walking: Walking) -> Walked {
    if is_of_form(form, node) {
        Walked::As { walking }
    } else {
        not_here()
    }
}

/// What a node binds as its shape describes, after what was bound before it; or that the node
/// is not as described, with the place from the part outward.
fn fit_onto(shape: &Shape, node: &Node, walking: Walking) -> Walked {
    match shape {
        Shape::NotHeld { form } => fit_not_held(form, node, walking),
        Shape::Telling => Walked::As { walking },
        Shape::Token {
            read,
            also,
            unsaid: sentinels,
        } => fit_token(read, also, sentinels, node, walking),
        Shape::List { element } => fit_list(element, node, walking),
        Shape::Map { key, element } => match node {
            Node::Object { members } => fit_map(key, element, members, walking),
            Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => not_here(),
        },
        Shape::Object {
            members,
            additional,
        } => match node {
            Node::Object { members: held } => fit_object(members, additional, held, walking),
            Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => not_here(),
        },
        Shape::Tuple { parts } => match node {
            Node::Array { items } => fit_tuple(parts, items, walking),
            Node::Object { members: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => not_here(),
        },
    }
}

// Instants. Each is made once every group is bound, from the group's values and those of the
// groups around it.

/// What an instant's parts are: an instant, in nanoseconds; not all said; or said and no
/// instant, which makes the frame not as described.
enum Stamp {
    At { ns: Int },
    NotSaid,
    Not,
}

/// A count binding's value, where it is said.
fn said_count(env: &[Values], place: CountAt) -> Option<Mag> {
    match &group_at(env, place.out).counts[place.at] {
        Opt::Some { value } => Some(value.clone()),
        Opt::None => None,
    }
}

/// A number binding's value, where it is said.
fn said_number(env: &[Values], place: NumberAt) -> Option<Q> {
    match &group_at(env, place.out).numbers[place.at] {
        Opt::Some { value } => Some(value.clone()),
        Opt::None => None,
    }
}

/// A direction binding's value, where it is said.
fn said_direction(env: &[Values], place: DirectionAt) -> Option<Direction> {
    match &group_at(env, place.out).directions[place.at] {
        Opt::Some { value } => Some(*value),
        Opt::None => None,
    }
}

/// A date, where its three numbers are said.
fn date_of(env: &[Values], year: CountAt, month: CountAt, day: CountAt) -> Option<Date> {
    match said_count(env, year) {
        None => None,
        Some(year) => match said_count(env, month) {
            None => None,
            Some(month) => match said_count(env, day) {
                None => None,
                Some(day) => Some(Date { year, month, day }),
            },
        },
    }
}

/// A time of day, where its three numbers are said.
fn time_of(env: &[Values], hour: CountAt, minute: CountAt, second: NumberAt) -> Option<Time> {
    match said_count(env, hour) {
        None => None,
        Some(hour) => match said_count(env, minute) {
            None => None,
            Some(minute) => match said_number(env, second) {
                None => None,
                Some(second) => Some(Time::At {
                    time: TimeOfDay {
                        hour,
                        minute,
                        second,
                    },
                }),
            },
        },
    }
}

/// The hours and minutes of an offset, where both are said.
struct Size {
    hours: Mag,
    minutes: Mag,
}

fn size_of(env: &[Values], hours: CountAt, minutes: CountAt) -> Option<Size> {
    match said_count(env, hours) {
        None => None,
        Some(hours) => match said_count(env, minutes) {
            None => None,
            Some(minutes) => Some(Size { hours, minutes }),
        },
    }
}

/// An offset, where what gives it is said. Hours and minutes are read where the direction is
/// ahead or behind.
fn offset_of(env: &[Values], from: &OffsetFrom) -> Option<Offset> {
    match from {
        OffsetFrom::Stated { offset } => Some(offset.clone()),
        OffsetFrom::Message {
            direction,
            hours,
            minutes,
        } => match said_direction(env, *direction) {
            None => None,
            Some(direction) => match direction {
                Direction::Universal => Some(Offset::Universal),
                Direction::Ahead => match size_of(env, *hours, *minutes) {
                    Some(size) => Some(Offset::Ahead {
                        hours: size.hours,
                        minutes: size.minutes,
                    }),
                    None => None,
                },
                Direction::Behind => match size_of(env, *hours, *minutes) {
                    Some(size) => Some(Offset::Behind {
                        hours: size.hours,
                        minutes: size.minutes,
                    }),
                    None => None,
                },
            },
        },
    }
}

/// What a date, a time and an offset are, each said or not.
fn stamp_of(date: Option<Date>, time: Option<Time>, offset: Option<Offset>) -> Stamp {
    match date {
        None => Stamp::NotSaid,
        Some(date) => match time {
            None => Stamp::NotSaid,
            Some(time) => match offset {
                None => Stamp::NotSaid,
                Some(offset) => match civil(&date, &time, &offset) {
                    Some(ns) => Stamp::At { ns },
                    None => Stamp::Not,
                },
            },
        },
    }
}

fn stamp(made: &Made, env: &[Values]) -> Stamp {
    match made {
        Made::Count { count, step } => match said_number(env, *count) {
            None => Stamp::NotSaid,
            Some(value) => match counted(&value, step) {
                Some(ns) => Stamp::At { ns },
                None => Stamp::Not,
            },
        },
        Made::Date {
            year,
            month,
            day,
            offset,
        } => stamp_of(
            date_of(env, *year, *month, *day),
            Some(Time::StartOfDay),
            offset_of(env, offset),
        ),
        Made::DateTime {
            year,
            month,
            day,
            hour,
            minute,
            second,
            offset,
        } => stamp_of(
            date_of(env, *year, *month, *day),
            time_of(env, *hour, *minute, *second),
            offset_of(env, offset),
        ),
    }
}

/// The name a description's code is, as a clock.
fn clock_of(code: &Code) -> Clock {
    Clock::of(Scoped::of(code.registry.bytes(), code.code.bytes()))
}

/// The instants made so far in a group, or that one's parts are said and are no instant.
enum Instants {
    So { made: Vec<Opt<UtcInstant>> },
    Not,
}

// The instant a row describes is `described` here and not `instant`: a local of a module's name
// hides the module in the model (see `lib.rs`).
fn and_instant(so_far: Instants, described: &Instant, env: &[Values]) -> Instants {
    match so_far {
        Instants::Not => Instants::Not,
        Instants::So { made } => match stamp(&described.made, env) {
            Stamp::At { ns } => {
                let mut made = made;
                made.push(Opt::Some {
                    value: UtcInstant::on(
                        clock_of(&described.clock),
                        ns,
                        described.precision.clone(),
                    ),
                });
                Instants::So { made }
            }
            Stamp::NotSaid => {
                let mut made = made;
                made.push(Opt::None);
                Instants::So { made }
            }
            Stamp::Not => Instants::Not,
        },
    }
}

fn instants_of(instants: &[Instant], env: &[Values]) -> Instants {
    let mut so_far = Instants::So { made: Vec::new() };
    let mut i: usize = 0;
    while i < instants.len() {
        so_far = and_instant(so_far, &instants[i], env);
        i += 1;
    }
    so_far
}

fn with_instants(values: Values, instants: Vec<Opt<UtcInstant>>) -> Values {
    let mut values = values;
    values.instants = instants;
    values
}

/// The groups of a list made so far.
fn and_made(
    so_far: Option<Vec<Scope>>,
    element: Walking,
    instants: &[Instant],
    around: &[Values],
) -> Option<Vec<Scope>> {
    match so_far {
        None => None,
        Some(scopes) => match made(element, instants, around) {
            None => None,
            Some(scope) => {
                let mut scopes = scopes;
                scopes.push(scope);
                Some(scopes)
            }
        },
    }
}

/// A list's elements in two, in order: the first half, and the rest.
struct Halves {
    first: Vec<Walking>,
    rest: Vec<Walking>,
}

/// A list's elements in two. It calls nothing that makes a group, so it is no part of what
/// recurses, and goes over the elements once.
fn halves(elements: Vec<Walking>) -> Halves {
    let count = elements.len();
    let mut first: Vec<Walking> = Vec::new();
    let mut rest: Vec<Walking> = Vec::new();
    let mut taken: usize = 0;
    let mut left = elements.into_iter();
    while taken < count {
        if let Some(element) = left.next() {
            if taken < count / 2 {
                first.push(element);
            } else {
                rest.push(element);
            }
        }
        taken += 1;
    }
    Halves { first, rest }
}

/// The elements, each made after those before it: the one where there is one, and otherwise each
/// half in turn, so how far this recurses is the logarithm of how many there are, and a list may
/// be as long as its writer makes it.
fn elements_made(
    elements: Vec<Walking>,
    instants: &[Instant],
    around: &[Values],
    so_far: Option<Vec<Scope>>,
) -> Option<Vec<Scope>> {
    if elements.len() < 2 {
        let mut left = elements.into_iter();
        match left.next() {
            None => so_far,
            Some(element) => and_made(so_far, element, instants, around),
        }
    } else {
        let Halves { first, rest } = halves(elements);
        let before = elements_made(first, instants, around, so_far);
        elements_made(rest, instants, around, before)
    }
}

/// The lists of a group made so far.
fn and_list(
    so_far: Option<Vec<Opt<Vec<Scope>>>>,
    list: WalkedList,
    around: &[Values],
) -> Option<Vec<Opt<Vec<Scope>>>> {
    match so_far {
        None => None,
        Some(lists) => {
            let WalkedList { instants, elements } = list;
            match elements {
                Opt::None => {
                    let mut lists = lists;
                    lists.push(Opt::None);
                    Some(lists)
                }
                Opt::Some { value } => {
                    match elements_made(value, &instants, around, Some(Vec::new())) {
                        None => None,
                        Some(scopes) => {
                            let mut lists = lists;
                            lists.push(Opt::Some { value: scopes });
                            Some(lists)
                        }
                    }
                }
            }
        }
    }
}

fn lists_made(lists: Vec<WalkedList>, around: &[Values]) -> Option<Vec<Opt<Vec<Scope>>>> {
    rest_of_lists(lists.into_iter(), around, Some(Vec::new()))
}

/// The lists still to come, each made after those before it.
fn rest_of_lists(
    lists: IntoIter<WalkedList>,
    around: &[Values],
    so_far: Option<Vec<Opt<Vec<Scope>>>>,
) -> Option<Vec<Opt<Vec<Scope>>>> {
    let mut lists = lists;
    match lists.next() {
        None => so_far,
        Some(list) => rest_of_lists(lists, around, and_list(so_far, list, around)),
    }
}

/// A group with its instants made, and those of every group within it; or that some instant's
/// parts are said and are no instant.
fn made(walking: Walking, instants: &[Instant], around: &[Values]) -> Option<Scope> {
    let Walking { values, lists } = walking;
    let env = within(around, &values);
    match instants_of(instants, &env) {
        Instants::Not => None,
        Instants::So { made: own } => {
            let values = with_instants(values, own);
            let env = within(around, &values);
            match lists_made(lists, &env) {
                None => None,
                Some(lists) => Some(Scope { values, lists }),
            }
        }
    }
}

/// Whether a frame is the message a group describes: what it binds, with the unit's credential
/// bound to its root, or that it is not. The group's places are those `compile` has
/// established.
pub(crate) fn fit_group(group: &Group, root: &Node, credential: &Opt<Text>) -> Fitted {
    match fit_onto(&group.shape, root, root_bound(credential)) {
        Walked::Not { place } => Fitted::Not {
            place: from_the_root(&place),
        },
        Walked::As { walking } => {
            let around: Vec<Values> = Vec::new();
            match made(walking, &group.instants, &around) {
                Some(scope) => Fitted::As { scope },
                None => Fitted::Not { place: Vec::new() },
            }
        }
    }
}

/// Whether a frame is the message a row describes: what it binds, with the credential that
/// authenticated its unit bound to its root, or that it is not, with a place. Every place the
/// row names is one its groups have, which is what makes the reading of each a reading of
/// something that is there.
pub fn fit(described: &Row, root: &Node, credential: &Opt<Text>) -> Fitted {
    fit_group(&described.written().message, root, credential)
}

fn kind_among(kinds: &[Told], node: &Node) -> Entry {
    let mut entry = Entry::NotYet;
    let mut i: usize = 0;
    while i < kinds.len() {
        let is_it = is_token(&kinds[i].token, node);
        entry = looked(entry, i, is_it);
        i += 1;
    }
    entry
}

/// A telling that leads to no row for this frame, with the path it read.
fn untold(path: &[Segment]) -> Kinded {
    let mut place: Vec<Segment> = Vec::new();
    let mut i: usize = 0;
    while i < path.len() {
        place.push(path[i].clone());
        i += 1;
    }
    Kinded::Not { place }
}

/// The row the telling's table leads to for the token it read. A token the table does not have
/// leads to none: the source has sent a kind of message the description does not have.
fn kind_by(kinds: &[Told], path: &[Segment], node: &Node, root: &Node) -> Kinded {
    match kind_among(kinds, node) {
        Entry::At { place } => kind_of(&kinds[place].telling, root),
        Entry::NotYet => untold(path),
    }
}

/// How many of a table's keys an object holds, so far: none yet, one (the entry at this place),
/// or not exactly one.
#[derive(Clone, Copy)]
enum Keyed {
    NotYet,
    One { place: usize },
    Not,
}

/// One more of the table's keys looked for among an object's members. A key held twice is not
/// held once, and a second key held is one too many.
fn keyed(so_far: Keyed, place: usize, key: &Text, members: &[Member]) -> Keyed {
    match held_under(members, key.bytes()) {
        Held::Never => so_far,
        Held::Twice => Keyed::Not,
        Held::Once { value: _ } => match so_far {
            Keyed::NotYet => Keyed::One { place },
            Keyed::One { place: _ } | Keyed::Not => Keyed::Not,
        },
    }
}

fn key_among(kinds: &[ToldByKey], members: &[Member]) -> Keyed {
    let mut so_far = Keyed::NotYet;
    let mut i: usize = 0;
    while i < kinds.len() {
        so_far = keyed(so_far, i, &kinds[i].key, members);
        i += 1;
    }
    so_far
}

/// The row the telling's table leads to for the one of its keys the object holds.
fn kind_by_key(kinds: &[ToldByKey], path: &[Segment], node: &Node, root: &Node) -> Kinded {
    match node {
        Node::Object { members } => match key_among(kinds, members) {
            Keyed::One { place } => kind_of(&kinds[place].telling, root),
            Keyed::NotYet | Keyed::Not => untold(path),
        },
        Node::Array { items: _ }
        | Node::Text { bytes: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => untold(path),
    }
}

/// The wire gives precisely three ASCII digits with a first digit between one and five.
fn http_status(node: &Node) -> Option<u16> {
    if let Node::Number { bytes } = node {
        let digits = bytes.bytes();
        if digits.len() == 3 {
            let first = digits[0];
            let second = digits[1];
            let third = digits[2];
            if first >= b'1'
                && first <= b'5'
                && second >= b'0'
                && second <= b'9'
                && third >= b'0'
                && third <= b'9'
            {
                return Some(
                    u16::from(first - b'0') * 100
                        + u16::from(second - b'0') * 10
                        + u16::from(third - b'0'),
                );
            }
        }
    }
    None
}

fn status_priority(status: HttpStatus, code: u16) -> u8 {
    match status {
        HttpStatus::Code { code: declared } if declared == code => 3,
        HttpStatus::Class { digit } if digit == code / 100 => 2,
        HttpStatus::Default => 1,
        _ => 0,
    }
}

fn kind_by_status(kinds: &[ToldByStatus], path: &[Segment], node: &Node) -> Kinded {
    if let Some(code) = http_status(node) {
        let mut priority = 0;
        let mut at = kinds.len();
        let mut i = 0;
        while i < kinds.len() {
            let matched = status_priority(kinds[i].status, code);
            if matched > priority {
                priority = matched;
                at = i;
            }
            i += 1;
        }
        if at < kinds.len() {
            if let Opt::Some { value } = &kinds[at].row {
                return Kinded::Row { row: *value };
            }
        }
    }
    untold(path)
}

/// Which row is of the frame with this root: the row its channel's telling leads to.
pub fn kind_of(telling: &Telling, root: &Node) -> Kinded {
    match telling {
        Telling::Row { row } => Kinded::Row { row: *row },
        Telling::ByToken { path, kinds } => match root.follow(path) {
            None => untold(path),
            Some(node) => kind_by(kinds, path, node, root),
        },
        Telling::ByStatus { path, kinds } => match root.follow(path) {
            None => untold(path),
            Some(node) => kind_by_status(kinds, path, node),
        },
        Telling::ByKey { path, kinds } => match root.follow(path) {
            None => untold(path),
            Some(node) => kind_by_key(kinds, path, node, root),
        },
    }
}

#[cfg(test)]
mod tests {
    //! Claims about fitting, on frames as venues send them and names only this crate can give.

    use super::{fit_group, kind_of, Fitted, Kinded, Scope};
    use crate::decimal::Exponents;
    use crate::description::{
        Additional, Binding, Choice, Citation, Code, CountAt, Direction, DirectionAt, Form, Group,
        Instant, Made, Measure, NumberAt, OffsetFrom, Part, Presence, Shape, Telling, Token, Told,
        ToldByKey, Unsaid, Written,
    };
    use crate::history::{FixBasis, Side};
    use crate::instant::{Offset, Precision};
    use crate::name::Scoped;
    use crate::num::{Int, Mag, PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
    use crate::schema::{ByteSpan, Digest};
    use crate::text::Text;
    use crate::tree::{Member, Node, Segment};

    fn held(text: &str) -> Text {
        Text::from_bytes(text.as_bytes())
    }

    fn text(value: &str) -> Node {
        Node::Text { bytes: held(value) }
    }

    fn number(digits: &str) -> Node {
        Node::Number {
            bytes: held(digits),
        }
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

    fn array(items: Vec<Node>) -> Node {
        Node::Array { items }
    }

    fn code(registry: &str, code: &str) -> Code {
        Code {
            registry: held(registry),
            code: held(code),
        }
    }

    /// A passage of a source's documentation, as a row cites one.
    fn passage() -> Citation {
        Citation {
            source: code("sources", "a venue's API reference"),
            version: Digest::from_bytes(&[7u8; 32]).expect("32 bytes are a digest"),
            span: ByteSpan::of(Mag::from_u64(120), Mag::from_u64(310))
                .expect("the span starts before it stops"),
        }
    }

    /// A group that makes no instants.
    fn group(shape: Shape) -> Group {
        Group {
            shape,
            instants: Vec::new(),
        }
    }

    /// An object of these members and no others.
    fn of(members: Vec<Part>) -> Shape {
        Shape::Object {
            members,
            additional: Additional::Absent,
        }
    }

    fn always(key: &str, shape: Shape) -> Part {
        Part::Of {
            key: held(key),
            presence: Presence::Always,
            shape,
        }
    }

    fn may(key: &str, presence: Presence, shape: Shape) -> Part {
        Part::Of {
            key: held(key),
            presence,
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

    fn dollars_as_text(measure: Measure) -> Binding {
        Binding::Number {
            written: Written::Text,
            exponents: Exponents::None,
            scale: PosQ::one(),
            measure,
            unbound_text: false,
        }
    }

    fn count() -> Binding {
        Binding::Count {
            written: Written::Number,
            exponents: Exponents::None,
        }
    }

    /// A level of a book as Kalshi writes one: a price and a quantity, by position, as text.
    fn level() -> Group {
        group(Shape::Tuple {
            parts: vec![
                token(dollars_as_text(Measure::SubjectPrice)),
                token(dollars_as_text(Measure::SubjectQuantity)),
            ],
        })
    }

    // The places of a snapshot's bindings: its counts are `sid` then `seq`, its one key is the
    // ticker, its lists are the yes side then the no side, and a level's numbers are its price
    // then its quantity.
    const SID: usize = 0;
    const SEQ: usize = 1;
    const TICKER: usize = 0;
    const YES: usize = 0;
    const NO: usize = 1;
    const PRICE: usize = 0;
    const QUANTITY: usize = 1;

    fn snapshot_members() -> Vec<Part> {
        vec![
            always("type", Shape::Telling),
            always("sid", token(count())),
            always("seq", token(count())),
            always(
                "msg",
                of(vec![
                    always(
                        "market_ticker",
                        token(Binding::Key {
                            registry: held("kalshi market"),
                            written: Written::Text,
                        }),
                    ),
                    Part::ListOrNone {
                        key: held("yes_dollars_fp"),
                        element: level(),
                        by: passage(),
                    },
                    Part::ListOrNone {
                        key: held("no_dollars_fp"),
                        element: level(),
                        by: passage(),
                    },
                    always("clock", Shape::NotHeld { form: Form::Any }),
                ]),
            ),
        ]
    }

    /// A book snapshot as Kalshi sends one. A side with no levels is left out.
    fn snapshot_shape() -> Group {
        group(of(snapshot_members()))
    }

    /// A snapshot frame with this `sid` and these levels on its yes side.
    fn snapshot_with(sid: Node, yes: Node) -> Node {
        object(vec![
            ("type", text("orderbook_snapshot")),
            ("sid", sid),
            ("seq", number("1")),
            (
                "msg",
                object(vec![
                    ("market_ticker", text("KXBTC15M-26DEC071215-15")),
                    ("yes_dollars_fp", yes),
                    ("clock", number("123")),
                ]),
            ),
        ])
    }

    fn two_levels() -> Node {
        array(vec![
            array(vec![text("0.5300"), text("12.00")]),
            array(vec![text("0.5200"), text("3.50")]),
        ])
    }

    fn snapshot() -> Node {
        snapshot_with(number("7"), two_levels())
    }

    /// The same frame with one more member at its root.
    fn with_member(frame: Node, key: &str, value: Node) -> Node {
        match frame {
            Node::Object { members } => {
                let mut members = members;
                members.push(Member {
                    key: held(key),
                    value,
                });
                Node::Object { members }
            }
            Node::Array { .. }
            | Node::Text { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => panic!("the frame is an object"),
        }
    }

    fn said<T>(value: &Opt<T>) -> &T {
        match value {
            Opt::Some { value } => value,
            Opt::None => panic!("it is not said"),
        }
    }

    fn not_said<T>(value: &Opt<T>) -> bool {
        matches!(value, Opt::None)
    }

    /// A place, to compare with one written as its keys and positions with `/` between them,
    /// and to show a person where an assertion fails.
    struct At(Vec<Segment>);

    fn is_segment(segment: &Segment, written: &str) -> bool {
        match segment {
            Segment::Key { name } => name.is(written.as_bytes()),
            Segment::Position { position } => written.parse::<usize>() == Ok(*position),
        }
    }

    impl PartialEq<&str> for At {
        fn eq(&self, written: &&str) -> bool {
            if written.is_empty() {
                return self.0.is_empty();
            }
            let parts: Vec<&str> = written.split('/').collect();
            parts.len() == self.0.len()
                && self
                    .0
                    .iter()
                    .zip(parts)
                    .all(|(segment, part)| is_segment(segment, part))
        }
    }

    impl std::fmt::Debug for At {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            let mut shown = Ok(());
            for (i, segment) in self.0.iter().enumerate() {
                if i > 0 {
                    shown = shown.and(f.write_str("/"));
                }
                shown = shown.and(match segment {
                    Segment::Key { name } => write!(f, "{}", name.bytes().escape_ascii()),
                    Segment::Position { position } => write!(f, "{position}"),
                });
            }
            shown
        }
    }

    fn as_described(group: &Group, frame: &Node) -> Scope {
        match fit_group(group, frame, &Opt::None) {
            Fitted::As { scope } => scope,
            Fitted::Not { place } => panic!("the frame is not as described at {:?}", At(place)),
        }
    }

    /// The place given with the answer that a frame is not as described.
    fn not_as_described(group: &Group, frame: &Node) -> At {
        match fit_group(group, frame, &Opt::None) {
            Fitted::Not { place } => At(place),
            Fitted::As { .. } => panic!("the frame is as described"),
        }
    }

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("not zero"))
    }

    /// A frame that is the message described is bound in every part, each value with those of
    /// its type and in the shape's order.
    #[test]
    fn a_frame_as_described_is_bound_whole() {
        let scope = as_described(&snapshot_shape(), &snapshot());
        let ticker = Scoped::of(b"kalshi market", b"KXBTC15M-26DEC071215-15");
        assert!(*said(&scope.values.keys[TICKER]) == ticker);
        assert!(*said(&scope.values.counts[SID]) == Mag::from_u64(7));
        assert!(*said(&scope.values.counts[SEQ]) == Mag::from_u64(1));
        let yes = said(&scope.lists[YES]);
        assert!(yes.len() == 2);
        assert!(*said(&yes[0].values.numbers[PRICE]) == ratio(53, 100));
        assert!(*said(&yes[0].values.numbers[QUANTITY]) == ratio(12, 1));
        assert!(*said(&yes[1].values.numbers[PRICE]) == ratio(52, 100));
        assert!(*said(&yes[1].values.numbers[QUANTITY]) == ratio(7, 2));
        // The side its source left out has no levels, which is what leaving it out says.
        assert!(said(&scope.lists[NO]).is_empty());
        // Every binding of the root is bound, and nothing else is.
        assert!(scope.values.keys.len() == 1 && scope.values.counts.len() == 2);
        assert!(scope.values.numbers.is_empty() && scope.lists.len() == 2);
        assert!(yes[0].values.numbers.len() == 2 && yes[0].lists.is_empty());
    }

    /// A part of the frame that the row does not have is not passed over: the source has written
    /// something the description does not know.
    #[test]
    fn a_part_the_description_lacks_makes_the_frame_not_as_described() {
        let frame = with_member(snapshot(), "preliminary", Node::Flag { value: true });
        assert_eq!(not_as_described(&snapshot_shape(), &frame), "preliminary");
    }

    /// Where the source's own protocol says a client does not read a key it does not know, and
    /// the shape says so, such a key is no part of the message; every member the shape lists is
    /// held to its description as before.
    #[test]
    fn a_key_its_source_s_protocol_provides_for_is_no_part_of_the_message() {
        let provided_for = group(Shape::Object {
            members: snapshot_members(),
            additional: Additional::Unread { by: passage() },
        });
        let frame = with_member(snapshot(), "preliminary", Node::Flag { value: true });
        let scope = as_described(&provided_for, &frame);
        assert!(scope.values.counts.len() == 2 && scope.lists.len() == 2);
        // Twice, it is still not read.
        let twice = with_member(frame, "preliminary", Node::Null);
        assert!(as_described(&provided_for, &twice).values.counts.len() == 2);

        // The object within it lists its members with nothing beside them, and is held to that.
        let within = match snapshot() {
            Node::Object { members } => Node::Object {
                members: members
                    .into_iter()
                    .map(|member| {
                        if member.key.is(b"msg") {
                            Member {
                                key: member.key,
                                value: with_member(member.value, "more", Node::Null),
                            }
                        } else {
                            member
                        }
                    })
                    .collect(),
            },
            Node::Array { .. }
            | Node::Text { .. }
            | Node::Number { .. }
            | Node::Flag { .. }
            | Node::Null => panic!("the frame is an object"),
        };
        assert_eq!(not_as_described(&provided_for, &within), "msg/more");

        // A member the shape lists is still to be there, once, and of its kind.
        let no_seq = object(vec![
            ("type", text("orderbook_snapshot")),
            ("sid", number("7")),
            (
                "msg",
                object(vec![("market_ticker", text("X")), ("clock", number("1"))]),
            ),
        ]);
        assert_eq!(not_as_described(&provided_for, &no_seq), "seq");
        let sid_twice = with_member(snapshot(), "sid", number("8"));
        assert_eq!(not_as_described(&provided_for, &sid_twice), "sid");
    }

    /// A part the desk does not hold is still a part of the message: where its row says what
    /// form it has, a frame in which it has another is not the message described. Nothing of it
    /// is bound.
    #[test]
    fn a_part_the_desk_does_not_hold_is_of_the_form_its_row_says() {
        let not_held = |form: Form| Shape::NotHeld { form };
        let shape = group(of(vec![
            always("title", not_held(Form::Text)),
            always(
                "volume",
                not_held(Form::Numeral {
                    written: Written::Either,
                    exponents: Exponents::None,
                }),
            ),
            always("open", not_held(Form::Flag)),
            may("note", Presence::MayBeNull, not_held(Form::Text)),
            always("extra", not_held(Form::Any)),
        ]));
        let frame = |title: Node, volume: Node, open: Node, note: Node| {
            object(vec![
                ("title", title),
                ("volume", volume),
                ("open", open),
                ("note", note),
                ("extra", object(vec![("anything", array(vec![]))])),
            ])
        };
        let flag = || Node::Flag { value: true };
        let scope = as_described(
            &shape,
            &frame(text("Will it rain?"), text("12.5"), flag(), Node::Null),
        );
        // Nothing is bound of a part that is not held.
        assert!(scope.values.texts.is_empty() && scope.values.numbers.is_empty());
        assert!(scope.values.flags.is_empty() && scope.lists.is_empty());
        as_described(&shape, &frame(text("x"), number("-3"), flag(), text("y")));

        // Each part in another form than its row says.
        assert_eq!(
            not_as_described(&shape, &frame(number("7"), number("1"), flag(), Node::Null)),
            "title"
        );
        assert_eq!(
            not_as_described(&shape, &frame(text("x"), text("many"), flag(), Node::Null)),
            "volume"
        );
        // An exponent, from a source said to write none, is not that source's numeral.
        assert_eq!(
            not_as_described(&shape, &frame(text("x"), number("1e3"), flag(), Node::Null)),
            "volume"
        );
        assert_eq!(
            not_as_described(
                &shape,
                &frame(text("x"), number("1"), text("true"), Node::Null)
            ),
            "open"
        );
        // A null is not text, where the row does not say its source writes null for the part.
        assert_eq!(
            not_as_described(&shape, &frame(Node::Null, number("1"), flag(), Node::Null)),
            "title"
        );
    }

    #[test]
    fn a_part_its_source_always_writes_must_be_there() {
        let frame = object(vec![
            ("type", text("orderbook_snapshot")),
            ("sid", number("7")),
            (
                "msg",
                object(vec![("market_ticker", text("X")), ("clock", number("1"))]),
            ),
        ]);
        assert_eq!(not_as_described(&snapshot_shape(), &frame), "seq");
    }

    #[test]
    fn a_key_held_twice_is_not_the_message_described() {
        let frame = with_member(snapshot(), "sid", number("8"));
        assert_eq!(not_as_described(&snapshot_shape(), &frame), "sid");
    }

    /// A token that is not of its binding's kind, or not in its form, makes the frame not as
    /// described, and the place leads to it from the root.
    #[test]
    fn a_token_not_of_its_binding_makes_the_frame_not_as_described() {
        let shape = snapshot_shape();
        let with_second_level = |price: Node, quantity: Node| {
            snapshot_with(
                number("7"),
                array(vec![
                    array(vec![text("0.53"), text("1")]),
                    array(vec![price, quantity]),
                ]),
            )
        };

        // A price its source writes as text, written as a number.
        assert_eq!(
            not_as_described(&shape, &with_second_level(number("0.52"), text("3"))),
            "msg/yes_dollars_fp/1/0"
        );
        // Text that is no numeral.
        assert_eq!(
            not_as_described(&shape, &with_second_level(text("0.52"), text("3 lots"))),
            "msg/yes_dollars_fp/1/1"
        );
        // An exponent from a source said to write none.
        assert_eq!(
            not_as_described(&shape, &with_second_level(text("5e-1"), text("3"))),
            "msg/yes_dollars_fp/1/0"
        );
        // A level of three parts where two are described.
        let three = snapshot_with(
            number("7"),
            array(vec![array(vec![text("0.5"), text("1"), text("9")])]),
        );
        assert_eq!(not_as_described(&shape, &three), "msg/yes_dollars_fp/0");
        // A count that is not a natural number.
        let half = snapshot_with(number("7.5"), two_levels());
        assert_eq!(not_as_described(&shape, &half), "sid");
        let negative = snapshot_with(number("-7"), two_levels());
        assert_eq!(not_as_described(&shape, &negative), "sid");
        // A list that is not an array, and an object that is not one.
        let not_a_list = snapshot_with(number("7"), text("none"));
        assert_eq!(not_as_described(&shape, &not_a_list), "msg/yes_dollars_fp");
        assert_eq!(not_as_described(&shape, &array(vec![])), "");
    }

    /// A determination, with parts its source may leave out or write null for. Its result is
    /// read twice: as the label its source gives it, and by a table as the basis of the fix.
    fn determined_shape() -> Group {
        let basis = |token: &str, basis: FixBasis| Choice {
            token: Token::Text { bytes: held(token) },
            symbol: basis,
        };
        group(of(vec![
            always(
                "result",
                Shape::Token {
                    read: Binding::Text,
                    also: vec![Binding::BasisOf {
                        table: vec![
                            basis("yes", FixBasis::Nominal),
                            basis("no", FixBasis::Nominal),
                            basis("void", FixBasis::Fallback),
                        ],
                    }],
                    unsaid: Opt::None,
                },
            ),
            may("final", Presence::MayBeLeftOut, token(Binding::Flag)),
            may("note", Presence::MayBeLeftOutOrNull, token(Binding::Text)),
            may(
                "legs",
                Presence::MayBeNull,
                Shape::List {
                    element: Box::new(group(token(Binding::Text))),
                },
            ),
        ]))
    }

    // The places of a determination's bindings: its texts are the result's label then the note.
    const LABEL: usize = 0;
    const NOTE: usize = 1;

    /// One token is read as each binding the row reads it as.
    #[test]
    fn a_token_is_read_as_each_of_its_bindings() {
        let shape = determined_shape();
        let frame = object(vec![("result", text("void")), ("legs", Node::Null)]);
        let scope = as_described(&shape, &frame);
        assert!(said(&scope.values.texts[LABEL]).is(b"void"));
        assert!(*said(&scope.values.bases[0]) == FixBasis::Fallback);
        // A token that is of one reading and not of another is not of the part.
        let unknown = object(vec![("result", text("scalar")), ("legs", Node::Null)]);
        assert_eq!(not_as_described(&shape, &unknown), "result");
    }

    /// Not said is a value of its own: a flag its source left out is neither false nor true, and
    /// a list within a part that was not said is not a list of no elements. What is not said
    /// keeps its place, so the bindings after it keep theirs.
    #[test]
    fn what_its_source_did_not_say_is_not_said() {
        let shape = determined_shape();
        let bare = as_described(
            &shape,
            &object(vec![("result", text("yes")), ("legs", Node::Null)]),
        );
        assert!(said(&bare.values.texts[LABEL]).is(b"yes"));
        assert!(not_said(&bare.values.flags[0]));
        assert!(not_said(&bare.values.texts[NOTE]));
        assert!(not_said(&bare.lists[0]));
        assert!(bare.values.texts.len() == 2 && bare.values.flags.len() == 1);

        let full = as_described(
            &shape,
            &object(vec![
                ("result", text("no")),
                ("final", Node::Flag { value: false }),
                ("note", Node::Null),
                ("legs", array(vec![text("a"), text("b")])),
            ]),
        );
        assert!(!*said(&full.values.flags[0]));
        assert!(not_said(&full.values.texts[NOTE]));
        let legs = said(&full.lists[0]);
        assert!(legs.len() == 2 && said(&legs[1].values.texts[0]).is(b"b"));

        // What may be left out may not, for that, be null; and what may be null must be there.
        let null_flag = object(vec![
            ("result", text("yes")),
            ("final", Node::Null),
            ("legs", Node::Null),
        ]);
        assert_eq!(not_as_described(&shape, &null_flag), "final");
        let no_legs = object(vec![("result", text("yes"))]);
        assert_eq!(not_as_described(&shape, &no_legs), "legs");
    }

    /// A value the source writes that the table does not have is not passed into a default.
    #[test]
    fn a_token_outside_its_table_makes_the_frame_not_as_described() {
        let shape = group(of(vec![always(
            "taker_side",
            token(Binding::SideOf {
                table: vec![
                    Choice {
                        token: Token::Text { bytes: held("yes") },
                        symbol: Side::Buy,
                    },
                    Choice {
                        token: Token::Text { bytes: held("no") },
                        symbol: Side::Sell,
                    },
                ],
            }),
        )]));
        let sold = as_described(&shape, &object(vec![("taker_side", text("no"))]));
        assert!(*said(&sold.values.sides[0]) == Side::Sell);
        let neither = object(vec![("taker_side", text("both"))]);
        assert_eq!(not_as_described(&shape, &neither), "taker_side");
    }

    fn nanoseconds(step: u64) -> Precision {
        Precision::of(PosMag::from_u64(step).expect("a step is not zero"))
    }

    fn whole(ns: u64) -> Int {
        Int::of(Sign::Pos, Mag::from_u64(ns))
    }

    /// A trade whose time is a count of milliseconds, in a frame that also gives a date as its
    /// codec sliced it, with the offset the message states.
    fn timed_shape(second_precision: u64) -> Group {
        let field = |key: &str| always(key, token(count()));
        Group {
            shape: of(vec![
                always(
                    "ts_ms",
                    token(Binding::Number {
                        written: Written::Number,
                        exponents: Exponents::None,
                        scale: PosQ::one(),
                        measure: Measure::Stated {
                            numerator: crate::description::StatedDimension::Count,
                            denominator: Opt::None,
                        },
                        unbound_text: false,
                    }),
                ),
                may(
                    "sent",
                    Presence::MayBeLeftOut,
                    of(vec![
                        field("year"),
                        field("month"),
                        field("day"),
                        field("hour"),
                        field("minute"),
                        always(
                            "second",
                            token(Binding::Number {
                                written: Written::Either,
                                exponents: Exponents::None,
                                scale: PosQ::one(),
                                measure: Measure::Stated {
                                    numerator: crate::description::StatedDimension::Ratio,
                                    denominator: Opt::None,
                                },
                                unbound_text: false,
                            }),
                        ),
                        always(
                            "direction",
                            token(Binding::DirectionOf {
                                table: vec![
                                    Choice {
                                        token: Token::Text { bytes: held("Z") },
                                        symbol: Direction::Universal,
                                    },
                                    Choice {
                                        token: Token::Text { bytes: held("+") },
                                        symbol: Direction::Ahead,
                                    },
                                    Choice {
                                        token: Token::Text { bytes: held("-") },
                                        symbol: Direction::Behind,
                                    },
                                ],
                            }),
                        ),
                        may("offset_hours", Presence::MayBeLeftOut, token(count())),
                        may("offset_minutes", Presence::MayBeLeftOut, token(count())),
                    ]),
                ),
            ]),
            instants: vec![
                Instant {
                    clock: code("clock", "a venue's matching engine"),
                    precision: nanoseconds(1_000_000),
                    made: Made::Count {
                        count: NumberAt { out: 0, at: 0 },
                        step: nanoseconds(1_000_000),
                    },
                },
                Instant {
                    clock: code("clock", "a venue's gateway"),
                    precision: nanoseconds(second_precision),
                    made: Made::DateTime {
                        year: CountAt { out: 0, at: 0 },
                        month: CountAt { out: 0, at: 1 },
                        day: CountAt { out: 0, at: 2 },
                        hour: CountAt { out: 0, at: 3 },
                        minute: CountAt { out: 0, at: 4 },
                        second: NumberAt { out: 0, at: 1 },
                        offset: OffsetFrom::Message {
                            direction: DirectionAt { out: 0, at: 0 },
                            hours: CountAt { out: 0, at: 5 },
                            minutes: CountAt { out: 0, at: 6 },
                        },
                    },
                },
            ],
        }
    }

    fn sent(second: &str, direction: &str, offset: Option<(&str, &str)>) -> Node {
        let mut members = vec![
            ("year", number("2026")),
            ("month", number("12")),
            ("day", number("07")),
            ("hour", number("16")),
            ("minute", number("32")),
            ("second", number(second)),
            ("direction", text(direction)),
        ];
        if let Some((hours, minutes)) = offset {
            members.push(("offset_hours", number(hours)));
            members.push(("offset_minutes", number(minutes)));
        }
        object(members)
    }

    /// 2026-12-07T16:32:03Z, in seconds from the epoch.
    const AT_1632_03: u64 = 1_796_661_123;

    /// An instant is made of what its group binds, by the calendar's arithmetic, and is bound
    /// with the group's other values.
    #[test]
    fn an_instant_is_made_of_the_bindings_its_row_names() {
        let shape = timed_shape(1);
        let frame = object(vec![
            ("ts_ms", number("1796661123787")),
            ("sent", sent("03.787", "Z", None)),
        ]);
        let scope = as_described(&shape, &frame);
        let millis = whole(AT_1632_03 * 1_000_000_000 + 787_000_000);
        let counted = said(&scope.values.instants[0]);
        let dated = said(&scope.values.instants[1]);
        assert!(*counted.ticks_ns() == millis);
        assert!(*dated.ticks_ns() == millis);
        assert_eq!(counted.clock().id().code(), b"a venue's matching engine");
        assert_eq!(dated.clock().id().code(), b"a venue's gateway");

        // An offset the message gives is applied: 11:32:03.787 five hours behind is the same.
        let behind = object(vec![
            ("ts_ms", number("1796661123787")),
            (
                "sent",
                object(vec![
                    ("year", number("2026")),
                    ("month", number("12")),
                    ("day", number("7")),
                    ("hour", number("11")),
                    ("minute", number("32")),
                    ("second", number("3.787")),
                    ("direction", text("-")),
                    ("offset_hours", number("5")),
                    ("offset_minutes", number("0")),
                ]),
            ),
        ]);
        let scope = as_described(&shape, &behind);
        assert!(*said(&scope.values.instants[1]).ticks_ns() == millis);
    }

    /// An instant whose parts are not all said is not said. One whose parts are said and are no
    /// instant makes the frame not as described.
    #[test]
    fn parts_that_are_no_instant_make_the_frame_not_as_described() {
        let shape = timed_shape(1);
        // The date-time its source left out: the instant made of it is not said, and the other
        // is.
        let bare = as_described(&shape, &object(vec![("ts_ms", number("5"))]));
        assert!(*said(&bare.values.instants[0]).ticks_ns() == whole(5_000_000));
        assert!(not_said(&bare.values.instants[1]));

        // A direction ahead with no hours said: not said. Universal reads no hours.
        let ahead_of_nothing = object(vec![
            ("ts_ms", number("5")),
            ("sent", sent("03", "+", None)),
        ]);
        assert!(not_said(
            &as_described(&shape, &ahead_of_nothing).values.instants[1]
        ));

        // A thirteenth month, a second of sixty, a count of half a millisecond's thousandth.
        let with_sent = |sent: Node| object(vec![("ts_ms", number("5")), ("sent", sent)]);
        let thirteenth = object(vec![
            ("year", number("2026")),
            ("month", number("13")),
            ("day", number("7")),
            ("hour", number("16")),
            ("minute", number("32")),
            ("second", number("3")),
            ("direction", text("Z")),
        ]);
        assert_eq!(not_as_described(&shape, &with_sent(thirteenth)), "");
        assert_eq!(
            not_as_described(&shape, &with_sent(sent("60", "Z", None))),
            ""
        );
        let too_fine = object(vec![("ts_ms", number("5.0000001"))]);
        assert_eq!(not_as_described(&shape, &too_fine), "");
        // An offset whose minutes are sixty.
        assert_eq!(
            not_as_described(&shape, &with_sent(sent("3", "+", Some(("5", "60"))))),
            ""
        );
    }

    /// An instant made within a list may be made of what a group around it binds: here each
    /// row's time of day, on the date its file states once.
    #[test]
    fn an_instant_may_be_made_of_what_a_group_around_it_binds() {
        let field = |key: &str| always(key, token(count()));
        let row = Group {
            shape: of(vec![
                field("hour"),
                field("minute"),
                always(
                    "second",
                    token(Binding::Number {
                        written: Written::Number,
                        exponents: Exponents::None,
                        scale: PosQ::one(),
                        measure: Measure::Stated {
                            numerator: crate::description::StatedDimension::Ratio,
                            denominator: Opt::None,
                        },
                        unbound_text: false,
                    }),
                ),
            ]),
            instants: vec![Instant {
                clock: code("clock", "an exchange's settlement clock"),
                precision: nanoseconds(1_000_000_000),
                made: Made::DateTime {
                    year: CountAt { out: 1, at: 0 },
                    month: CountAt { out: 1, at: 1 },
                    day: CountAt { out: 1, at: 2 },
                    hour: CountAt { out: 0, at: 0 },
                    minute: CountAt { out: 0, at: 1 },
                    second: NumberAt { out: 0, at: 0 },
                    offset: OffsetFrom::Stated {
                        offset: Offset::Universal,
                    },
                },
            }],
        };
        // The rows are listed before the day, which is bound after them: an instant is made
        // once every group is bound.
        let file = group(of(vec![
            field("year"),
            field("month"),
            always(
                "rows",
                Shape::List {
                    element: Box::new(row),
                },
            ),
            field("day"),
        ]));
        let at = |hour: &str, minute: &str, second: &str| {
            object(vec![
                ("hour", number(hour)),
                ("minute", number(minute)),
                ("second", number(second)),
            ])
        };
        let frame = object(vec![
            ("year", number("2026")),
            ("month", number("12")),
            (
                "rows",
                array(vec![at("16", "32", "3"), at("16", "32", "4")]),
            ),
            ("day", number("7")),
        ]);
        let scope = as_described(&file, &frame);
        let rows = said(&scope.lists[0]);
        assert!(*said(&rows[0].values.instants[0]).ticks_ns() == whole(AT_1632_03 * 1_000_000_000));
        assert!(
            *said(&rows[1].values.instants[0]).ticks_ns()
                == whole((AT_1632_03 + 1) * 1_000_000_000)
        );
        // A row whose time is no time of day makes the frame not as described.
        let late = object(vec![
            ("year", number("2026")),
            ("month", number("12")),
            ("rows", array(vec![at("25", "0", "0")])),
            ("day", number("7")),
        ]);
        assert_eq!(not_as_described(&file, &late), "");
    }

    fn told(token: &str, telling: Telling) -> Told {
        Told {
            token: Token::Text { bytes: held(token) },
            telling,
        }
    }

    fn key(name: &str) -> Segment {
        Segment::Key { name: held(name) }
    }

    /// A channel whose kinds are told by `type`, and under one type by the event's name.
    fn telling() -> Telling {
        Telling::ByToken {
            path: vec![key("type")],
            kinds: vec![
                told("orderbook_snapshot", Telling::Row { row: 0 }),
                told("trade", Telling::Row { row: 1 }),
                told(
                    "market_lifecycle_v2",
                    Telling::ByToken {
                        path: vec![key("msg"), key("event_type")],
                        kinds: vec![
                            told("determined", Telling::Row { row: 2 }),
                            told("settled", Telling::Row { row: 3 }),
                        ],
                    },
                ),
            ],
        }
    }

    fn row_of(frame: &Node) -> usize {
        match kind_of(&telling(), frame) {
            Kinded::Row { row } => row,
            Kinded::Not { place } => panic!("the telling leads to no row at {:?}", At(place)),
        }
    }

    /// The path the telling read where it leads to no row for a frame.
    fn untold(telling: &Telling, frame: &Node) -> At {
        match kind_of(telling, frame) {
            Kinded::Not { place } => At(place),
            Kinded::Row { row } => panic!("the frame is of row {row}"),
        }
    }

    /// One row is of a frame, by the token its source tells its kinds apart by.
    #[test]
    fn a_published_http_status_shadows_its_class_and_default() {
        use crate::description::{HttpStatus, ToldByStatus};
        let row = |status: HttpStatus, value: usize| ToldByStatus {
            status,
            row: Opt::Some { value },
        };
        let telling = Telling::ByStatus {
            path: vec![Segment::Key {
                name: held("status"),
            }],
            kinds: vec![
                row(HttpStatus::Default, 1),
                row(HttpStatus::Class { digit: 4 }, 2),
                ToldByStatus {
                    status: HttpStatus::Code { code: 404 },
                    row: Opt::None,
                },
                row(HttpStatus::Code { code: 403 }, 3),
            ],
        };
        for (code, expected) in [("100", 1), ("599", 1), ("400", 2), ("403", 3)] {
            let frame = object(vec![("status", number(code))]);
            assert!(matches!(kind_of(&telling, &frame), Kinded::Row { row } if row == expected));
        }
        for code in ["0403", "099", "404", "599.0", "600"] {
            let frame = object(vec![("status", number(code))]);
            assert!(matches!(kind_of(&telling, &frame), Kinded::Not { .. }));
        }
    }

    #[test]
    fn a_frame_is_of_the_row_its_source_s_own_telling_leads_to() {
        assert!(row_of(&snapshot()) == 0);
        assert!(row_of(&object(vec![("type", text("trade"))])) == 1);
        let lifecycle = |event: &str| {
            object(vec![
                ("type", text("market_lifecycle_v2")),
                ("msg", object(vec![("event_type", text(event))])),
            ])
        };
        assert!(row_of(&lifecycle("determined")) == 2);
        assert!(row_of(&lifecycle("settled")) == 3);
    }

    /// A frame of a kind the description does not have, or with no part that tells its kind, is
    /// of no row: it is not passed over as a frame no row is for.
    #[test]
    fn a_frame_whose_kind_the_description_lacks_is_of_no_row() {
        let telling = telling();
        assert_eq!(
            untold(&telling, &object(vec![("type", text("fill"))])),
            "type"
        );
        let event = object(vec![
            ("type", text("market_lifecycle_v2")),
            ("msg", object(vec![("event_type", text("deactivated"))])),
        ]);
        assert_eq!(untold(&telling, &event), "msg/event_type");

        assert_eq!(
            untold(&telling, &object(vec![("sid", number("7"))])),
            "type"
        );
        assert_eq!(
            untold(&telling, &object(vec![("type", Node::Null)])),
            "type"
        );
        let twice = object(vec![("type", text("trade")), ("type", text("fill"))]);
        assert_eq!(untold(&telling, &twice), "type");
        assert_eq!(untold(&telling, &array(vec![])), "type");
        // A token of another case, or one that only begins as a known one, is another token.
        assert_eq!(
            untold(&telling, &object(vec![("type", text("Trade"))])),
            "type"
        );
        assert_eq!(
            untold(&telling, &object(vec![("type", text("trades"))])),
            "type"
        );
    }

    /// A source may tell its kinds apart by any token: a template's number, a flag.
    #[test]
    fn a_kind_is_told_by_whatever_token_its_source_tells_it_by() {
        let by_number = Telling::ByToken {
            path: vec![key("template")],
            kinds: vec![
                Told {
                    token: Token::Number {
                        value: Q::from_u64(3),
                    },
                    telling: Telling::Row { row: 0 },
                },
                Told {
                    token: Token::Number { value: ratio(7, 1) },
                    telling: Telling::Row { row: 1 },
                },
            ],
        };
        let template = |digits: &str| object(vec![("template", number(digits))]);
        assert!(matches!(
            kind_of(&by_number, &template("7")),
            Kinded::Row { row: 1 }
        ));
        // The same number written another way is the same token; text of its digits is not.
        assert!(matches!(
            kind_of(&by_number, &template("03")),
            Kinded::Row { row: 0 }
        ));
        assert_eq!(
            untold(&by_number, &object(vec![("template", text("3"))])),
            "template"
        );
        assert_eq!(untold(&by_number, &template("4")), "template");

        let by_flag = Telling::ByToken {
            path: vec![key("snapshot")],
            kinds: vec![
                Told {
                    token: Token::Flag { value: true },
                    telling: Telling::Row { row: 0 },
                },
                Told {
                    token: Token::Flag { value: false },
                    telling: Telling::Row { row: 1 },
                },
            ],
        };
        let flagged = |value: bool| object(vec![("snapshot", Node::Flag { value })]);
        assert!(matches!(
            kind_of(&by_flag, &flagged(true)),
            Kinded::Row { row: 0 }
        ));
        assert!(matches!(
            kind_of(&by_flag, &flagged(false)),
            Kinded::Row { row: 1 }
        ));
    }

    fn told_by_key(key: &str, telling: Telling) -> ToldByKey {
        ToldByKey {
            key: held(key),
            telling,
        }
    }

    /// Polymarket US's streams, as proto3 writes a `oneof`: the kind is which key is held.
    fn by_key() -> Telling {
        Telling::ByToken {
            path: vec![key("subscriptionType")],
            kinds: vec![
                told(
                    "SUBSCRIPTION_TYPE_MARKET_DATA",
                    Telling::ByKey {
                        path: Vec::new(),
                        kinds: vec![
                            told_by_key("marketData", Telling::Row { row: 0 }),
                            told_by_key("error", Telling::Row { row: 1 }),
                        ],
                    },
                ),
                told(
                    "SUBSCRIPTION_TYPE_RFQ",
                    Telling::ByKey {
                        path: vec![key("rfqEvent")],
                        kinds: vec![
                            told_by_key("rfqCreated", Telling::Row { row: 2 }),
                            told_by_key("rfqClosed", Telling::Row { row: 3 }),
                            told_by_key("rfqTrade", Telling::Row { row: 4 }),
                        ],
                    },
                ),
            ],
        }
    }

    /// A source may tell its kinds apart by which one of several keys an object holds. The
    /// object holds exactly one of them, once.
    #[test]
    fn a_kind_is_told_by_which_one_of_its_keys_an_object_holds() {
        let telling = by_key();
        let market = |members: Vec<(&str, Node)>| {
            let mut all = vec![
                ("requestId", text("r1")),
                ("subscriptionType", text("SUBSCRIPTION_TYPE_MARKET_DATA")),
            ];
            all.extend(members);
            object(all)
        };
        let row = |frame: &Node| match kind_of(&telling, frame) {
            Kinded::Row { row } => row,
            Kinded::Not { .. } => panic!("the telling leads to no row"),
        };
        assert!(row(&market(vec![("marketData", object(vec![]))])) == 0);
        assert!(row(&market(vec![("error", text("no such market"))])) == 1);
        let rfq = |event: Node| {
            object(vec![
                ("subscriptionType", text("SUBSCRIPTION_TYPE_RFQ")),
                ("rfqEvent", event),
            ])
        };
        assert!(row(&rfq(object(vec![("rfqClosed", object(vec![]))]))) == 3);
        assert!(row(&rfq(object(vec![("rfqTrade", object(vec![]))]))) == 4);
        // What the key holds is the row's to describe: a null under it still tells the kind.
        assert!(row(&market(vec![("marketData", Node::Null)])) == 0);

        // None of the keys, two of them, one of them twice, or no object there: no row.
        assert_eq!(untold(&telling, &market(vec![])), "");
        let both = market(vec![("marketData", object(vec![])), ("error", text("x"))]);
        assert_eq!(untold(&telling, &both), "");
        let twice = market(vec![("error", text("x")), ("error", text("y"))]);
        assert_eq!(untold(&telling, &twice), "");
        assert_eq!(untold(&telling, &rfq(object(vec![]))), "rfqEvent");
        assert_eq!(untold(&telling, &rfq(text("rfqCreated"))), "rfqEvent");
        let no_event = object(vec![("subscriptionType", text("SUBSCRIPTION_TYPE_RFQ"))]);
        assert_eq!(untold(&telling, &no_event), "rfqEvent");
    }

    /// An object whose keys are data: positions by market, as Polymarket US returns them.
    fn positions_shape() -> Group {
        group(of(vec![
            always(
                "positions",
                Shape::Map {
                    key: Binding::Key {
                        registry: held("pmus market"),
                        written: Written::Text,
                    },
                    element: Box::new(group(of(vec![always(
                        "netPosition",
                        token(dollars_as_text(Measure::SubjectQuantity)),
                    )]))),
                },
            ),
            always("eof", token(Binding::Flag)),
        ]))
    }

    /// Each member of a map is a group of its own, with its key read as the map's binding.
    #[test]
    fn a_map_s_members_are_groups_and_their_keys_are_read() {
        let shape = positions_shape();
        let frame = |positions: Node| {
            object(vec![
                ("positions", positions),
                ("eof", Node::Flag { value: true }),
            ])
        };
        let position = |net: &str| object(vec![("netPosition", text(net))]);
        let two = frame(object(vec![
            ("slug-a", position("3")),
            ("slug-b", position("-1.5")),
        ]));
        let scope = as_described(&shape, &two);
        let positions = said(&scope.lists[0]);
        assert!(positions.len() == 2);
        assert!(*said(&positions[0].values.keys[0]) == Scoped::of(b"pmus market", b"slug-a"));
        assert!(*said(&positions[0].values.numbers[0]) == ratio(3, 1));
        assert!(*said(&positions[1].values.keys[0]) == Scoped::of(b"pmus market", b"slug-b"));
        let short = Q::from_u64_ratio(Sign::Neg, 3, PosMag::from_u64(2).expect("not zero"));
        assert!(*said(&positions[1].values.numbers[0]) == short);
        // A map of no members is said, and has none: it is not a part its source left out.
        let none = as_described(&shape, &frame(object(vec![])));
        assert!(said(&none.lists[0]).is_empty());
        assert!(*said(&none.values.flags[0]));

        // A key held twice, a member not of the element's shape, and a node that is no object.
        let twice = frame(object(vec![
            ("slug-a", position("3")),
            ("slug-a", position("4")),
        ]));
        assert_eq!(not_as_described(&shape, &twice), "positions/slug-a");
        let malformed = frame(object(vec![
            ("slug-a", position("3")),
            ("slug-b", position("many")),
        ]));
        assert_eq!(
            not_as_described(&shape, &malformed),
            "positions/slug-b/netPosition"
        );
        assert_eq!(not_as_described(&shape, &frame(array(vec![]))), "positions");
    }

    /// A token its source writes where it has nothing to say is not said, and is not read as a
    /// value: a liquidity code of 0 that means unspecified, an identifier written as an empty
    /// string.
    #[test]
    fn a_token_that_means_nothing_to_say_is_not_said() {
        let role = |code: u64, name: &str| Choice {
            token: Token::Number {
                value: Q::from_u64(code),
            },
            symbol: held(name),
        };
        let nothing = |token: Token| Opt::Some {
            value: Unsaid {
                tokens: vec![token],
                by: passage(),
            },
        };
        let shape = group(of(vec![
            always(
                "lastLiquidity",
                Shape::Token {
                    read: Binding::KeyOf {
                        registry: held("ibkr liquidity"),
                        table: vec![role(1, "added"), role(2, "removed"), role(3, "routed out")],
                    },
                    also: Vec::new(),
                    unsaid: nothing(Token::Number { value: Q::zero() }),
                },
            ),
            always(
                "market_id",
                Shape::Token {
                    read: Binding::Key {
                        registry: held("kalshi market id"),
                        written: Written::Text,
                    },
                    also: vec![Binding::Text],
                    unsaid: nothing(Token::Text { bytes: held("") }),
                },
            ),
        ]));
        let frame = |liquidity: &str, market: &str| {
            object(vec![
                ("lastLiquidity", number(liquidity)),
                ("market_id", text(market)),
            ])
        };
        let filled = as_described(&shape, &frame("2", "01a2"));
        assert!(*said(&filled.values.keys[0]) == Scoped::of(b"ibkr liquidity", b"removed"));
        assert!(*said(&filled.values.keys[1]) == Scoped::of(b"kalshi market id", b"01a2"));
        assert!(said(&filled.values.texts[0]).is(b"01a2"));

        // Every binding of such a token is not said, and each keeps its place.
        let silent = as_described(&shape, &frame("0", ""));
        assert!(not_said(&silent.values.keys[0]));
        assert!(not_said(&silent.values.keys[1]) && not_said(&silent.values.texts[0]));
        assert!(silent.values.keys.len() == 2 && silent.values.texts.len() == 1);
        // A token that is neither in the table nor one of those is still not of the binding.
        assert_eq!(
            not_as_described(&shape, &frame("7", "01a2")),
            "lastLiquidity"
        );
    }
}
