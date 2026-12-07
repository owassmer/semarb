//! The one question: is this frame the message its description says it is?
//!
//! It is asked once, here, and it has two answers (evidence statement, sections 0 and 4.1).
//!
//! - **It is.** Then every part of the frame is bound: a value for each binding of the row's
//!   shape, or that its source did not say it, and for each list one such set for each element.
//!   What the record establishes is a total function of this, with no case for a part that
//!   could not be read, because there is none.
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
//!
//! What it is for a node to be as a shape describes:
//!
//! - an **object**: the node is an object; it holds each member's key once, or not at all where
//!   the member's presence allows, and what it holds there is as the member's shape describes;
//!   and it holds no other key, unless the shape says its source's protocol provides for keys a
//!   client does not read;
//! - a **list**: the node is an array, each element as the one shape describes;
//! - a **tuple**: the node is an array of that many elements, each as its own shape describes;
//! - a **binding**: the node is a token of the binding's kind and form;
//! - a **telling part** and a part **not held**: any node.

use alloc::vec::Vec;

use crate::decimal::{read, Exponents};
use crate::name::{Kind, Named, Scoped};
use crate::num::{Mag, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::schema::Digest;
use crate::shape::{
    Additional, Binding, Choice, Part, Presence, Shape, Symbol, Telling, Token, Told, Written,
};
use crate::text::Text;
use crate::tree::{held_under, Held, Member, Node, Segment};

/// What a binding gives.
#[derive(Clone, PartialEq, Eq)]
pub enum Value {
    Name { name: Named },
    Number { quantity: Q },
    Count { value: Mag },
    Text { bytes: Text },
    Symbol { symbol: Symbol },
    Flag { value: bool },
    Digest { digest: Digest },
}

/// A binding of the row, and what it is bound to: a value, or that its source did not say it.
pub struct Bound {
    pub binding: usize,
    pub value: Opt<Value>,
}

/// A list of the row, and its elements, each with what is bound within it; or that the list is
/// within a part its source did not say.
pub struct BoundList {
    pub list: usize,
    pub elements: Opt<Vec<Scope>>,
}

/// What is bound at the root, or within one element of a list.
pub struct Scope {
    pub bound: Vec<Bound>,
    pub lists: Vec<BoundList>,
}

/// Whether a frame is as its row's shape describes: bound in every part, or not, with a place
/// where it is not.
pub enum Fitted {
    As { scope: Scope },
    Not { place: Vec<Segment> },
}

/// Which row is of a frame, or that the channel's telling leads to none for it, with the place
/// the telling read.
pub enum Kinded {
    Row { row: usize },
    Not { place: Vec<Segment> },
}

fn nothing_bound() -> Scope {
    Scope {
        bound: Vec::new(),
        lists: Vec::new(),
    }
}

/// A scope, and one more binding bound in it.
fn bind(scope: Scope, binding: usize, value: Opt<Value>) -> Scope {
    let mut scope = scope;
    scope.bound.push(Bound { binding, value });
    scope
}

/// A scope, and one more list bound in it.
fn bind_list(scope: Scope, list: usize, elements: Opt<Vec<Scope>>) -> Scope {
    let mut scope = scope;
    scope.lists.push(BoundList { list, elements });
    scope
}

// A place is gathered on the way out of the shape, from the part outward, and only where the
// answer is that the frame is not as described: a frame that is, costs no path.

/// Not as described, at this very node.
fn not_here() -> Fitted {
    Fitted::Not { place: Vec::new() }
}

/// A member's answer as its object's: where it is not as described, the place is under the key.
fn under_key(fitted: Fitted, key: &Text) -> Fitted {
    match fitted {
        Fitted::As { scope } => Fitted::As { scope },
        Fitted::Not { place } => {
            let mut place = place;
            place.push(Segment::Key { name: key.clone() });
            Fitted::Not { place }
        }
    }
}

/// An element's answer as its array's: where it is not as described, the place is at the
/// position.
fn at_position(fitted: Fitted, position: usize) -> Fitted {
    match fitted {
        Fitted::As { scope } => Fitted::As { scope },
        Fitted::Not { place } => {
            let mut place = place;
            place.push(Segment::Position { position });
            Fitted::Not { place }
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

/// A numeral's value times its binding's scale, where the bytes are a numeral its source writes.
fn read_number(bytes: &[u8], exponents: Exponents, scale: &PosQ) -> Option<Value> {
    match read(bytes, exponents) {
        Some(value) => Some(Value::Number {
            quantity: value.scaled(Sign::Pos, scale),
        }),
        None => None,
    }
}

/// A rational as a natural number, where it is one.
fn natural(value: Q) -> Option<Value> {
    match value {
        Q::Zero => Some(Value::Count { value: Mag::zero() }),
        Q::Of { sign, size } => match sign {
            Sign::Neg => None,
            Sign::Pos => {
                if size.denom().is_one() {
                    Some(Value::Count {
                        value: size.numer().as_mag().clone(),
                    })
                } else {
                    None
                }
            }
        },
    }
}

fn read_count(bytes: &[u8], exponents: Exponents) -> Option<Value> {
    match read(bytes, exponents) {
        Some(value) => natural(value),
        None => None,
    }
}

fn read_digest(bytes: &[u8]) -> Option<Value> {
    match Digest::from_bytes(bytes) {
        Some(digest) => Some(Value::Digest { digest }),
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

fn read_choice(table: &[Choice], node: &Node) -> Option<Value> {
    let mut entry = Entry::NotYet;
    let mut i: usize = 0;
    while i < table.len() {
        let is_it = is_token(&table[i].token, node);
        entry = looked(entry, i, is_it);
        i += 1;
    }
    match entry {
        Entry::At { place } => Some(Value::Symbol {
            symbol: table[place].symbol.clone(),
        }),
        Entry::NotYet => None,
    }
}

fn read_key(kind: Kind, registry: &Text, written: Written, node: &Node) -> Option<Value> {
    match written_bytes(written, node) {
        Some(bytes) => Some(Value::Name {
            name: Named::of(kind, Scoped::of(registry.bytes(), bytes)),
        }),
        None => None,
    }
}

fn read_text(node: &Node) -> Option<Value> {
    match node {
        Node::Text { bytes } => Some(Value::Text {
            bytes: bytes.clone(),
        }),
        Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null
        | Node::Object { members: _ }
        | Node::Array { items: _ } => None,
    }
}

fn read_flag(node: &Node) -> Option<Value> {
    match node {
        Node::Flag { value } => Some(Value::Flag { value: *value }),
        Node::Text { bytes: _ }
        | Node::Number { bytes: _ }
        | Node::Null
        | Node::Object { members: _ }
        | Node::Array { items: _ } => None,
    }
}

fn read_digest_token(node: &Node) -> Option<Value> {
    match node {
        Node::Text { bytes } => read_digest(bytes.bytes()),
        Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null
        | Node::Object { members: _ }
        | Node::Array { items: _ } => None,
    }
}

/// What a token gives as a binding, where it is of the binding's kind and form.
fn read_binding(kind: &Binding, node: &Node) -> Option<Value> {
    match kind {
        Binding::Key {
            kind,
            registry,
            written,
        } => read_key(*kind, registry, *written, node),
        Binding::Number {
            written,
            exponents,
            scale,
        } => match written_bytes(*written, node) {
            Some(bytes) => read_number(bytes, *exponents, scale),
            None => None,
        },
        Binding::Count { written, exponents } => match written_bytes(*written, node) {
            Some(bytes) => read_count(bytes, *exponents),
            None => None,
        },
        Binding::Text => read_text(node),
        Binding::Choice { table } => read_choice(table, node),
        Binding::Flag => read_flag(node),
        Binding::Digest => read_digest_token(node),
    }
}

/// A scope, and what a shape binds where its source did not say the part: each binding in it
/// not said, and each list in it not said.
fn unsaid(shape: &Shape, scope: Scope) -> Scope {
    match shape {
        Shape::Binding { binding, kind: _ } => bind(scope, *binding, Opt::None),
        Shape::List { list, element: _ } => bind_list(scope, *list, Opt::None),
        Shape::Object {
            members,
            additional: _,
        } => {
            let mut scope = scope;
            let mut i: usize = 0;
            while i < members.len() {
                scope = unsaid_part(&members[i], scope);
                i += 1;
            }
            scope
        }
        Shape::Tuple { parts } => {
            let mut scope = scope;
            let mut i: usize = 0;
            while i < parts.len() {
                scope = unsaid(&parts[i], scope);
                i += 1;
            }
            scope
        }
        Shape::Telling | Shape::NotHeld => scope,
    }
}

fn unsaid_part(part: &Part, scope: Scope) -> Scope {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => unsaid(shape, scope),
        Part::ListOrNone {
            key: _,
            list,
            element: _,
            by: _,
        } => bind_list(scope, *list, Opt::None),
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
fn fit_left_out(part: &Part, scope: Scope) -> Fitted {
    match part {
        Part::Of {
            key: _,
            presence,
            shape,
        } => {
            if may_be_left_out(*presence) {
                Fitted::As {
                    scope: unsaid(shape, scope),
                }
            } else {
                not_here()
            }
        }
        Part::ListOrNone {
            key: _,
            list,
            element: _,
            by: _,
        } => Fitted::As {
            scope: bind_list(scope, *list, Opt::Some { value: Vec::new() }),
        },
    }
}

/// A member of the shape whose key the node holds once, with what it holds.
fn fit_held(part: &Part, value: &Node, scope: Scope) -> Fitted {
    match part {
        Part::Of {
            key: _,
            presence,
            shape,
        } => {
            if is_null(value) {
                if may_be_null(*presence) {
                    Fitted::As {
                        scope: unsaid(shape, scope),
                    }
                } else {
                    fit_onto(shape, value, scope)
                }
            } else {
                fit_onto(shape, value, scope)
            }
        }
        Part::ListOrNone {
            key: _,
            list,
            element,
            by: _,
        } => fit_list(*list, element, value, scope),
    }
}

/// One member of an object's shape against the members a node holds, by how often the node
/// holds its key.
fn fit_keyed(part: &Part, held: &[Member], scope: Scope) -> Fitted {
    match held_under(held, part.key().bytes()) {
        Held::Twice => not_here(),
        Held::Never => fit_left_out(part, scope),
        Held::Once { value } => fit_held(part, value, scope),
    }
}

/// What was fitted so far, and one more member of the shape.
fn and_part(so_far: Fitted, part: &Part, held: &[Member]) -> Fitted {
    match so_far {
        Fitted::Not { place } => Fitted::Not { place },
        Fitted::As { scope } => under_key(fit_keyed(part, held, scope), part.key()),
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
fn and_described(so_far: Fitted, member: &Member, parts: &[Part]) -> Fitted {
    match so_far {
        Fitted::Not { place } => Fitted::Not { place },
        Fitted::As { scope } => {
            if has_key(parts, member.key.bytes()) {
                Fitted::As { scope }
            } else {
                under_key(not_here(), &member.key)
            }
        }
    }
}

/// What was fitted of an object, and that the node holds no key its shape lacks.
fn and_no_other(fitted: Fitted, parts: &[Part], held: &[Member]) -> Fitted {
    let mut so_far = fitted;
    let mut j: usize = 0;
    while j < held.len() {
        so_far = and_described(so_far, &held[j], parts);
        j += 1;
    }
    so_far
}

fn fit_object(parts: &[Part], additional: &Additional, held: &[Member], scope: Scope) -> Fitted {
    let mut so_far = Fitted::As { scope };
    let mut i: usize = 0;
    while i < parts.len() {
        so_far = and_part(so_far, &parts[i], held);
        i += 1;
    }
    match additional {
        Additional::Unread { by: _ } => so_far,
        Additional::Absent => and_no_other(so_far, parts, held),
    }
}

/// The elements of a list fitted so far, or that one is not as described.
enum Elements {
    As { scopes: Vec<Scope> },
    Not { place: Vec<Segment> },
}

fn and_element(so_far: Elements, element: &Shape, item: &Node, position: usize) -> Elements {
    match so_far {
        Elements::Not { place } => Elements::Not { place },
        Elements::As { scopes } => {
            match at_position(fit_onto(element, item, nothing_bound()), position) {
                Fitted::As { scope } => {
                    let mut scopes = scopes;
                    scopes.push(scope);
                    Elements::As { scopes }
                }
                Fitted::Not { place } => Elements::Not { place },
            }
        }
    }
}

fn fit_elements(list: usize, element: &Shape, items: &[Node], scope: Scope) -> Fitted {
    let mut so_far = Elements::As { scopes: Vec::new() };
    let mut i: usize = 0;
    while i < items.len() {
        so_far = and_element(so_far, element, &items[i], i);
        i += 1;
    }
    match so_far {
        Elements::As { scopes } => Fitted::As {
            scope: bind_list(scope, list, Opt::Some { value: scopes }),
        },
        Elements::Not { place } => Fitted::Not { place },
    }
}

fn fit_list(list: usize, element: &Shape, node: &Node, scope: Scope) -> Fitted {
    match node {
        Node::Array { items } => fit_elements(list, element, items, scope),
        Node::Object { members: _ }
        | Node::Text { bytes: _ }
        | Node::Number { bytes: _ }
        | Node::Flag { value: _ }
        | Node::Null => not_here(),
    }
}

/// What was fitted so far, and one more part of a tuple.
fn and_position(so_far: Fitted, part: &Shape, item: &Node, position: usize) -> Fitted {
    match so_far {
        Fitted::Not { place } => Fitted::Not { place },
        Fitted::As { scope } => at_position(fit_onto(part, item, scope), position),
    }
}

fn fit_tuple(parts: &[Shape], items: &[Node], scope: Scope) -> Fitted {
    if items.len() == parts.len() {
        let mut so_far = Fitted::As { scope };
        let mut i: usize = 0;
        while i < parts.len() {
            so_far = and_position(so_far, &parts[i], &items[i], i);
            i += 1;
        }
        so_far
    } else {
        not_here()
    }
}

fn fit_binding(binding: usize, kind: &Binding, node: &Node, scope: Scope) -> Fitted {
    match read_binding(kind, node) {
        Some(value) => Fitted::As {
            scope: bind(scope, binding, Opt::Some { value }),
        },
        None => not_here(),
    }
}

/// A scope, and what a node binds as its shape describes; or that the node is not as described,
/// with the place from the part outward.
fn fit_onto(shape: &Shape, node: &Node, scope: Scope) -> Fitted {
    match shape {
        Shape::NotHeld => Fitted::As { scope },
        Shape::Telling => Fitted::As { scope },
        Shape::Binding { binding, kind } => fit_binding(*binding, kind, node, scope),
        Shape::List { list, element } => fit_list(*list, element, node, scope),
        Shape::Object {
            members,
            additional,
        } => match node {
            Node::Object { members: held } => fit_object(members, additional, held, scope),
            Node::Array { items: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => not_here(),
        },
        Shape::Tuple { parts } => match node {
            Node::Array { items } => fit_tuple(parts, items, scope),
            Node::Object { members: _ }
            | Node::Text { bytes: _ }
            | Node::Number { bytes: _ }
            | Node::Flag { value: _ }
            | Node::Null => not_here(),
        },
    }
}

/// Whether a frame is the message its row's shape describes: what it binds, or that it is not.
pub fn fit(shape: &Shape, root: &Node) -> Fitted {
    match fit_onto(shape, root, nothing_bound()) {
        Fitted::As { scope } => Fitted::As { scope },
        Fitted::Not { place } => Fitted::Not {
            place: from_the_root(&place),
        },
    }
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

/// The row the telling's table leads to for the token it read.
fn kind_by(kinds: &[Told], path: &[Segment], node: &Node, root: &Node) -> Kinded {
    match kind_among(kinds, node) {
        Entry::At { place } => kind_of(&kinds[place].telling, root),
        Entry::NotYet => untold(path),
    }
}

/// Which row is of the frame with this root: the row its channel's telling leads to.
pub fn kind_of(telling: &Telling, root: &Node) -> Kinded {
    match telling {
        Telling::Row { row } => Kinded::Row { row: *row },
        Telling::ByToken { path, kinds } => match root.follow(path) {
            None => untold(path),
            Some(node) => kind_by(kinds, path, node, root),
        },
    }
}

#[cfg(test)]
mod tests {
    //! Claims about fitting, on frames as venues send them and names only this crate can give.

    use super::{fit, kind_of, Bound, Fitted, Kinded, Scope, Value};
    use crate::decimal::Exponents;
    use crate::history::Side;
    use crate::name::{Agreement, Kind, Named, Scoped, Source};
    use crate::num::{Mag, PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
    use crate::schema::{ByteSpan, Digest, Passage, SourceVersion};
    use crate::shape::{
        Additional, Binding, Choice, Part, Presence, Shape, Symbol, Telling, Token, Told, Written,
    };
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

    /// A passage of a source's documentation, as a row cites one.
    fn passage() -> Passage {
        Passage {
            version: SourceVersion {
                source: Source::of(Scoped::of(b"sources", b"a venue's API reference")),
                digest: Digest::from_bytes(&[7u8; 32]).expect("32 bytes are a digest"),
            },
            span: ByteSpan::of(Mag::from_u64(120), Mag::from_u64(310))
                .expect("the span starts before it stops"),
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

    fn bind(binding: usize, kind: Binding) -> Shape {
        Shape::Binding { binding, kind }
    }

    fn dollars_as_text() -> Binding {
        Binding::Number {
            written: Written::Text,
            exponents: Exponents::None,
            scale: PosQ::one(),
        }
    }

    fn count() -> Binding {
        Binding::Count {
            written: Written::Number,
            exponents: Exponents::None,
        }
    }

    const TICKER: usize = 0;
    const SID: usize = 1;
    const SEQ: usize = 2;
    const PRICE: usize = 3;
    const QUANTITY: usize = 4;
    const YES: usize = 0;
    const NO: usize = 1;

    /// A level of a book as Kalshi writes one: a price and a quantity, by position, as text.
    fn level() -> Shape {
        Shape::Tuple {
            parts: vec![
                bind(PRICE, dollars_as_text()),
                bind(QUANTITY, dollars_as_text()),
            ],
        }
    }

    fn snapshot_members() -> Vec<Part> {
        vec![
            always("type", Shape::Telling),
            always("sid", bind(SID, count())),
            always("seq", bind(SEQ, count())),
            always(
                "msg",
                of(vec![
                    always(
                        "market_ticker",
                        bind(
                            TICKER,
                            Binding::Key {
                                kind: Kind::Agreement,
                                registry: held("kalshi market"),
                                written: Written::Text,
                            },
                        ),
                    ),
                    Part::ListOrNone {
                        key: held("yes_dollars_fp"),
                        list: YES,
                        element: level(),
                        by: passage(),
                    },
                    Part::ListOrNone {
                        key: held("no_dollars_fp"),
                        list: NO,
                        element: level(),
                        by: passage(),
                    },
                    always("clock", Shape::NotHeld),
                ]),
            ),
        ]
    }

    /// A book snapshot as Kalshi sends one. A side with no levels is left out.
    fn snapshot_shape() -> Shape {
        of(snapshot_members())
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

    fn bound(scope: &Scope, binding: usize) -> &Opt<Value> {
        let found: Vec<&Bound> = scope
            .bound
            .iter()
            .filter(|one| one.binding == binding)
            .collect();
        assert!(found.len() == 1, "a binding is bound once in its scope");
        &found[0].value
    }

    fn said(scope: &Scope, binding: usize) -> &Value {
        match bound(scope, binding) {
            Opt::Some { value } => value,
            Opt::None => panic!("the binding is not said"),
        }
    }

    fn elements(scope: &Scope, list: usize) -> &Vec<Scope> {
        let found: Vec<_> = scope.lists.iter().filter(|one| one.list == list).collect();
        assert!(found.len() == 1, "a list is bound once in its scope");
        match &found[0].elements {
            Opt::Some { value } => value,
            Opt::None => panic!("the list is not said"),
        }
    }

    /// A place as a person reads it.
    fn shown(place: &[Segment]) -> String {
        place
            .iter()
            .map(|segment| match segment {
                Segment::Key { name } => String::from_utf8_lossy(name.bytes()).into_owned(),
                Segment::Position { position } => position.to_string(),
            })
            .collect::<Vec<_>>()
            .join("/")
    }

    fn as_described(shape: &Shape, frame: &Node) -> Scope {
        match fit(shape, frame) {
            Fitted::As { scope } => scope,
            Fitted::Not { place } => panic!("the frame is not as described at {}", shown(&place)),
        }
    }

    /// The place given with the answer that a frame is not as described.
    fn not_as_described(shape: &Shape, frame: &Node) -> String {
        match fit(shape, frame) {
            Fitted::Not { place } => shown(&place),
            Fitted::As { .. } => panic!("the frame is as described"),
        }
    }

    fn ratio(numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, numer, PosMag::from_u64(denom).expect("not zero"))
    }

    /// A frame that is the message described is bound in every part.
    #[test]
    fn a_frame_as_described_is_bound_whole() {
        let scope = as_described(&snapshot_shape(), &snapshot());
        let listing = Named::Agreement {
            name: Agreement::of(Scoped::of(b"kalshi market", b"KXBTC15M-26DEC071215-15")),
        };
        assert!(*said(&scope, TICKER) == Value::Name { name: listing });
        assert!(
            *said(&scope, SID)
                == Value::Count {
                    value: Mag::from_u64(7)
                }
        );
        assert!(
            *said(&scope, SEQ)
                == Value::Count {
                    value: Mag::from_u64(1)
                }
        );
        let yes = elements(&scope, YES);
        assert!(yes.len() == 2);
        assert!(
            *said(&yes[0], PRICE)
                == Value::Number {
                    quantity: ratio(53, 100)
                }
        );
        assert!(
            *said(&yes[0], QUANTITY)
                == Value::Number {
                    quantity: ratio(12, 1)
                }
        );
        assert!(
            *said(&yes[1], PRICE)
                == Value::Number {
                    quantity: ratio(52, 100)
                }
        );
        assert!(
            *said(&yes[1], QUANTITY)
                == Value::Number {
                    quantity: ratio(7, 2)
                }
        );
        // The side its source left out has no levels, which is what leaving it out says.
        assert!(elements(&scope, NO).is_empty());
        // Every binding of the root is bound, and nothing else is.
        assert!(scope.bound.len() == 3 && scope.lists.len() == 2);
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
        let provided_for = Shape::Object {
            members: snapshot_members(),
            additional: Additional::Unread { by: passage() },
        };
        let frame = with_member(snapshot(), "preliminary", Node::Flag { value: true });
        let scope = as_described(&provided_for, &frame);
        assert!(scope.bound.len() == 3 && scope.lists.len() == 2);
        // Twice, it is still not read.
        let twice = with_member(frame, "preliminary", Node::Null);
        assert!(as_described(&provided_for, &twice).bound.len() == 3);

        // The object within it lists its members with nothing beside them, and is held to that.
        let within = snapshot_with(number("7"), two_levels());
        let within = match within {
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

    const RESULT: usize = 0;
    const FINAL: usize = 1;
    const NOTE: usize = 2;
    const LEGS: usize = 0;
    const LEG: usize = 3;

    /// A determination, with parts its source may leave out or write null for.
    fn determined_shape() -> Shape {
        let side = |token: &str, side: Side| Choice {
            token: Token::Text { bytes: held(token) },
            symbol: Symbol::Side { side },
        };
        of(vec![
            always(
                "result",
                bind(
                    RESULT,
                    Binding::Choice {
                        table: vec![side("yes", Side::Buy), side("no", Side::Sell)],
                    },
                ),
            ),
            may("final", Presence::MayBeLeftOut, bind(FINAL, Binding::Flag)),
            may(
                "note",
                Presence::MayBeLeftOutOrNull,
                bind(NOTE, Binding::Text),
            ),
            may(
                "legs",
                Presence::MayBeNull,
                Shape::List {
                    list: LEGS,
                    element: Box::new(bind(LEG, Binding::Text)),
                },
            ),
        ])
    }

    /// Not said is a value of its own: a flag its source left out is neither false nor true, and
    /// a list within a part that was not said is not a list of no elements.
    #[test]
    fn what_its_source_did_not_say_is_not_said() {
        let shape = determined_shape();
        let bare = as_described(
            &shape,
            &object(vec![("result", text("yes")), ("legs", Node::Null)]),
        );
        assert!(
            *said(&bare, RESULT)
                == Value::Symbol {
                    symbol: Symbol::Side { side: Side::Buy }
                }
        );
        assert!(matches!(bound(&bare, FINAL), Opt::None));
        assert!(matches!(bound(&bare, NOTE), Opt::None));
        assert!(matches!(bare.lists[0].elements, Opt::None));

        let full = as_described(
            &shape,
            &object(vec![
                ("result", text("no")),
                ("final", Node::Flag { value: false }),
                ("note", Node::Null),
                ("legs", array(vec![text("a"), text("b")])),
            ]),
        );
        assert!(*said(&full, FINAL) == Value::Flag { value: false });
        assert!(matches!(bound(&full, NOTE), Opt::None));
        assert!(elements(&full, LEGS).len() == 2);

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
        let frame = object(vec![("result", text("void")), ("legs", Node::Null)]);
        assert_eq!(not_as_described(&determined_shape(), &frame), "result");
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
            Kinded::Not { place } => panic!("the telling leads to no row at {}", shown(&place)),
        }
    }

    /// The path the telling read where it leads to no row for a frame.
    fn untold(telling: &Telling, frame: &Node) -> String {
        match kind_of(telling, frame) {
            Kinded::Not { place } => shown(&place),
            Kinded::Row { row } => panic!("the frame is of row {row}"),
        }
    }

    /// One row is of a frame, by the token its source tells its kinds apart by.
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
}
