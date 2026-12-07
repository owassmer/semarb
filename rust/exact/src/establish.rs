//! What a message that is as its row describes establishes.
//!
//! This is the second of the two steps (evidence statement, section 4.2), and it has no way to
//! fail. The first step asked the one question and bound the frame in every part. Here each of
//! the row's outputs is given once for each group of its scope, where its condition holds and
//! everything it needs is said, and is not given where it does not. Both are real cases of the
//! message: a source that may leave a part out has, in the frames that leave it out, not said
//! what an entry needing that part would hold.
//!
//! - **An entry is built whole or not given.** There is no entry with a part missing, and
//!   nothing is put in the place of a part that was not said.
//! - **Not said reaches an optional part as none**, and reaches nothing else: it is never
//!   zero, false or empty.
//! - **A name is made here**, from a key binding's bytes or a code the row states, as the kind
//!   of the part being filled. Nothing outside this crate can make one.
//! - **Every place read is one `row::compile` found**, so a reading is of something there.
//!
//! What an output needs is its key's parts, its mechanism's names and each slot that is not
//! optional. The instant and the sequence number a key states, and the instant an entry is
//! valid at, are optional parts: where the message does not say one, the key or the entry has
//! none.

use alloc::vec::Vec;

use crate::amount::Inputs;
use crate::description::{
    BasisAt, CodeSlot, Condition, CountAt, CountSlot, DigestAt, DirectionAt, FlagAt, InstantAt,
    Key, KeyAt, Legs, Levels, NameSlot, NumberAt, NumberSlot, Output, Place, SideAt, SideSlot,
    Template, TextAt, VenueTemplate,
};
use crate::fit::{group_at, within, Scope, Values};
use crate::history::{BookLevel, EntryKey, LegDelivery, Occurrence, Side, VenueEntry, Written};
use crate::instant::UtcInstant;
use crate::name::{Agreement, Asset, Protocol, Scoped};
use crate::num::{Mag, Q};
use crate::opt::Opt;
use crate::row::Row;

/// One thing a message establishes: an occurrence in a mechanism's log, and the instant it is
/// valid at where the message says one.
pub struct Given {
    pub occurrence: Occurrence,
    pub valid: Opt<UtcInstant>,
}

/// What a message establishes, in its row's order of outputs and, within one, in the order of
/// the groups it is given for.
///
/// No local or field here is named `given`: it is a reserved word where the model is checked,
/// and Aeneas writes a Rust name through as it is.
pub struct Established {
    pub entries: Vec<Given>,
}

/// Two things, each said.
struct Pair<A, B> {
    left: A,
    right: B,
}

fn both_said<A, B>(left: Option<A>, right: Option<B>) -> Option<Pair<A, B>> {
    match left {
        None => None,
        Some(left) => match right {
            None => None,
            Some(right) => Some(Pair { left, right }),
        },
    }
}

// What a place holds, where its binding is said. `env` is the values of the group read from
// and of the groups around it, outermost first.

fn key_at(env: &[Values], place: KeyAt) -> Option<Scoped> {
    match &group_at(env, place.out).keys[place.at] {
        Opt::Some { value } => Some(value.clone()),
        Opt::None => None,
    }
}

fn number_at(env: &[Values], place: NumberAt) -> Option<Q> {
    match &group_at(env, place.out).numbers[place.at] {
        Opt::Some { value } => Some(value.clone()),
        Opt::None => None,
    }
}

fn count_at(env: &[Values], place: CountAt) -> Option<Mag> {
    match &group_at(env, place.out).counts[place.at] {
        Opt::Some { value } => Some(value.clone()),
        Opt::None => None,
    }
}

fn side_at(env: &[Values], place: SideAt) -> Option<Side> {
    match &group_at(env, place.out).sides[place.at] {
        Opt::Some { value } => Some(*value),
        Opt::None => None,
    }
}

fn instant_at(env: &[Values], place: InstantAt) -> Option<UtcInstant> {
    match &group_at(env, place.out).instants[place.at] {
        Opt::Some { value } => Some(value.clone()),
        Opt::None => None,
    }
}

fn is_said<T>(held: &Opt<T>) -> bool {
    match held {
        Opt::Some { value: _ } => true,
        Opt::None => false,
    }
}

fn text_is_said(env: &[Values], place: TextAt) -> bool {
    is_said(&group_at(env, place.out).texts[place.at])
}

fn flag_at(env: &[Values], place: FlagAt) -> Option<bool> {
    match &group_at(env, place.out).flags[place.at] {
        Opt::Some { value } => Some(*value),
        Opt::None => None,
    }
}

fn basis_is_said(env: &[Values], place: BasisAt) -> bool {
    is_said(&group_at(env, place.out).bases[place.at])
}

fn direction_is_said(env: &[Values], place: DirectionAt) -> bool {
    is_said(&group_at(env, place.out).directions[place.at])
}

fn digest_is_said(env: &[Values], place: DigestAt) -> bool {
    is_said(&group_at(env, place.out).digests[place.at])
}

fn was_said<T>(held: Option<T>) -> bool {
    match held {
        Some(_) => true,
        None => false,
    }
}

/// Whether the binding at a place was said.
fn said(env: &[Values], place: Place) -> bool {
    match place {
        Place::Key { at } => was_said(key_at(env, at)),
        Place::Number { at } => was_said(number_at(env, at)),
        Place::Count { at } => was_said(count_at(env, at)),
        Place::Text { at } => text_is_said(env, at),
        Place::Flag { at } => was_said(flag_at(env, at)),
        Place::Side { at } => was_said(side_at(env, at)),
        Place::Basis { at } => basis_is_said(env, at),
        Place::Direction { at } => direction_is_said(env, at),
        Place::Digest { at } => digest_is_said(env, at),
        Place::Instant { at } => was_said(instant_at(env, at)),
    }
}

fn is_this_side(held: Option<Side>, is: Side) -> bool {
    match held {
        Some(side) => side == is,
        None => false,
    }
}

fn is_this_flag(held: Option<bool>, is: bool) -> bool {
    match held {
        Some(flag) => flag == is,
        None => false,
    }
}

fn is_this_count(held: Option<Mag>, is: &Mag) -> bool {
    match held {
        Some(count) => count == *is,
        None => false,
    }
}

fn is_this_code(held: Option<Scoped>, is: &[u8]) -> bool {
    match held {
        Some(code) => crate::text::same_bytes(code.code(), is),
        None => false,
    }
}

fn is_this_basis(env: &[Values], place: BasisAt, is: crate::history::FixBasis) -> bool {
    match &group_at(env, place.out).bases[place.at] {
        Opt::Some { value } => *value == is,
        Opt::None => false,
    }
}

fn is_this_direction(
    env: &[Values],
    place: DirectionAt,
    is: crate::description::Direction,
) -> bool {
    match &group_at(env, place.out).directions[place.at] {
        Opt::Some { value } => *value == is,
        Opt::None => false,
    }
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

/// Whether a condition holds of what a group and those around it bind.
fn holds(condition: &Condition, env: &[Values]) -> bool {
    match condition {
        Condition::Always => true,
        Condition::Said { place } => said(env, *place),
        Condition::NotSaid { place } => !said(env, *place),
        Condition::IsSide { side, is } => is_this_side(side_at(env, *side), *is),
        Condition::IsFlag { flag, is } => is_this_flag(flag_at(env, *flag), *is),
        Condition::IsBasis { basis, is } => is_this_basis(env, *basis, *is),
        Condition::IsDirection { direction, is } => is_this_direction(env, *direction, *is),
        Condition::IsCount { count, is } => is_this_count(count_at(env, *count), is),
        Condition::IsCode { key, is } => is_this_code(key_at(env, *key), is.bytes()),
        Condition::Both { left, right } => {
            let of_left = holds(left, env);
            let of_right = holds(right, env);
            both(of_left, of_right)
        }
        Condition::Either { left, right } => {
            let of_left = holds(left, env);
            let of_right = holds(right, env);
            either(of_left, of_right)
        }
    }
}

// What a slot gives, where every binding it reads is said.

/// The code a name or a reference is: a key binding's, or the one the row states.
fn code_of_name(slot: &NameSlot, env: &[Values]) -> Option<Scoped> {
    match slot {
        NameSlot::At { key } => key_at(env, *key),
        NameSlot::Stated { code } => Some(Scoped::of(code.registry.bytes(), code.code.bytes())),
    }
}

fn code_of(slot: &CodeSlot, env: &[Values]) -> Option<Scoped> {
    match slot {
        CodeSlot::At { key } => key_at(env, *key),
        CodeSlot::Stated { code } => Some(Scoped::of(code.registry.bytes(), code.code.bytes())),
    }
}

fn side_of(slot: &SideSlot, env: &[Values]) -> Option<Side> {
    match slot {
        SideSlot::At { side } => side_at(env, *side),
        SideSlot::Stated { side } => Some(*side),
    }
}

fn count_of(slot: &CountSlot, env: &[Values]) -> Option<Mag> {
    match slot {
        CountSlot::At { count } => count_at(env, *count),
        CountSlot::Stated { count } => Some(count.clone()),
    }
}

/// The numbers a slot gathered, each of which is there.
struct Gathered {
    values: Vec<Q>,
}

impl Inputs<usize> for Gathered {
    fn value(&self, input: &usize) -> Q {
        self.values[*input].clone()
    }
}

/// The numbers gathered so far, and one more, where each is said.
fn and_number(so_far: Option<Vec<Q>>, value: Option<Q>) -> Option<Vec<Q>> {
    match both_said(so_far, value) {
        Some(pair) => {
            let Pair { left, right } = pair;
            let mut values = left;
            values.push(right);
            Some(values)
        }
        None => None,
    }
}

fn gathered(inputs: &[NumberAt], env: &[Values]) -> Option<Vec<Q>> {
    let mut so_far: Option<Vec<Q>> = Some(Vec::new());
    let mut i: usize = 0;
    while i < inputs.len() {
        let value = number_at(env, inputs[i]);
        so_far = and_number(so_far, value);
        i += 1;
    }
    so_far
}

/// What a number slot's expression gives over the numbers it gathers, where each is said.
fn number_of(slot: &NumberSlot, env: &[Values]) -> Option<Q> {
    match gathered(&slot.inputs, env) {
        Some(values) => Some(slot.expr.eval(&Gathered { values })),
        None => None,
    }
}

/// An optional number: none where the row fills none, and none where what it reads is not said.
fn optional_number_of(slot: &Opt<NumberSlot>, env: &[Values]) -> Opt<Q> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => match number_of(value, env) {
            Some(number) => Opt::Some { value: number },
            None => Opt::None,
        },
    }
}

fn optional_instant_of(place: &Opt<InstantAt>, env: &[Values]) -> Opt<UtcInstant> {
    match place {
        Opt::None => Opt::None,
        Opt::Some { value } => match instant_at(env, *value) {
            Some(instant_said) => Opt::Some {
                value: instant_said,
            },
            None => Opt::None,
        },
    }
}

fn optional_count_of(place: &Opt<CountAt>, env: &[Values]) -> Opt<Mag> {
    match place {
        Opt::None => Opt::None,
        Opt::Some { value } => match count_at(env, *value) {
            Some(count) => Opt::Some { value: count },
            None => Opt::None,
        },
    }
}

// An entry's key. Its identifier is each part's bytes after their length, written in decimal
// and a colon, so that the parts `ab`, `c` and the parts `a`, `bc` are two identifiers.

const DIGITS: [u8; 10] = [b'0', b'1', b'2', b'3', b'4', b'5', b'6', b'7', b'8', b'9'];

/// The decimal digits of a length, least significant first.
fn digits_of(length: usize) -> Vec<u8> {
    let mut digits: Vec<u8> = Vec::new();
    let mut rest: usize = length;
    digits.push(DIGITS[rest % 10]);
    rest /= 10;
    while rest > 0 {
        digits.push(DIGITS[rest % 10]);
        rest /= 10;
    }
    digits
}

/// An identifier so far, and one more part: its length, a colon, its bytes.
fn with_part(so_far: Vec<u8>, part: &[u8]) -> Vec<u8> {
    let mut out = so_far;
    let digits = digits_of(part.len());
    let mut left: usize = digits.len();
    while left > 0 {
        left -= 1;
        out.push(digits[left]);
    }
    out.push(b':');
    let mut i: usize = 0;
    while i < part.len() {
        out.push(part[i]);
        i += 1;
    }
    out
}

fn and_part(so_far: Option<Vec<u8>>, part: Option<Scoped>) -> Option<Vec<u8>> {
    match both_said(so_far, part) {
        Some(pair) => Some(with_part(pair.left, pair.right.code())),
        None => None,
    }
}

/// A key's identifier, where each of its parts is said.
fn identifier(key: &Key, env: &[Values]) -> Option<Vec<u8>> {
    let mut so_far = and_part(Some(Vec::new()), key_at(env, key.first));
    let mut i: usize = 0;
    while i < key.more.len() {
        let part = key_at(env, key.more[i]);
        so_far = and_part(so_far, part);
        i += 1;
    }
    so_far
}

fn key_of(key: &Key, env: &[Values]) -> Option<EntryKey> {
    match identifier(key, env) {
        Some(bytes) => Some(EntryKey {
            id: Scoped::of(key.registry.bytes(), &bytes),
            at_utc: optional_instant_of(&key.at, env),
            seq: optional_count_of(&key.seq, env),
        }),
        None => None,
    }
}

// Lists. What is read at an element is read from the element's group, with the output's own
// group one group outward.

fn level_of(levels: &Levels, inner: &[Values]) -> Option<BookLevel> {
    match both_said(
        number_of(&levels.each.price, inner),
        number_of(&levels.each.qty, inner),
    ) {
        Some(pair) => Some(BookLevel {
            price: pair.left,
            qty: pair.right,
        }),
        None => None,
    }
}

/// The levels so far, and the one this element is where the side's condition holds of it. A
/// level whose price or quantity is not said leaves the side without its levels.
fn and_level(
    so_far: Option<Vec<BookLevel>>,
    levels: &Levels,
    env: &[Values],
    element: &Scope,
) -> Option<Vec<BookLevel>> {
    let inner = within(env, &element.values);
    if holds(&levels.when, &inner) {
        match both_said(so_far, level_of(levels, &inner)) {
            Some(pair) => {
                let Pair { left, right } = pair;
                let mut held = left;
                held.push(right);
                Some(held)
            }
            None => None,
        }
    } else {
        so_far
    }
}

fn levels_in(levels: &Levels, env: &[Values], elements: &[Scope]) -> Option<Vec<BookLevel>> {
    let mut so_far: Option<Vec<BookLevel>> = Some(Vec::new());
    let mut i: usize = 0;
    while i < elements.len() {
        so_far = and_level(so_far, levels, env, &elements[i]);
        i += 1;
    }
    so_far
}

/// One side's levels, where the list is said and each level in it is.
fn levels_of(levels: &Levels, env: &[Values], own: &Scope) -> Option<Vec<BookLevel>> {
    match &own.lists[levels.list] {
        Opt::None => None,
        Opt::Some { value } => levels_in(levels, env, value),
    }
}

fn leg_of(legs: &Legs, inner: &[Values]) -> Option<LegDelivery> {
    match both_said(
        code_of_name(&legs.each.instrument, inner),
        number_of(&legs.each.signed_qty, inner),
    ) {
        Some(pair) => Some(LegDelivery {
            instrument: Asset::of(pair.left),
            signed_qty: pair.right,
            price: optional_number_of(&legs.each.price, inner),
        }),
        None => None,
    }
}

fn and_leg(
    so_far: Option<Vec<LegDelivery>>,
    legs: &Legs,
    env: &[Values],
    element: &Scope,
) -> Option<Vec<LegDelivery>> {
    let inner = within(env, &element.values);
    match both_said(so_far, leg_of(legs, &inner)) {
        Some(pair) => {
            let Pair { left, right } = pair;
            let mut held = left;
            held.push(right);
            Some(held)
        }
        None => None,
    }
}

fn legs_in(legs: &Legs, env: &[Values], elements: &[Scope]) -> Option<Vec<LegDelivery>> {
    let mut so_far: Option<Vec<LegDelivery>> = Some(Vec::new());
    let mut i: usize = 0;
    while i < elements.len() {
        so_far = and_leg(so_far, legs, env, &elements[i]);
        i += 1;
    }
    so_far
}

fn legs_of(legs: &Legs, env: &[Values], own: &Scope) -> Option<Vec<LegDelivery>> {
    match &own.lists[legs.list] {
        Opt::None => None,
        Opt::Some { value } => legs_in(legs, env, value),
    }
}

/// A trade's legs, as an optional part: not said where the row fills none, and not said where
/// the message does not say every one of them. Legs that are not said are not an empty list.
fn optional_legs_of(legs: &Opt<Legs>, env: &[Values], own: &Scope) -> Opt<Vec<LegDelivery>> {
    match legs {
        Opt::None => Opt::None,
        Opt::Some { value } => match legs_of(value, env, own) {
            Some(delivered) => Opt::Some { value: delivered },
            None => Opt::None,
        },
    }
}

// Entries. Each is built from its slots where all that are not optional are said.

/// A protocol, a side and a price: what each update of a level names.
fn level_named(
    protocol: &NameSlot,
    side: &SideSlot,
    price: &NumberSlot,
    env: &[Values],
) -> Option<Pair<Pair<Scoped, Side>, Q>> {
    both_said(
        both_said(code_of_name(protocol, env), side_of(side, env)),
        number_of(price, env),
    )
}

/// A protocol, a side and a position: what each operation on a ranked row names.
fn row_named(
    protocol: &NameSlot,
    side: &SideSlot,
    position: &CountSlot,
    env: &[Values],
) -> Option<Pair<Pair<Scoped, Side>, Mag>> {
    both_said(
        both_said(code_of_name(protocol, env), side_of(side, env)),
        count_of(position, env),
    )
}

fn venue_entry_of(entry: &VenueTemplate, env: &[Values], own: &Scope) -> Option<VenueEntry> {
    match entry {
        VenueTemplate::BookSnapshot {
            protocol,
            bids,
            asks,
        } => match both_said(
            code_of_name(protocol, env),
            both_said(levels_of(bids, env, own), levels_of(asks, env, own)),
        ) {
            Some(said) => Some(VenueEntry::BookSnapshot {
                protocol: Protocol::of(said.left),
                bids: said.right.left,
                asks: said.right.right,
            }),
            None => None,
        },
        VenueTemplate::LevelNow {
            protocol,
            side,
            price,
            qty,
        } => match both_said(level_named(protocol, side, price, env), number_of(qty, env)) {
            Some(said) => Some(VenueEntry::LevelNow {
                protocol: Protocol::of(said.left.left.left),
                side: said.left.left.right,
                price: said.left.right,
                qty: said.right,
            }),
            None => None,
        },
        VenueTemplate::LevelChange {
            protocol,
            side,
            price,
            by,
        } => match both_said(level_named(protocol, side, price, env), number_of(by, env)) {
            Some(said) => Some(VenueEntry::LevelChange {
                protocol: Protocol::of(said.left.left.left),
                side: said.left.left.right,
                price: said.left.right,
                by: said.right,
            }),
            None => None,
        },
        VenueTemplate::RowInserted {
            protocol,
            side,
            position,
            price,
            qty,
        } => match both_said(
            row_named(protocol, side, position, env),
            both_said(number_of(price, env), number_of(qty, env)),
        ) {
            Some(said) => Some(VenueEntry::RowInserted {
                protocol: Protocol::of(said.left.left.left),
                side: said.left.left.right,
                position: said.left.right,
                price: said.right.left,
                qty: said.right.right,
            }),
            None => None,
        },
        VenueTemplate::RowUpdated {
            protocol,
            side,
            position,
            price,
            qty,
        } => match both_said(
            row_named(protocol, side, position, env),
            both_said(number_of(price, env), number_of(qty, env)),
        ) {
            Some(said) => Some(VenueEntry::RowUpdated {
                protocol: Protocol::of(said.left.left.left),
                side: said.left.left.right,
                position: said.left.right,
                price: said.right.left,
                qty: said.right.right,
            }),
            None => None,
        },
        VenueTemplate::RowDeleted {
            protocol,
            side,
            position,
        } => match row_named(protocol, side, position, env) {
            Some(said) => Some(VenueEntry::RowDeleted {
                protocol: Protocol::of(said.left.left),
                side: said.left.right,
                position: said.right,
            }),
            None => None,
        },
        VenueTemplate::Trade {
            protocol,
            trade_id,
            aggressor_side,
            price,
            qty,
            legs,
        } => match both_said(
            both_said(
                both_said(code_of_name(protocol, env), code_of(trade_id, env)),
                side_of(aggressor_side, env),
            ),
            both_said(number_of(price, env), number_of(qty, env)),
        ) {
            Some(said) => Some(VenueEntry::Trade {
                protocol: Protocol::of(said.left.left.left),
                trade_id: said.left.left.right,
                aggressor_side: said.left.right,
                price: said.right.left,
                qty: said.right.right,
                legs: optional_legs_of(legs, env, own),
            }),
            None => None,
        },
    }
}

fn written_of(written: &Template, env: &[Values], own: &Scope) -> Option<Written> {
    match written {
        Template::Venue { listing, entry } => {
            match both_said(code_of_name(listing, env), venue_entry_of(entry, env, own)) {
                Some(said) => Some(Written::Venue {
                    listing: Agreement::of(said.left),
                    entry: said.right,
                }),
                None => None,
            }
        }
    }
}

fn occurrence_of(output: &Output, env: &[Values], own: &Scope) -> Option<Occurrence> {
    match both_said(
        key_of(&output.key, env),
        written_of(&output.written, env, own),
    ) {
        Some(said) => Some(Occurrence {
            key: said.left,
            written: said.right,
        }),
        None => None,
    }
}

/// What was given so far, and this output at one group, where its condition holds there and
/// what it needs is said.
fn given_at(output: &Output, env: &[Values], own: &Scope, so_far: Vec<Given>) -> Vec<Given> {
    if holds(&output.condition, env) {
        match occurrence_of(output, env, own) {
            Some(occurrence) => {
                let mut entries = so_far;
                entries.push(Given {
                    occurrence,
                    valid: optional_instant_of(&output.valid, env),
                });
                entries
            }
            None => so_far,
        }
    } else {
        so_far
    }
}

// An output's scope is a chain of lists from the root. These two call one another, so each goes
// over a list by calling itself on the rest (see `fit`).

/// This output for each group its scope reaches from `here`, `depth` lists along its chain. A
/// list in a part its source did not say has no groups.
fn given_under(
    output: &Output,
    depth: usize,
    around: &[Values],
    here: &Scope,
    so_far: Vec<Given>,
) -> Vec<Given> {
    let env = within(around, &here.values);
    if depth < output.scope.len() {
        match &here.lists[output.scope[depth]] {
            Opt::None => so_far,
            Opt::Some { value } => given_in(output, depth + 1, &env, value, 0, so_far),
        }
    } else {
        given_at(output, &env, here, so_far)
    }
}

fn given_in(
    output: &Output,
    depth: usize,
    around: &[Values],
    elements: &[Scope],
    from: usize,
    so_far: Vec<Given>,
) -> Vec<Given> {
    if from < elements.len() {
        given_in(
            output,
            depth,
            around,
            elements,
            from + 1,
            given_under(output, depth, around, &elements[from], so_far),
        )
    } else {
        so_far
    }
}

/// What a message bound as its row describes establishes.
pub fn establish(described: &Row, bound: &Scope) -> Established {
    let outputs = &described.written().outputs;
    let around: Vec<Values> = Vec::new();
    let mut entries: Vec<Given> = Vec::new();
    let mut i: usize = 0;
    while i < outputs.len() {
        entries = given_under(&outputs[i], 0, &around, bound, entries);
        i += 1;
    }
    Established { entries }
}

#[cfg(test)]
mod tests {
    //! Claims about what a message establishes, on frames as venues send them.

    use super::{establish, Given};
    use crate::amount::ScalarExpr;
    use crate::decimal::Exponents;
    use crate::description::{
        Additional, Binding, Choice, Citation, Code, CodeSlot, Condition, Description, Group, Key,
        KeyAt, LegSlots, Legs, LevelSlots, Levels, Measure, NameSlot, NumberAt, NumberSlot, Output,
        Part, Place, Presence, Shape, SideAt, SideSlot, Template, Token, VenueTemplate, Written,
    };
    use crate::fit::{fit, Fitted};
    use crate::history::{BookLevel, Side, VenueEntry, Written as Entry};
    use crate::name::{Agreement, Protocol, Scoped};
    use crate::num::{Mag, PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
    use crate::row::compile;
    use crate::schema::{ByteSpan, Digest};
    use crate::text::Text;
    use crate::tree::{Member, Node};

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

    fn passage() -> Citation {
        Citation {
            source: Code {
                registry: held("sources"),
                code: held("a venue's API reference"),
            },
            version: Digest::from_bytes(&[7u8; 32]).expect("32 bytes are a digest"),
            span: ByteSpan::of(Mag::from_u64(1), Mag::from_u64(9)).expect("a span"),
        }
    }

    fn of(members: Vec<Part>) -> Shape {
        Shape::Object {
            members,
            additional: Additional::Absent,
        }
    }

    fn member(key: &str, presence: Presence, shape: Shape) -> Part {
        Part::Of {
            key: held(key),
            presence,
            shape,
        }
    }

    fn always(key: &str, shape: Shape) -> Part {
        member(key, Presence::Always, shape)
    }

    fn token(read: Binding) -> Shape {
        Shape::Token {
            read,
            also: Vec::new(),
            unsaid: Opt::None,
        }
    }

    fn key_in(registry: &str, written: Written) -> Shape {
        token(Binding::Key {
            registry: held(registry),
            written,
        })
    }

    /// A number its source writes as text, in whole units of what the row names.
    fn amount(measure: Measure) -> Shape {
        token(Binding::Number {
            written: Written::Text,
            exponents: Exponents::None,
            scale: PosQ::one(),
            measure,
        })
    }

    fn sides(buy: &str, sell: &str) -> Shape {
        let side = |token: &str, symbol: Side| Choice {
            token: Token::Text { bytes: held(token) },
            symbol,
        };
        token(Binding::SideOf {
            table: vec![side(buy, Side::Buy), side(sell, Side::Sell)],
        })
    }

    fn stated(registry: &str, code: &str) -> NameSlot {
        NameSlot::Stated {
            code: Code {
                registry: held(registry),
                code: held(code),
            },
        }
    }

    /// The number at a place of the group read from, as it is.
    fn the_number(out: usize, at: usize) -> NumberSlot {
        NumberSlot {
            inputs: vec![NumberAt { out, at }],
            expr: ScalarExpr::Input { name: 0 },
        }
    }

    fn key(registry: &str, first: KeyAt, more: Vec<KeyAt>) -> Key {
        Key {
            registry: held(registry),
            first,
            more,
            at: Opt::None,
            seq: Opt::None,
        }
    }

    fn ratio(sign: Sign, numer: u64, denom: u64) -> Q {
        Q::from_u64_ratio(sign, numer, PosMag::from_u64(denom).expect("not zero"))
    }

    fn level(price: Q, qty: Q) -> BookLevel {
        BookLevel { price, qty }
    }

    /// What a frame establishes under a description, which is a row and which the frame fits.
    /// What was given, for a test to read.
    struct All {
        given: Vec<Given>,
    }

    fn established(written: Description, frame: &Node) -> All {
        let row = compile(written).expect("the description is a row");
        match fit(&row, frame) {
            Fitted::As { scope } => All {
                given: establish(&row, &scope).entries,
            },
            Fitted::Not { .. } => panic!("the frame is not as described"),
        }
    }

    fn venue_entry(given: &Given) -> (&Agreement, &VenueEntry) {
        match &given.occurrence.written {
            Entry::Venue { listing, entry } => (listing, entry),
            _ => panic!("the entry is a venue's"),
        }
    }

    fn listing(code: &str) -> Agreement {
        Agreement::of(Scoped::of(b"kalshi market", code.as_bytes()))
    }

    fn clob() -> Protocol {
        Protocol::of(Scoped::of(b"protocol", b"kalshi.clob"))
    }

    /// A level as Kalshi writes one: a price and a quantity, by position.
    fn level_shape() -> Group {
        Group {
            shape: Shape::Tuple {
                parts: vec![
                    amount(Measure::SubjectPrice),
                    amount(Measure::SubjectQuantity),
                ],
            },
            instants: Vec::new(),
        }
    }

    fn side_of_book(list: usize) -> Levels {
        Levels {
            list,
            when: Condition::Always,
            each: LevelSlots {
                price: the_number(0, 0),
                qty: the_number(0, 1),
            },
        }
    }

    /// Kalshi's book snapshot on a subscription with `use_yes_price`: the yes side is the bids
    /// and the no side the asks, on one scale. A side with no levels is left out.
    fn snapshot() -> Description {
        Description {
            message: Group {
                shape: of(vec![
                    always("type", Shape::Telling),
                    always("sid", key_in("kalshi sid", Written::Number)),
                    always(
                        "msg",
                        of(vec![
                            always("market_ticker", key_in("kalshi market", Written::Text)),
                            Part::ListOrNone {
                                key: held("yes_dollars_fp"),
                                element: level_shape(),
                                by: passage(),
                            },
                            Part::ListOrNone {
                                key: held("no_dollars_fp"),
                                element: level_shape(),
                                by: passage(),
                            },
                        ]),
                    ),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![Output {
                scope: Vec::new(),
                condition: Condition::Always,
                // The ticker is the second key the root binds, after the subscription's.
                key: key(
                    "kalshi book snapshot",
                    KeyAt { out: 0, at: 1 },
                    vec![KeyAt { out: 0, at: 0 }],
                ),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 1 },
                    },
                    entry: VenueTemplate::BookSnapshot {
                        protocol: stated("protocol", "kalshi.clob"),
                        bids: side_of_book(0),
                        asks: side_of_book(1),
                    },
                },
            }],
        }
    }

    /// A snapshot gives one entry: the listing's whole book, each level as written, under a key
    /// made of the ticker and the subscription.
    #[test]
    fn a_snapshot_is_the_book_as_its_venue_wrote_it() {
        let frame = object(vec![
            ("type", text("orderbook_snapshot")),
            ("sid", number("7")),
            (
                "msg",
                object(vec![
                    ("market_ticker", text("KXBTC")),
                    (
                        "yes_dollars_fp",
                        array(vec![
                            array(vec![text("0.2200"), text("333.00")]),
                            array(vec![text("0.0800"), text("300.00")]),
                        ]),
                    ),
                ]),
            ),
        ]);
        let all = established(snapshot(), &frame);
        assert!(all.given.len() == 1);
        let (of_listing, entry) = venue_entry(&all.given[0]);
        assert!(*of_listing == listing("KXBTC"));
        let expected = VenueEntry::BookSnapshot {
            protocol: clob(),
            bids: vec![
                level(ratio(Sign::Pos, 22, 100), Q::from_u64(333)),
                level(ratio(Sign::Pos, 8, 100), Q::from_u64(300)),
            ],
            // The side its source left out has no levels.
            asks: Vec::new(),
        };
        assert!(*entry == expected);
        // The key: each part after its length, so no two lists of parts make one identifier.
        let key = &all.given[0].occurrence.key;
        assert_eq!(key.id.registry(), b"kalshi book snapshot");
        assert_eq!(key.id.code(), b"5:KXBTC1:7");
        assert!(matches!(key.at_utc, Opt::None) && matches!(key.seq, Opt::None));
        assert!(matches!(all.given[0].valid, Opt::None));
    }

    /// Coinbase's level-two message: one product, and a list of updates, each a level's side,
    /// price and quantity as it now stands. The quantity may be left out here, to see what an
    /// output does where a part it needs is not said.
    fn updates() -> Description {
        let update = Group {
            shape: of(vec![
                always("side", sides("bid", "offer")),
                always("price_level", amount(Measure::SubjectPrice)),
                member(
                    "new_quantity",
                    Presence::MayBeLeftOut,
                    amount(Measure::SubjectQuantity),
                ),
            ]),
            instants: Vec::new(),
        };
        let level_now = |when: Condition, registry: &str| Output {
            scope: vec![0],
            condition: when,
            // From an update's group, the product is one group outward.
            key: key(registry, KeyAt { out: 1, at: 0 }, Vec::new()),
            valid: Opt::None,
            written: Template::Venue {
                listing: NameSlot::At {
                    key: KeyAt { out: 1, at: 0 },
                },
                entry: VenueTemplate::LevelNow {
                    protocol: stated("protocol", "kalshi.clob"),
                    side: SideSlot::At {
                        side: SideAt { out: 0, at: 0 },
                    },
                    price: the_number(0, 0),
                    qty: the_number(0, 1),
                },
            },
        };
        Description {
            message: Group {
                shape: of(vec![
                    always("product_id", key_in("kalshi market", Written::Text)),
                    always(
                        "updates",
                        Shape::List {
                            element: Box::new(update),
                        },
                    ),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![
                level_now(Condition::Always, "every level"),
                level_now(
                    Condition::IsSide {
                        side: SideAt { out: 0, at: 0 },
                        is: Side::Sell,
                    },
                    "offers",
                ),
            ],
        }
    }

    fn update(side: &str, price: &str, quantity: Option<&str>) -> Node {
        let mut members = vec![("side", text(side)), ("price_level", text(price))];
        if let Some(quantity) = quantity {
            members.push(("new_quantity", text(quantity)));
        }
        object(members)
    }

    /// An output in a list's group is given once for each element, in order, and reads the
    /// group around it. A condition selects among the elements.
    #[test]
    fn an_output_is_given_for_each_group_of_its_scope() {
        let frame = object(vec![
            ("product_id", text("BTC-USD")),
            (
                "updates",
                array(vec![
                    update("bid", "101.5", Some("2")),
                    update("offer", "102", Some("0")),
                ]),
            ),
        ]);
        let all = established(updates(), &frame);
        // Every level, then the offers: two and one.
        assert!(all.given.len() == 3);
        let now = |side: Side, price: Q, qty: Q| VenueEntry::LevelNow {
            protocol: clob(),
            side,
            price,
            qty,
        };
        let (of_listing, first) = venue_entry(&all.given[0]);
        assert!(*of_listing == listing("BTC-USD"));
        assert!(*first == now(Side::Buy, ratio(Sign::Pos, 203, 2), Q::from_u64(2)));
        // A quantity of zero is a quantity that was said.
        let offer = now(Side::Sell, Q::from_u64(102), Q::zero());
        assert!(*venue_entry(&all.given[1]).1 == offer);
        assert!(*venue_entry(&all.given[2]).1 == offer);
        assert_eq!(all.given[2].occurrence.key.id.registry(), b"offers");
    }

    /// Where a part an entry needs is not said, the entry is not given there, and it is given
    /// where the part is said. Nothing stands in for the part.
    #[test]
    fn an_entry_is_given_where_what_it_needs_is_said() {
        let frame = object(vec![
            ("product_id", text("BTC-USD")),
            (
                "updates",
                array(vec![
                    update("bid", "101.5", None),
                    update("bid", "101", Some("4")),
                ]),
            ),
        ]);
        let all = established(updates(), &frame);
        assert!(all.given.len() == 1);
        let expected = VenueEntry::LevelNow {
            protocol: clob(),
            side: Side::Buy,
            price: Q::from_u64(101),
            qty: Q::from_u64(4),
        };
        assert!(*venue_entry(&all.given[0]).1 == expected);
        // A list with no elements has no groups, and an output there is given at none.
        let none = object(vec![
            ("product_id", text("BTC-USD")),
            ("updates", array(vec![])),
        ]);
        assert!(established(updates(), &none).given.is_empty());
    }

    /// A trade: a signed change is entered as the change it is, an expression is over what the
    /// frame says, and an optional part that is not said is none while the entry stands.
    #[test]
    fn a_trade_with_legs_and_a_change_of_a_level() {
        let leg = Group {
            shape: of(vec![
                always("instrument", key_in("asset", Written::Text)),
                always("qty", amount(Measure::SubjectQuantity)),
                member("price", Presence::MayBeNull, amount(Measure::SubjectPrice)),
            ]),
            instants: Vec::new(),
        };
        let negated = NumberSlot {
            inputs: vec![NumberAt { out: 0, at: 0 }],
            expr: ScalarExpr::Neg {
                a: Box::new(ScalarExpr::Input { name: 0 }),
            },
        };
        let written = Description {
            message: Group {
                shape: of(vec![
                    always("ticker", key_in("kalshi market", Written::Text)),
                    always("trade_id", key_in("kalshi trade", Written::Text)),
                    always("taker", sides("bid", "ask")),
                    always("price", amount(Measure::SubjectPrice)),
                    always("delta", amount(Measure::SubjectQuantity)),
                    always(
                        "legs",
                        Shape::List {
                            element: Box::new(leg),
                        },
                    ),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![
                Output {
                    scope: Vec::new(),
                    condition: Condition::Said {
                        place: Place::Number {
                            at: NumberAt { out: 0, at: 1 },
                        },
                    },
                    key: key("kalshi trade print", KeyAt { out: 0, at: 1 }, Vec::new()),
                    valid: Opt::None,
                    written: Template::Venue {
                        listing: NameSlot::At {
                            key: KeyAt { out: 0, at: 0 },
                        },
                        entry: VenueTemplate::Trade {
                            protocol: stated("protocol", "kalshi.clob"),
                            trade_id: CodeSlot::At {
                                key: KeyAt { out: 0, at: 1 },
                            },
                            aggressor_side: SideSlot::At {
                                side: SideAt { out: 0, at: 0 },
                            },
                            price: the_number(0, 0),
                            qty: the_number(0, 1),
                            legs: Opt::Some {
                                value: Legs {
                                    list: 0,
                                    each: LegSlots {
                                        instrument: NameSlot::At {
                                            key: KeyAt { out: 0, at: 0 },
                                        },
                                        signed_qty: negated,
                                        price: Opt::Some {
                                            value: the_number(0, 1),
                                        },
                                    },
                                },
                            },
                        },
                    },
                },
                Output {
                    scope: Vec::new(),
                    condition: Condition::Always,
                    key: key("kalshi book change", KeyAt { out: 0, at: 0 }, Vec::new()),
                    valid: Opt::None,
                    written: Template::Venue {
                        listing: NameSlot::At {
                            key: KeyAt { out: 0, at: 0 },
                        },
                        entry: VenueTemplate::LevelChange {
                            protocol: stated("protocol", "kalshi.clob"),
                            side: SideSlot::Stated { side: Side::Sell },
                            price: the_number(0, 0),
                            by: the_number(0, 1),
                        },
                    },
                },
            ],
        };
        let frame = object(vec![
            ("ticker", text("KXBTC")),
            ("trade_id", text("t-1")),
            ("taker", text("ask")),
            ("price", text("0.9600")),
            ("delta", text("-54.00")),
            (
                "legs",
                array(vec![object(vec![
                    ("instrument", text("KXBTC-YES")),
                    ("qty", text("54")),
                    ("price", Node::Null),
                ])]),
            ),
        ]);
        let all = established(written, &frame);
        assert!(all.given.len() == 2);
        match venue_entry(&all.given[0]).1 {
            VenueEntry::Trade {
                protocol: _,
                trade_id,
                aggressor_side,
                price,
                qty,
                legs,
            } => {
                assert!(*trade_id == Scoped::of(b"kalshi trade", b"t-1"));
                assert!(*aggressor_side == Side::Sell);
                assert!(*price == ratio(Sign::Pos, 96, 100));
                assert!(*qty == Q::from_u64(54).neg());
                let legs = match legs {
                    Opt::Some { value } => value,
                    Opt::None => panic!("the legs are said"),
                };
                assert!(legs.len() == 1);
                // The expression negated what the frame said, and the price it did not say is
                // none: it is not zero.
                assert!(legs[0].signed_qty == Q::from_u64(54).neg());
                assert!(matches!(legs[0].price, Opt::None));
            }
            _ => panic!("the first entry is the trade"),
        }
        // Kalshi's own example of a change: fifty-four fewer, entered as that.
        let change = VenueEntry::LevelChange {
            protocol: clob(),
            side: Side::Sell,
            price: ratio(Sign::Pos, 96, 100),
            by: Q::from_u64(54).neg(),
        };
        assert!(*venue_entry(&all.given[1]).1 == change);
    }
}
