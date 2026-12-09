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
    BasisAt, BasisSlot, Changes, CodeSlot, Condition, CountAt, CountSlot, DigestAt, DirectionAt,
    ExerciseTemplate, ExtentSlot, FlagAt, FlagSlot, InstantAt, IssuerTemplate, KeeperTemplate, Key,
    KeyAt, KeyPart, Legs, LevelSlots, Levels, NamePart, NameSlot, NamedSlot, NumberAt, NumberSlot,
    Output, ParamSlot, PartiesTemplate, Place, ProvisionSlot, ReportTemplate, SequenceSlot, SideAt,
    SideSlot, StatedDimension, TargetSlot, Template, TextAt, TextSlot, UnitSlot, ValueSlot,
    VenueTemplate, VersionSlot,
};
use crate::evidence::Carriage;
use crate::fit::{group_at, within, Scope, Values};
use crate::history::{
    BookExtent, BookLevel, DeskEntry, EntryKey, ExerciseEntry, FixBasis, IssuerEntry, KeeperEntry,
    LegDelivery, NamedNumber, Occurrence, PartiesEntry, ReportEntry, Reported, Side, VenueEntry,
    Written,
};
use crate::instant::UtcInstant;
use crate::name::{
    Agreement, Asset, Interest, Party, Protocol, Quantity, Role, Scoped, Source, State, Step,
};
use crate::num::{Mag, PosMag, PosQ, Sign, Q};
use crate::opt::Opt;
use crate::row::Row;
use crate::schema::{Digest, Param, ParamValue, PostingTarget, ProvisionId, SourceVersion};
use crate::text::Text;
use crate::unit::{Denominator, Dimension, UnitSpec};

/// One thing a message establishes: an occurrence in a mechanism's log, the instant it is valid
/// at where the message says one, the frame's place among its writer's deliveries where the row
/// says where the frame states it and the frame states it, and how the stream it came on states
/// the later changes of what it states whole, where its output says.
pub struct Given {
    pub occurrence: Occurrence,
    pub valid: Opt<UtcInstant>,
    pub sequence: Opt<Delivery>,
    pub changes: Opt<Carriage>,
}

/// A frame's place among its writer's deliveries on its stream: the subscription it is delivered
/// on, where its writer delivers by subscription, and its number, where its writer numbers them.
#[derive(Clone, PartialEq, Eq)]
pub struct Delivery {
    pub subscription: Opt<Mag>,
    pub number: Opt<Mag>,
}

/// One coordinate of a frame's place among its writer's deliveries, as its row asks for it: not
/// asked for, said, or asked for and not said.
enum Coordinate {
    NotAsked,
    Said { value: Mag },
    Unsaid,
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
    held.is_some()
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

/// Whether a number is said, and is zero exactly where `is` is true.
fn is_this_zero(held: Option<Q>, is: bool) -> bool {
    match held {
        Some(value) => value.is_zero() == is,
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
        Condition::IsZero { number, is } => is_this_zero(number_at(env, *number), *is),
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

/// The code a name or a reference is: a key binding's, the one the row states, or the unit's
/// credential in the slot's registry.
fn code_of_name(slot: &NameSlot, env: &[Values]) -> Option<Scoped> {
    match slot {
        NameSlot::At { key } => key_at(env, *key),
        NameSlot::Stated { code } => Some(Scoped::of(code.registry.bytes(), code.code.bytes())),
        NameSlot::Credential { registry } => credential_in(registry, env),
        NameSlot::Parts { registry, parts } => parts_code(registry, parts, env),
    }
}

/// The unit's credential, as a code in a registry, where the record carries one. It is bound to
/// the root group, which is the outermost of the groups read.
fn credential_in(registry: &Text, env: &[Values]) -> Option<Scoped> {
    match &group_at(env, env.len() - 1).credential {
        Opt::Some { value } => Some(Scoped::of(registry.bytes(), value.bytes())),
        Opt::None => None,
    }
}

/// What one part of a name made of parts gives, as the name slot of its kind gives it.
fn part_code(part: &NamePart, env: &[Values]) -> Option<Scoped> {
    match part {
        NamePart::At { key } => key_at(env, *key),
        NamePart::Stated { code } => Some(Scoped::of(code.registry.bytes(), code.code.bytes())),
        NamePart::Credential { registry } => credential_in(registry, env),
    }
}

/// A name made of parts, in its registry: each part's bytes after their length, where every
/// part is said.
fn parts_code(registry: &Text, parts: &[NamePart], env: &[Values]) -> Option<Scoped> {
    let mut so_far = Some(Vec::new());
    let mut i: usize = 0;
    while i < parts.len() {
        so_far = and_part(so_far, part_code(&parts[i], env));
        i += 1;
    }
    in_registry(registry, so_far)
}

fn in_registry(registry: &Text, identifier: Option<Vec<u8>>) -> Option<Scoped> {
    match identifier {
        Some(bytes) => Some(Scoped::of(registry.bytes(), &bytes)),
        None => None,
    }
}

/// Whether the record carries the credential that authenticated the unit.
fn credential_said(env: &[Values]) -> bool {
    match &group_at(env, env.len() - 1).credential {
        Opt::Some { value: _ } => true,
        Opt::None => false,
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

fn optional_side_of(slot: &Opt<SideSlot>, env: &[Values]) -> Opt<Side> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => match side_of(value, env) {
            Some(side) => Opt::Some { value: side },
            None => Opt::None,
        },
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

const DIGITS: [u8; 10] = *b"0123456789";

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

/// An identifier so far, and one more part's bytes, where both are said.
fn and_bytes(so_far: Option<Vec<u8>>, part: Option<Vec<u8>>) -> Option<Vec<u8>> {
    match both_said(so_far, part) {
        Some(pair) => Some(with_part(pair.left, &pair.right)),
        None => None,
    }
}

/// Bytes so far, and more after them.
fn with_bytes(so_far: Vec<u8>, more: &[u8]) -> Vec<u8> {
    let mut out = so_far;
    let mut i: usize = 0;
    while i < more.len() {
        out.push(more[i]);
        i += 1;
    }
    out
}

/// A magnitude's last decimal digit, and the magnitude over ten.
struct DigitStep {
    digit: u8,
    rest: Mag,
}

/// The decimal digit of a number under ten, counted up from `0`.
fn digit_of(value: u64) -> u8 {
    let mut digit: u8 = b'0';
    let mut at: u64 = 0;
    while at < value {
        digit += 1;
        at += 1;
    }
    digit
}

/// The decimal digit of a remainder under ten.
fn digit_of_rem(rem: &Mag) -> u8 {
    match rem {
        Mag::Small { value } => digit_of(*value),
        Mag::Wide { .. } => b'0',
    }
}

fn digit_step(of: &Mag, ten: &PosMag) -> DigitStep {
    let parts = of.div_rem(ten);
    DigitStep {
        digit: digit_of_rem(&parts.rem),
        rest: parts.quot,
    }
}

/// A magnitude's decimal digits, most significant first: one digit for zero.
fn decimal_of(magnitude: &Mag) -> Vec<u8> {
    let ten = PosMag::after(&Mag::from_u64(9));
    let first = digit_step(magnitude, &ten);
    let mut backwards: Vec<u8> = Vec::new();
    backwards.push(first.digit);
    let mut rest = first.rest;
    while !rest.is_zero() {
        let step = digit_step(&rest, &ten);
        backwards.push(step.digit);
        rest = step.rest;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut left: usize = backwards.len();
    while left > 0 {
        left -= 1;
        out.push(backwards[left]);
    }
    out
}

fn sign_bytes(sign: Sign) -> Vec<u8> {
    match sign {
        Sign::Pos => Vec::new(),
        Sign::Neg => with_bytes(Vec::new(), b"-"),
    }
}

/// A number's bytes as a key's part: `-` where it is below zero, then its numerator in lowest
/// terms, `/` and its denominator, each in decimal; `0` for zero. One value is one part, however
/// a frame writes it.
fn number_bytes(value: &Q) -> Vec<u8> {
    match value {
        Q::Zero => with_bytes(Vec::new(), b"0"),
        Q::Of { sign, size } => {
            let signed = sign_bytes(*sign);
            let numerator = with_bytes(signed, &decimal_of(size.numer().as_mag()));
            let over = with_bytes(numerator, b"/");
            with_bytes(over, &decimal_of(size.denom().as_mag()))
        }
    }
}

/// A key part's bytes, where what it reads is said: a key binding's as the frame writes them, a
/// number's as its value.
fn part_bytes(part: &KeyPart, env: &[Values]) -> Option<Vec<u8>> {
    match part {
        KeyPart::At { key } => match key_at(env, *key) {
            Some(scoped) => Some(with_bytes(Vec::new(), scoped.code())),
            None => None,
        },
        KeyPart::Number { slot } => match number_of(slot, env) {
            Some(value) => Some(number_bytes(&value)),
            None => None,
        },
    }
}

/// A key's identifier, where each of its parts is said.
fn identifier(key: &Key, env: &[Values]) -> Option<Vec<u8>> {
    let mut so_far = and_part(Some(Vec::new()), key_at(env, key.first));
    let mut i: usize = 0;
    while i < key.more.len() {
        so_far = and_bytes(so_far, part_bytes(&key.more[i], env));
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

fn level_of(each: &LevelSlots, inner: &[Values]) -> Option<BookLevel> {
    match both_said(number_of(&each.price, inner), number_of(&each.qty, inner)) {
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
    when: &Condition,
    each: &LevelSlots,
    env: &[Values],
    element: &Scope,
) -> Option<Vec<BookLevel>> {
    let inner = within(env, &element.values);
    if holds(when, &inner) {
        match both_said(so_far, level_of(each, &inner)) {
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

fn levels_in(
    when: &Condition,
    each: &LevelSlots,
    env: &[Values],
    elements: &[Scope],
) -> Option<Vec<BookLevel>> {
    let mut so_far: Option<Vec<BookLevel>> = Some(Vec::new());
    let mut i: usize = 0;
    while i < elements.len() {
        so_far = and_level(so_far, when, each, env, &elements[i]);
        i += 1;
    }
    so_far
}

/// One side's levels: where the row reads them from a list, the list is said and each level in it
/// is; where it reads the side's best level alone, that level, as `best_level` takes it.
fn levels_of(levels: &Levels, env: &[Values], own: &Scope) -> Option<Vec<BookLevel>> {
    match levels {
        Levels::List { list, when, each } => listed_levels(*list, when, each, env, own),
        Levels::One { when, level } => best_level(holds(when, env), level_of(level, env)),
    }
}

/// The levels of a list of the output's group, where the list is said and each level in it is.
fn listed_levels(
    list: usize,
    when: &Condition,
    each: &LevelSlots,
    env: &[Values],
    own: &Scope,
) -> Option<Vec<BookLevel>> {
    match &own.lists[list] {
        Opt::None => None,
        Opt::Some { value } => levels_in(when, each, env, value),
    }
}

/// A side stated by its best level alone: no level where the row's condition does not hold;
/// otherwise its best level, as `best_side` takes it, and not said where the level's price or
/// quantity is not.
fn best_level(stated: bool, level: Option<BookLevel>) -> Option<Vec<BookLevel>> {
    if stated {
        match level {
            Some(level) => side_of_best(level),
            None => None,
        }
    } else {
        Some(Vec::new())
    }
}

/// A side whose best level is this one.
fn side_of_best(level: BookLevel) -> Option<Vec<BookLevel>> {
    let below = level.qty.is_negative();
    let rests = level.qty.is_positive();
    best_side(level, below, rests)
}

/// A side by its best level: the level where it rests something; no level where no contract
/// rests at the best price, since then none rests on the side at any price; and not said where
/// the level would rest less than nothing, which no book holds.
fn best_side(level: BookLevel, below: bool, rests: bool) -> Option<Vec<BookLevel>> {
    if below {
        None
    } else if rests {
        Some(with_level(Vec::new(), level))
    } else {
        Some(Vec::new())
    }
}

/// These levels and one more. A list of known length is built by pushes: `vec!` with elements
/// reaches the extracted model as a type it has no definition of.
fn with_level(levels: Vec<BookLevel>, level: BookLevel) -> Vec<BookLevel> {
    let mut out = levels;
    out.push(level);
    out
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

// The slots an entry's table names (`table.rs`), each read where what it reads is said.

fn text_at(env: &[Values], place: TextAt) -> Option<Text> {
    match &group_at(env, place.out).texts[place.at] {
        Opt::Some { value } => Some(value.clone()),
        Opt::None => None,
    }
}

fn basis_at(env: &[Values], place: BasisAt) -> Option<FixBasis> {
    match &group_at(env, place.out).bases[place.at] {
        Opt::Some { value } => Some(*value),
        Opt::None => None,
    }
}

fn digest_at(env: &[Values], place: DigestAt) -> Option<Digest> {
    match &group_at(env, place.out).digests[place.at] {
        Opt::Some { value } => Some(value.clone()),
        Opt::None => None,
    }
}

fn agreement_or_none(code: Option<Scoped>) -> Opt<Agreement> {
    match code {
        Some(code) => Opt::Some {
            value: Agreement::of(code),
        },
        None => Opt::None,
    }
}

fn interest_or_none(code: Option<Scoped>) -> Opt<Interest> {
    match code {
        Some(code) => Opt::Some {
            value: Interest::of(code),
        },
        None => Opt::None,
    }
}

fn role_or_none(code: Option<Scoped>) -> Opt<Role> {
    match code {
        Some(code) => Opt::Some {
            value: Role::of(code),
        },
        None => Opt::None,
    }
}

fn optional_agreement_of(slot: &Opt<NameSlot>, env: &[Values]) -> Opt<Agreement> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => agreement_or_none(code_of_name(value, env)),
    }
}

fn optional_interest_of(slot: &Opt<NameSlot>, env: &[Values]) -> Opt<Interest> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => interest_or_none(code_of_name(value, env)),
    }
}

fn optional_role_of(slot: &Opt<NameSlot>, env: &[Values]) -> Opt<Role> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => role_or_none(code_of_name(value, env)),
    }
}

/// What was said, or none: how an optional part holds a reading.
fn or_none<T>(said: Option<T>) -> Opt<T> {
    match said {
        Some(value) => Opt::Some { value },
        None => Opt::None,
    }
}

fn optional_code_of(slot: &Opt<CodeSlot>, env: &[Values]) -> Opt<Scoped> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => or_none(code_of(value, env)),
    }
}

fn flag_of(slot: &FlagSlot, env: &[Values]) -> Option<bool> {
    match slot {
        FlagSlot::At { flag } => flag_at(env, *flag),
        FlagSlot::Stated { flag } => Some(*flag),
    }
}

fn optional_flag_of(slot: &Opt<FlagSlot>, env: &[Values]) -> Opt<bool> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => or_none(flag_of(value, env)),
    }
}

/// How far a book's statement reaches, as its row states.
fn extent_of(slot: &ExtentSlot) -> BookExtent {
    match slot {
        ExtentSlot::Stated { extent } => *extent,
    }
}

fn basis_of(slot: &BasisSlot, env: &[Values]) -> Option<FixBasis> {
    match slot {
        BasisSlot::At { basis } => basis_at(env, *basis),
        BasisSlot::Stated { basis } => Some(*basis),
    }
}

fn optional_basis_of(slot: &Opt<BasisSlot>, env: &[Values]) -> Opt<FixBasis> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => or_none(basis_of(value, env)),
    }
}

fn text_of(slot: &TextSlot, env: &[Values]) -> Option<Text> {
    match slot {
        TextSlot::At { at } => text_at(env, *at),
        TextSlot::Stated { stated } => Some(stated.clone()),
    }
}

fn optional_text_of(slot: &Opt<TextSlot>, env: &[Values]) -> Opt<Text> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => or_none(text_of(value, env)),
    }
}

fn asset_dimension(code: Option<Scoped>) -> Option<Dimension> {
    match code {
        Some(code) => Some(Dimension::Asset {
            asset: Asset::of(code),
        }),
        None => None,
    }
}

/// A stated dimension, with its asset named where it is one: by the row, or by a key that is
/// said.
fn dimension_of(stated: &StatedDimension, env: &[Values]) -> Option<Dimension> {
    match stated {
        StatedDimension::Asset { asset } => asset_dimension(code_of_name(asset, env)),
        StatedDimension::Nanoseconds => Some(Dimension::Nanoseconds),
        StatedDimension::Ratio => Some(Dimension::Ratio),
        StatedDimension::Probability => Some(Dimension::Probability),
        StatedDimension::Count => Some(Dimension::Count),
    }
}

fn per(under: Option<Dimension>) -> Option<Denominator> {
    match under {
        Some(dimension) => Some(Denominator::Of { dimension }),
        None => None,
    }
}

fn denominator_of(stated: &Opt<StatedDimension>, env: &[Values]) -> Option<Denominator> {
    match stated {
        Opt::None => Some(Denominator::One),
        Opt::Some { value } => per(dimension_of(value, env)),
    }
}

/// The unit an entry carries: the row's stated dimensions, at a scale of one. The scale of what
/// was written is the binding's, and the quantity it gave is already in whole units.
fn unit_of(slot: &UnitSlot, env: &[Values]) -> Option<UnitSpec> {
    match both_said(
        dimension_of(&slot.numerator, env),
        denominator_of(&slot.denominator, env),
    ) {
        Some(said) => Some(UnitSpec::of(said.left, said.right, PosQ::one())),
        None => None,
    }
}

fn provision_of(slot: &ProvisionSlot, env: &[Values]) -> Option<ProvisionId> {
    match both_said(code_of_name(&slot.source, env), text_of(&slot.locator, env)) {
        Some(said) => Some(ProvisionId {
            source: Source::of(said.left),
            locator: said.right,
        }),
        None => None,
    }
}

fn encumbrance_for(purpose: Option<ProvisionId>) -> Option<PostingTarget> {
    match purpose {
        Some(purpose) => Some(PostingTarget::Encumbrance { purpose }),
        None => None,
    }
}

fn target_of(slot: &TargetSlot, env: &[Values]) -> Option<PostingTarget> {
    match slot {
        TargetSlot::Balance => Some(PostingTarget::Balance),
        TargetSlot::Encumbrance { purpose } => encumbrance_for(provision_of(purpose, env)),
    }
}

fn version_of(slot: &VersionSlot, env: &[Values]) -> Option<SourceVersion> {
    match both_said(code_of_name(&slot.source, env), digest_at(env, slot.digest)) {
        Some(said) => Some(SourceVersion {
            source: Source::of(said.left),
            digest: said.right,
        }),
        None => None,
    }
}

/// The named numbers so far, and this one where its name and its number are said.
fn and_named(so_far: Vec<NamedNumber>, slot: &NamedSlot, env: &[Values]) -> Vec<NamedNumber> {
    match both_said(
        code_of_name(&slot.quantity, env),
        number_of(&slot.value, env),
    ) {
        Some(said) => {
            let mut held = so_far;
            held.push(NamedNumber {
                quantity: Quantity::of(said.left),
                value: said.right,
            });
            held
        }
        None => so_far,
    }
}

/// A step's named numbers: those of the row's list that the message says.
fn named_of(named: &[NamedSlot], env: &[Values]) -> Vec<NamedNumber> {
    let mut held: Vec<NamedNumber> = Vec::new();
    let mut i: usize = 0;
    while i < named.len() {
        held = and_named(held, &named[i], env);
        i += 1;
    }
    held
}

fn state_or_none(code: Option<Scoped>) -> Opt<State> {
    match code {
        Some(code) => Opt::Some {
            value: State::of(code),
        },
        None => Opt::None,
    }
}

fn optional_state_of(slot: &Opt<NameSlot>, env: &[Values]) -> Opt<State> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => state_or_none(code_of_name(value, env)),
    }
}

/// What a parameter holds, where what its slot reads is said.
fn value_of(slot: &ValueSlot, env: &[Values]) -> Option<ParamValue> {
    match slot {
        ValueSlot::Number { value } => match number_of(value, env) {
            Some(value) => Some(ParamValue::Scalar { value }),
            None => None,
        },
        ValueSlot::Instant { at } => match instant_at(env, *at) {
            Some(value) => Some(ParamValue::Instant { value }),
            None => None,
        },
        ValueSlot::Asset { asset } => match code_of_name(asset, env) {
            Some(code) => Some(ParamValue::Asset {
                asset: Asset::of(code),
            }),
            None => None,
        },
        ValueSlot::Quantity { quantity } => match code_of_name(quantity, env) {
            Some(code) => Some(ParamValue::Quantity {
                quantity: Quantity::of(code),
            }),
            None => None,
        },
        ValueSlot::Flag { flag } => match flag_of(flag, env) {
            Some(value) => Some(ParamValue::Flag { value }),
            None => None,
        },
        ValueSlot::Agreement { agreement } => match code_of_name(agreement, env) {
            Some(code) => Some(ParamValue::Agreement {
                agreement: Agreement::of(code),
            }),
            None => None,
        },
        ValueSlot::Source { source } => match code_of_name(source, env) {
            Some(code) => Some(ParamValue::Source {
                source: Source::of(code),
            }),
            None => None,
        },
        ValueSlot::Inline { source, text } => {
            match both_said(code_of_name(source, env), text_of(text, env)) {
                Some(said) => Some(ParamValue::Inline {
                    source: Source::of(said.left),
                    text: said.right,
                }),
                None => None,
            }
        }
    }
}

/// The parameters so far, and this one where its name and what it holds are said.
fn and_param(so_far: Vec<Param>, slot: &ParamSlot, env: &[Values]) -> Vec<Param> {
    match both_said(
        code_of_name(&slot.quantity, env),
        value_of(&slot.value, env),
    ) {
        Some(said) => {
            let mut held = so_far;
            held.push(Param {
                quantity: Quantity::of(said.left),
                value: said.right,
            });
            held
        }
        None => so_far,
    }
}

/// An entry's parameters: those of the row's list that the message says.
fn params_of(params: &[ParamSlot], env: &[Values]) -> Vec<Param> {
    let mut held: Vec<Param> = Vec::new();
    let mut i: usize = 0;
    while i < params.len() {
        held = and_param(held, &params[i], env);
        i += 1;
    }
    held
}

// The builder of each entry, generated from its table in `table.rs`: the entry where every slot
// it needs is said.
venue_entries!(built_of);
report_entries!(built_of);
exercise_entries!(built_of);
keeper_entries!(built_of);
issuer_entries!(built_of);
parties_entries!(built_of);

fn written_of(written: &Template, env: &[Values], own: &Scope) -> Option<Written> {
    match written {
        Template::Publisher {
            party,
            quantity,
            entry,
        } => match both_said(
            both_said(code_of_name(party, env), code_of_name(quantity, env)),
            report_of(entry, env, own),
        ) {
            Some(said) => Some(Written::Publisher {
                party: Party::of(said.left.left),
                quantity: Quantity::of(said.left.right),
                entry: said.right,
            }),
            None => None,
        },
        Template::Power {
            agreement,
            provision,
            entry,
        } => match both_said(
            both_said(code_of_name(agreement, env), provision_of(provision, env)),
            exercise_of(entry, env, own),
        ) {
            Some(said) => Some(Written::Power {
                agreement: Agreement::of(said.left.left),
                provision: said.left.right,
                entry: said.right,
            }),
            None => None,
        },
        Template::Venue { listing, entry } => {
            match both_said(code_of_name(listing, env), venue_entry_of(entry, env, own)) {
                Some(said) => Some(Written::Venue {
                    listing: Agreement::of(said.left),
                    entry: said.right,
                }),
                None => None,
            }
        }
        Template::Keeper { account, entry } => {
            match both_said(code_of_name(account, env), keeper_entry_of(entry, env, own)) {
                Some(said) => Some(Written::Keeper {
                    account: Agreement::of(said.left),
                    entry: said.right,
                }),
                None => None,
            }
        }
        Template::Issuer { source, entry } => {
            match both_said(code_of_name(source, env), issuer_entry_of(entry, env, own)) {
                Some(said) => Some(Written::Issuer {
                    source: Source::of(said.left),
                    entry: said.right,
                }),
                None => None,
            }
        }
        Template::Parties { agreement, entry } => {
            match both_said(
                code_of_name(agreement, env),
                parties_entry_of(entry, env, own),
            ) {
                Some(said) => Some(Written::Parties {
                    agreement: Agreement::of(said.left),
                    entry: said.right,
                }),
                None => None,
            }
        }
    }
}

/// The frame's place among its writer's deliveries, where the row says where the frame states it:
/// the subscription it is delivered on and its number, each where the row says the frame states
/// it. A frame that does not state a coordinate its row says it states has no place a law can
/// follow.
fn sequence_of(slot: &Opt<SequenceSlot>, env: &[Values]) -> Opt<Delivery> {
    match slot {
        Opt::None => Opt::None,
        Opt::Some { value } => delivery_from(
            coordinate_of(env, &value.subscription),
            coordinate_of(env, &value.number),
        ),
    }
}

fn coordinate_of(env: &[Values], at: &Opt<CountAt>) -> Coordinate {
    match at {
        Opt::None => Coordinate::NotAsked,
        Opt::Some { value } => match count_at(env, *value) {
            Some(count) => Coordinate::Said { value: count },
            None => Coordinate::Unsaid,
        },
    }
}

fn delivery_from(subscription: Coordinate, number: Coordinate) -> Opt<Delivery> {
    match subscription {
        Coordinate::Unsaid => Opt::None,
        Coordinate::NotAsked => delivery_numbered(Opt::None, number),
        Coordinate::Said { value } => delivery_numbered(Opt::Some { value }, number),
    }
}

fn delivery_numbered(subscription: Opt<Mag>, number: Coordinate) -> Opt<Delivery> {
    match number {
        Coordinate::Unsaid => Opt::None,
        Coordinate::NotAsked => Opt::Some {
            value: Delivery {
                subscription,
                number: Opt::None,
            },
        },
        Coordinate::Said { value } => Opt::Some {
            value: Delivery {
                subscription,
                number: Opt::Some { value },
            },
        },
    }
}

/// How an output says the stream that delivers it states the later changes of what it states
/// whole, without the passages that say so, which stay with its description.
fn carriage_of(changes: &Opt<Changes>) -> Opt<Carriage> {
    match changes {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: carriage_stated(value),
        },
    }
}

fn carriage_stated(changes: &Changes) -> Carriage {
    match changes {
        Changes::Every { by: _ } => Carriage::Every,
        Changes::Conflated { step, by: _ } => Carriage::Conflated { step: step.clone() },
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
                    sequence: sequence_of(&output.sequence, env),
                    changes: carriage_of(&output.changes),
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
            Opt::Some { value } => given_in(output, depth + 1, &env, value, 0, value.len(), so_far),
        }
    } else {
        given_at(output, &env, here, so_far)
    }
}

/// What an output gives under the elements of a list from `from` up to `to`, each after those
/// before it: the one where there is one, and otherwise each half in turn, so how far this
/// recurses is the logarithm of how many there are, and a list may be as long as its writer makes
/// it.
fn given_in(
    output: &Output,
    depth: usize,
    around: &[Values],
    elements: &[Scope],
    from: usize,
    to: usize,
    so_far: Vec<Given>,
) -> Vec<Given> {
    if from < to {
        if to - from == 1 {
            given_under(output, depth, around, &elements[from], so_far)
        } else {
            let middle = from + (to - from) / 2;
            let before = given_in(output, depth, around, elements, from, middle, so_far);
            given_in(output, depth, around, elements, middle, to, before)
        }
    } else {
        so_far
    }
}

/// Whether a request asks nothing a law can read. Either the origin answers it for no one,
/// since it requires the frame to be authenticated and the frame goes under no credential. Or
/// its row names the account the origin acts for, and the frame does not say it.
fn asks_nothing(
    request: &crate::description::Request,
    account: &Opt<Agreement>,
    env: &[Values],
) -> bool {
    if request.authenticated {
        if credential_said(env) {
            account_unsaid(&request.account, account)
        } else {
            true
        }
    } else {
        account_unsaid(&request.account, account)
    }
}

/// Whether a row names the account its request acts for, and the frame, with the credential it
/// goes under, does not say it.
fn account_unsaid(slot: &Opt<NameSlot>, said: &Opt<Agreement>) -> bool {
    match slot {
        Opt::None => false,
        Opt::Some { value: _ } => !is_said(said),
    }
}

/// What a frame the desk sends asks of its origin, where its row says what its frames ask: the
/// one step of one protocol the row names, with each part the frame says. A part the frame does
/// not say is not said, and the request is given all the same, since it is the frame's: the
/// claim's law reads what it needs of it. There are two exceptions, and each asks nothing a law
/// can read. A frame of an operation the origin requires to be authenticated, sent under no
/// credential, is answered for no one. And where the row names the account the origin acts for,
/// a frame that does not say it asks for no account the origin acts for, and no agreement's
/// terms apply to it.
pub fn requested(described: &Row, bound: &Scope) -> Option<DeskEntry> {
    match &described.written().request {
        Opt::None => None,
        Opt::Some { value } => {
            let around: Vec<Values> = Vec::new();
            let env = within(&around, &bound.values);
            let account = optional_agreement_of(&value.account, &env);
            if asks_nothing(value, &account, &env) {
                None
            } else {
                Some(DeskEntry::Requested {
                    protocol: Protocol::of(Scoped::of(
                        value.protocol.registry.bytes(),
                        value.protocol.code.bytes(),
                    )),
                    step: Step::of(Scoped::of(
                        value.step.registry.bytes(),
                        value.step.code.bytes(),
                    )),
                    interest: optional_interest_of(&value.interest, &env),
                    account,
                    listing: optional_agreement_of(&value.listing, &env),
                    side: optional_side_of(&value.side, &env),
                    fields: named_of(&value.fields, &env),
                    terms: params_of(&value.terms, &env),
                })
            }
        }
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
        Additional, BasisAt, BasisSlot, Binding, Choice, Citation, Code, CodeSlot, Condition,
        Description, ExerciseTemplate, ExtentSlot, FlagAt, FlagSlot, Group, Instant, InstantAt,
        KeeperTemplate, Key, KeyAt, KeyPart, LegSlots, Legs, LevelSlots, Levels, Made, Measure,
        NamePart, NameSlot, NamedSlot, NumberAt, NumberSlot, Output, ParamSlot, Part, Place,
        Presence, ProvisionSlot, ReportTemplate, Shape, SideAt, SideSlot, StatedDimension,
        Template, TextAt, TextSlot, Token, UnitSlot, ValueSlot, VenueTemplate, Written,
    };
    use crate::fit::{fit, Fitted};
    use crate::history::{
        BookExtent, BookLevel, ExerciseEntry, FixBasis, KeeperEntry, Reported, Side, VenueEntry,
        Written as Entry,
    };
    use crate::instant::Precision;
    use crate::name::{Agreement, Asset, Protocol, Quantity, Scoped, State};
    use crate::num::{Int, Mag, PosMag, PosQ, Sign, Q};
    use crate::opt::Opt;
    use crate::row::compile;
    use crate::schema::{ByteSpan, Digest, Param, ParamValue};
    use crate::text::Text;
    use crate::tree::{Member, Node};
    use crate::unit::{Denominator, Dimension, UnitSpec};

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
            unbound_text: false,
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

    fn key(registry: &str, first: KeyAt, more: Vec<KeyPart>) -> Key {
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
        match fit(&row, frame, &Opt::None) {
            Fitted::As { scope } => All {
                given: establish(&row, &scope).entries,
            },
            Fitted::Not { .. } => panic!("the frame is not as described"),
        }
    }

    fn venue_entry(given: &Given) -> (&Agreement, &VenueEntry) {
        match &given.occurrence.written {
            Entry::Venue { listing, entry } => (listing, entry),
            Entry::Publisher { .. }
            | Entry::Power { .. }
            | Entry::Rail { .. }
            | Entry::Keeper { .. }
            | Entry::Issuer { .. }
            | Entry::Parties { .. } => panic!("the entry is a venue's"),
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
        Levels::List {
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
            request: Opt::None,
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
                changes: Opt::None,
                sequence: Opt::None,
                by: vec![passage()],
                scope: Vec::new(),
                condition: Condition::Always,
                // The ticker is the second key the root binds, after the subscription's.
                key: key(
                    "kalshi book snapshot",
                    KeyAt { out: 0, at: 1 },
                    vec![KeyPart::At {
                        key: KeyAt { out: 0, at: 0 },
                    }],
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
                        extent: ExtentSlot::Stated {
                            extent: BookExtent::Whole,
                        },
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
            extent: BookExtent::Whole,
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
            changes: Opt::None,
            sequence: Opt::None,
            by: vec![passage()],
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
            request: Opt::None,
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

    /// A test of a number against zero holds where the number is said and is zero exactly as the
    /// test asks: zero is zero, any other number is not, and a number not said is neither, so an
    /// output under the test is given for no frame that leaves the number out.
    #[test]
    fn a_number_is_zero_or_not_only_where_it_is_said() {
        use super::is_this_zero;
        let zero = || Some(crate::num::Q::zero());
        let one = || Some(crate::num::Q::from_u64(1));
        assert!(is_this_zero(zero(), true));
        assert!(!is_this_zero(zero(), false));
        assert!(is_this_zero(one(), false));
        assert!(!is_this_zero(one(), true));
        assert!(!is_this_zero(None, true), "unsaid is not zero");
        assert!(!is_this_zero(None, false), "unsaid is not other than zero");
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
        // A leg's quantity is an amount of the instrument the leg names, and its price is the
        // price of that instrument: each says so by the leg's own key.
        let its_instrument = || NameSlot::At {
            key: KeyAt { out: 0, at: 0 },
        };
        let leg = Group {
            shape: of(vec![
                always("instrument", key_in("asset", Written::Text)),
                always(
                    "qty",
                    amount(Measure::Stated {
                        numerator: StatedDimension::Asset {
                            asset: its_instrument(),
                        },
                        denominator: Opt::None,
                    }),
                ),
                member(
                    "price",
                    Presence::MayBeNull,
                    amount(Measure::PriceOf {
                        instrument: its_instrument(),
                    }),
                ),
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
            request: Opt::None,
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
                    changes: Opt::None,
                    sequence: Opt::None,
                    by: vec![passage()],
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
                    changes: Opt::None,
                    sequence: Opt::None,
                    by: vec![passage()],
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
            VenueEntry::BookSnapshot { .. }
            | VenueEntry::LevelNow { .. }
            | VenueEntry::LevelChange { .. }
            | VenueEntry::RowInserted { .. }
            | VenueEntry::RowUpdated { .. }
            | VenueEntry::RowDeleted { .. }
            | VenueEntry::Fill { .. }
            | VenueEntry::InterestStep { .. }
            | VenueEntry::Refusal { .. }
            | VenueEntry::ListingTerms { .. }
            | VenueEntry::AgreementTerms { .. }
            | VenueEntry::Attestation { .. }
            | VenueEntry::InterestState { .. }
            | VenueEntry::Alias { .. }
            | VenueEntry::BookHidden { .. }
            | VenueEntry::RowsReset { .. } => panic!("the first entry is the trade"),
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

    fn dollars() -> UnitSlot {
        UnitSlot {
            numerator: StatedDimension::Asset {
                asset: stated("asset", "USD"),
            },
            denominator: Opt::None,
        }
    }

    /// A number in whole dollars.
    fn in_dollars() -> Measure {
        Measure::Stated {
            numerator: StatedDimension::Asset {
                asset: stated("asset", "USD"),
            },
            denominator: Opt::None,
        }
    }

    /// A number of the quantity of this name, of the entry's subject.
    fn named(registry: &str, name: &str) -> Measure {
        Measure::SubjectNamed {
            quantity: stated(registry, name),
        }
    }

    fn at_root(registry: &str, first: usize, written: Template) -> Output {
        Output {
            changes: Opt::None,
            sequence: Opt::None,
            by: vec![passage()],
            scope: Vec::new(),
            condition: Condition::Always,
            key: key(registry, KeyAt { out: 0, at: first }, Vec::new()),
            valid: Opt::None,
            written,
        }
    }

    /// One frame, read by four mechanisms' entries, each built by the one table: a keeper's
    /// attestation, a publisher's report of a code, a fix under a power, and a step of an
    /// interest whose named numbers are those the frame says.
    #[test]
    fn each_mechanism_s_entry_is_built_from_its_line_of_the_table() {
        let basis = |token: &str, symbol: FixBasis| Choice {
            token: Token::Text { bytes: held(token) },
            symbol,
        };
        let written = Description {
            request: Opt::None,
            message: Group {
                shape: of(vec![
                    always("account", key_in("account", Written::Text)),
                    always("balance", amount(in_dollars())),
                    always("status", key_in("milestone status", Written::Text)),
                    always(
                        "result",
                        Shape::Token {
                            read: Binding::Text,
                            also: vec![Binding::BasisOf {
                                table: vec![
                                    basis("yes", FixBasis::Nominal),
                                    basis("void", FixBasis::Fallback),
                                ],
                            }],
                            unsaid: Opt::None,
                        },
                    ),
                    always("value", amount(in_dollars())),
                    always("price", amount(named("quantity", "price"))),
                    member(
                        "count",
                        Presence::MayBeNull,
                        amount(named("quantity", "count")),
                    ),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![
                at_root(
                    "attested",
                    0,
                    Template::Keeper {
                        account: NameSlot::At {
                            key: KeyAt { out: 0, at: 0 },
                        },
                        entry: KeeperTemplate::Attestation {
                            projection: stated("quantity", "balance"),
                            asset: stated("asset", "USD"),
                            valuation_basis: stated("quantity", "cash"),
                            value: the_number(0, 0),
                            in_unit: dollars(),
                            prospective_act: Opt::None,
                        },
                    },
                ),
                at_root(
                    "reported",
                    1,
                    Template::Publisher {
                        party: stated("party", "a milestone provider"),
                        quantity: stated("quantity", "game status"),
                        entry: ReportTemplate::Code {
                            code: CodeSlot::At {
                                key: KeyAt { out: 0, at: 1 },
                            },
                            revises: Opt::None,
                        },
                    },
                ),
                at_root(
                    "fixed",
                    0,
                    Template::Power {
                        agreement: stated("kalshi market", "KXBTC"),
                        provision: ProvisionSlot {
                            source: stated("source", "a rulebook"),
                            locator: TextSlot::Stated {
                                stated: held("rule 7.1"),
                            },
                        },
                        entry: ExerciseTemplate::Fix {
                            value: the_number(0, 1),
                            in_unit: dollars(),
                            basis: Opt::Some {
                                value: BasisSlot::At {
                                    basis: BasisAt { out: 0, at: 0 },
                                },
                            },
                            preliminary: Opt::None,
                            revises: Opt::None,
                            result_label: Opt::Some {
                                value: TextSlot::At {
                                    at: TextAt { out: 0, at: 0 },
                                },
                            },
                        },
                    },
                ),
                at_root(
                    "stepped",
                    0,
                    Template::Venue {
                        listing: stated("kalshi market", "KXBTC"),
                        entry: VenueTemplate::InterestStep {
                            interest: stated("order", "o-1"),
                            protocol: stated("protocol", "kalshi.clob"),
                            step: stated("step", "resting"),
                            account: Opt::Some {
                                value: NameSlot::At {
                                    key: KeyAt { out: 0, at: 0 },
                                },
                            },
                            fields: vec![
                                NamedSlot {
                                    quantity: stated("quantity", "price"),
                                    value: the_number(0, 2),
                                },
                                NamedSlot {
                                    quantity: stated("quantity", "count"),
                                    value: the_number(0, 3),
                                },
                            ],
                            deadline: Opt::None,
                            causing_act: Opt::None,
                            spawned_interest: Opt::None,
                        },
                    },
                ),
            ],
        };
        let frame = object(vec![
            ("account", text("A1")),
            ("balance", text("12.50")),
            ("status", text("scheduled")),
            ("result", text("yes")),
            ("value", text("1.00")),
            ("price", text("0.42")),
            ("count", Node::Null),
        ]);
        let all = established(written, &frame);
        assert!(all.given.len() == 4);
        let usd = || Asset::of(Scoped::of(b"asset", b"USD"));
        let in_dollars = || {
            UnitSpec::of(
                Dimension::Asset { asset: usd() },
                Denominator::One,
                PosQ::one(),
            )
        };
        let account = Agreement::of(Scoped::of(b"account", b"A1"));
        let quantity = |name: &str| Quantity::of(Scoped::of(b"quantity", name.as_bytes()));

        let attested = Entry::Keeper {
            account: account.clone(),
            entry: KeeperEntry::Attestation {
                projection: quantity("balance"),
                asset: usd(),
                valuation_basis: quantity("cash"),
                value: ratio(Sign::Pos, 25, 2),
                unit: in_dollars(),
                prospective_act: Opt::None,
            },
        };
        assert!(all.given[0].occurrence.written == attested);

        // A status is one of its publisher's codes. It is not the number 1.
        match &all.given[1].occurrence.written {
            Entry::Publisher {
                party: _,
                quantity: _,
                entry,
            } => {
                let status = Scoped::of(b"milestone status", b"scheduled");
                assert!(entry.reported == Reported::Code { code: status });
            }
            Entry::Power { .. }
            | Entry::Venue { .. }
            | Entry::Rail { .. }
            | Entry::Keeper { .. }
            | Entry::Issuer { .. }
            | Entry::Parties { .. } => panic!("the second entry is a report"),
        }

        match &all.given[2].occurrence.written {
            Entry::Power {
                agreement: _,
                provision,
                entry,
            } => {
                assert!(provision.locator.is(b"rule 7.1"));
                let fixed = ExerciseEntry::Fix {
                    value: Q::one(),
                    unit: in_dollars(),
                    basis: Opt::Some {
                        value: FixBasis::Nominal,
                    },
                    // The message did not say whether the fix is preliminary.
                    preliminary: Opt::None,
                    revises: Opt::None,
                    result_label: Opt::Some { value: held("yes") },
                };
                assert!(*entry == fixed);
            }
            Entry::Publisher { .. }
            | Entry::Venue { .. }
            | Entry::Rail { .. }
            | Entry::Keeper { .. }
            | Entry::Issuer { .. }
            | Entry::Parties { .. } => panic!("the third entry is a fix"),
        }

        // The step holds the named numbers the frame says: the price, and not the count.
        match venue_entry(&all.given[3]).1 {
            VenueEntry::InterestStep {
                interest: _,
                protocol: _,
                step: _,
                account: of_account,
                fields,
                deadline: _,
                causing_act: _,
                spawned_interest: _,
            } => {
                assert!(*of_account == Opt::Some { value: account });
                assert!(fields.len() == 1);
                assert!(fields[0].quantity == quantity("price"));
                assert!(fields[0].value == ratio(Sign::Pos, 42, 100));
            }
            VenueEntry::BookSnapshot { .. }
            | VenueEntry::LevelNow { .. }
            | VenueEntry::LevelChange { .. }
            | VenueEntry::RowInserted { .. }
            | VenueEntry::RowUpdated { .. }
            | VenueEntry::RowDeleted { .. }
            | VenueEntry::Trade { .. }
            | VenueEntry::Fill { .. }
            | VenueEntry::Refusal { .. }
            | VenueEntry::ListingTerms { .. }
            | VenueEntry::AgreementTerms { .. }
            | VenueEntry::Attestation { .. }
            | VenueEntry::InterestState { .. }
            | VenueEntry::Alias { .. }
            | VenueEntry::BookHidden { .. }
            | VenueEntry::RowsReset { .. } => panic!("the fourth entry is a step"),
        }
    }

    /// A keeper's report of a balance in an account its key does not name alone, and a fix of
    /// the same number whose writer states no basis.
    fn credentialed_accounts() -> Description {
        Description {
            request: Opt::None,
            message: Group {
                shape: of(vec![
                    always("id", key_in("a keeper's report", Written::Text)),
                    member(
                        "subaccount",
                        Presence::MayBeLeftOut,
                        key_in("a venue's subaccount", Written::Text),
                    ),
                    always("balance", amount(in_dollars())),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![
                at_root(
                    "attested",
                    0,
                    Template::Keeper {
                        account: NameSlot::Parts {
                            registry: held("a venue's account"),
                            parts: vec![
                                NamePart::Credential {
                                    registry: held("a venue's credential"),
                                },
                                NamePart::At {
                                    key: KeyAt { out: 0, at: 1 },
                                },
                            ],
                        },
                        entry: KeeperTemplate::Attestation {
                            projection: stated("quantity", "balance"),
                            asset: stated("asset", "USD"),
                            valuation_basis: stated("quantity", "cash"),
                            value: the_number(0, 0),
                            in_unit: dollars(),
                            prospective_act: Opt::None,
                        },
                    },
                ),
                at_root(
                    "fixed",
                    0,
                    Template::Power {
                        agreement: stated("kalshi market", "KXBTC"),
                        provision: ProvisionSlot {
                            source: stated("source", "a rulebook"),
                            locator: TextSlot::Stated {
                                stated: held("rule 6.3"),
                            },
                        },
                        entry: ExerciseTemplate::Fix {
                            value: the_number(0, 0),
                            in_unit: dollars(),
                            basis: Opt::None,
                            preliminary: Opt::None,
                            revises: Opt::None,
                            result_label: Opt::None,
                        },
                    },
                ),
            ],
        }
    }

    /// The account is the credential and the subaccount the frame states, each part after its
    /// length: under one key, two subaccounts are two accounts, and a frame that leaves its
    /// subaccount out names no account, so its attestation is not given. The fix is given with
    /// its basis unsaid, never taken to be the nominal one.
    #[test]
    fn an_account_of_parts_and_a_basis_left_unsaid() {
        let row = compile(credentialed_accounts()).expect("the description is a row");
        let key = Opt::Some {
            value: held("a key's public identifier"),
        };
        let given = |frame: &Node| match fit(&row, frame, &key) {
            Fitted::As { scope } => establish(&row, &scope).entries,
            Fitted::Not { .. } => panic!("the frame is not as described"),
        };
        let account_of = |given: &[Given]| {
            given.iter().find_map(|one| {
                if let Entry::Keeper { account, entry: _ } = &one.occurrence.written {
                    Some(account.clone())
                } else {
                    None
                }
            })
        };
        let fixed_unsaid = |given: &[Given]| {
            given.iter().any(|one| {
                matches!(
                    &one.occurrence.written,
                    Entry::Power {
                        entry: ExerciseEntry::Fix {
                            basis: Opt::None,
                            ..
                        },
                        ..
                    }
                )
            })
        };
        let report = |id: &str, subaccount: Option<&str>| {
            let mut members = vec![("id", text(id))];
            if let Some(subaccount) = subaccount {
                members.push(("subaccount", text(subaccount)));
            }
            members.push(("balance", text("12.50")));
            given(&object(members))
        };
        let first = report("r-1", Some("0"));
        let second = report("r-2", Some("1"));
        let unnamed = report("r-3", None);
        let zeroth = Agreement::of(Scoped::of(
            b"a venue's account",
            b"25:a key's public identifier1:0",
        ));
        assert!(account_of(&first) == Some(zeroth));
        assert!(account_of(&second).is_some());
        assert!(account_of(&second) != account_of(&first));
        assert!(account_of(&unnamed).is_none());
        assert!(fixed_unsaid(&first) && fixed_unsaid(&unnamed));
    }

    /// What is no row: an output that cites no passage licensing what it establishes, and a name
    /// of no parts. The same description citing its passage and naming its account by two parts
    /// is one.
    #[test]
    fn an_output_cites_its_licence_and_a_name_has_parts() {
        assert!(compile(credentialed_accounts()).is_some());
        let mut uncited = credentialed_accounts();
        uncited.outputs[0].by = Vec::new();
        assert!(compile(uncited).is_none());
        let named_by = |parts: Vec<NamePart>| {
            let mut described = credentialed_accounts();
            if let Template::Keeper { account, entry: _ } = &mut described.outputs[0].written {
                *account = NameSlot::Parts {
                    registry: held("a venue's account"),
                    parts,
                };
            }
            described
        };
        assert!(compile(named_by(Vec::new())).is_none());
        let one = vec![NamePart::Credential {
            registry: held("a venue's credential"),
        }];
        assert!(compile(named_by(one)).is_some());
    }

    /// A product as a venue's catalog states it: a tick, a floor strike its source may leave
    /// out, its base asset, the name of its fee formula, whether its event's markets exclude
    /// one another, when it expires, the event it is listed in, and its trading state.
    fn product() -> Description {
        let param = |name: &str, value: ValueSlot| ParamSlot {
            quantity: stated("term", name),
            value,
        };
        let term = |name: &str| named("term", name);
        let seconds = Precision::of(PosMag::from_u64(1_000_000_000).expect("not zero"));
        Description {
            request: Opt::None,
            message: Group {
                shape: of(vec![
                    always("product_id", key_in("a venue's product", Written::Text)),
                    always("base", key_in("a venue's currency", Written::Text)),
                    always("fee_type", key_in("a venue's fee", Written::Text)),
                    always("status", key_in("a venue's status", Written::Text)),
                    always("quote_increment", amount(term("tick"))),
                    member(
                        "floor",
                        Presence::MayBeLeftOut,
                        amount(term("floor strike")),
                    ),
                    always("exclusive", token(Binding::Flag)),
                    always(
                        "expires",
                        token(Binding::Number {
                            written: Written::Number,
                            exponents: Exponents::None,
                            scale: PosQ::one(),
                            measure: Measure::Stated {
                                numerator: StatedDimension::Count,
                                denominator: Opt::None,
                            },
                            unbound_text: false,
                        }),
                    ),
                    always("event", key_in("a venue's event", Written::Text)),
                ]),
                instants: vec![Instant {
                    clock: Code {
                        registry: held("clock"),
                        code: held("a venue's clock"),
                    },
                    precision: seconds.clone(),
                    made: Made::Count {
                        count: NumberAt { out: 0, at: 2 },
                        step: seconds,
                    },
                }],
            },
            outputs: vec![Output {
                changes: Opt::None,
                sequence: Opt::None,
                by: vec![passage()],
                scope: Vec::new(),
                condition: Condition::Always,
                key: key(
                    "a venue's product terms",
                    KeyAt { out: 0, at: 0 },
                    Vec::new(),
                ),
                valid: Opt::None,
                written: Template::Venue {
                    listing: NameSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    entry: VenueTemplate::ListingTerms {
                        params: vec![
                            param(
                                "tick",
                                ValueSlot::Number {
                                    value: the_number(0, 0),
                                },
                            ),
                            param(
                                "floor strike",
                                ValueSlot::Number {
                                    value: the_number(0, 1),
                                },
                            ),
                            param(
                                "base asset",
                                ValueSlot::Asset {
                                    asset: NameSlot::At {
                                        key: KeyAt { out: 0, at: 1 },
                                    },
                                },
                            ),
                            param(
                                "fee formula",
                                ValueSlot::Quantity {
                                    quantity: NameSlot::At {
                                        key: KeyAt { out: 0, at: 2 },
                                    },
                                },
                            ),
                            param(
                                "mutually exclusive",
                                ValueSlot::Flag {
                                    flag: FlagSlot::At {
                                        flag: FlagAt { out: 0, at: 0 },
                                    },
                                },
                            ),
                            param(
                                "expiry",
                                ValueSlot::Instant {
                                    at: InstantAt { out: 0, at: 0 },
                                },
                            ),
                            param(
                                "event",
                                ValueSlot::Agreement {
                                    agreement: NameSlot::At {
                                        key: KeyAt { out: 0, at: 4 },
                                    },
                                },
                            ),
                        ],
                        trading_state: Opt::Some {
                            value: NameSlot::At {
                                key: KeyAt { out: 0, at: 3 },
                            },
                        },
                    },
                },
            }],
        }
    }

    fn product_frame(floor: Option<&str>) -> Node {
        let mut members = vec![
            ("product_id", text("BIT-24DEC26")),
            ("base", text("BTC")),
            ("fee_type", text("quadratic")),
            ("status", text("online")),
            ("quote_increment", text("5")),
            ("exclusive", Node::Flag { value: true }),
            ("expires", number("1798070400")),
            ("event", text("BIT-24DEC")),
        ];
        if let Some(floor) = floor {
            members.push(("floor", text(floor)));
        }
        object(members)
    }

    /// A listing's terms are the parameters its venue's message says, each as what it holds:
    /// a number, an asset, the name of a quantity, a flag, an instant, another agreement the
    /// listing is under. A parameter the message
    /// does not say is not among them, and the state of trading is said where the message says
    /// it.
    #[test]
    fn a_listing_s_terms_are_the_parameters_its_venue_says() {
        let term = |name: &str| Quantity::of(Scoped::of(b"term", name.as_bytes()));
        let terms_of = |frame: &Node| {
            let all = established(product(), frame);
            assert!(all.given.len() == 1);
            match venue_entry(&all.given[0]).1.clone() {
                VenueEntry::ListingTerms {
                    params,
                    legs,
                    trading_state,
                } => (params, legs, trading_state),
                VenueEntry::BookSnapshot { .. }
                | VenueEntry::LevelNow { .. }
                | VenueEntry::LevelChange { .. }
                | VenueEntry::RowInserted { .. }
                | VenueEntry::RowUpdated { .. }
                | VenueEntry::RowDeleted { .. }
                | VenueEntry::Trade { .. }
                | VenueEntry::Fill { .. }
                | VenueEntry::InterestStep { .. }
                | VenueEntry::Refusal { .. }
                | VenueEntry::Attestation { .. }
                | VenueEntry::InterestState { .. }
                | VenueEntry::Alias { .. }
                | VenueEntry::BookHidden { .. }
                | VenueEntry::RowsReset { .. }
                | VenueEntry::AgreementTerms { .. } => panic!("the entry is the listing's terms"),
            }
        };
        let (params, legs, trading_state) = terms_of(&product_frame(None));
        let said = [
            Param {
                quantity: term("tick"),
                value: ParamValue::Scalar {
                    value: Q::from_u64(5),
                },
            },
            Param {
                quantity: term("base asset"),
                value: ParamValue::Asset {
                    asset: Asset::of(Scoped::of(b"a venue's currency", b"BTC")),
                },
            },
            Param {
                quantity: term("fee formula"),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"a venue's fee", b"quadratic")),
                },
            },
            Param {
                quantity: term("mutually exclusive"),
                value: ParamValue::Flag { value: true },
            },
        ];
        // The floor strike its source left out is not a parameter of zero: it is not there.
        assert!(params.len() == 6);
        assert!(params[..4] == said);
        assert!(params[4].quantity == term("expiry"));
        let expiry = Int::of(Sign::Pos, Mag::from_u64(1_798_070_400_000_000_000));
        assert!(matches!(
            &params[4].value,
            ParamValue::Instant { value } if *value.ticks_ns() == expiry
        ));
        // The event it is listed in is another agreement, by its name: neither an asset nor a
        // quantity.
        let event = Param {
            quantity: term("event"),
            value: ParamValue::Agreement {
                agreement: Agreement::of(Scoped::of(b"a venue's event", b"BIT-24DEC")),
            },
        };
        assert!(params[5] == event);
        // No slot reads a listing's legs, so they are not said. That is not a listing of none.
        assert!(matches!(legs, Opt::None));
        let online = State::of(Scoped::of(b"a venue's status", b"online"));
        assert!(trading_state == Opt::Some { value: online });

        // Said, it is the second of them, where the row lists it.
        let (params, _, _) = terms_of(&product_frame(Some("0.25")));
        assert!(params.len() == 7);
        assert!(params[0] == said[0] && params[2] == said[1]);
        let floor = Param {
            quantity: term("floor strike"),
            value: ParamValue::Scalar {
                value: ratio(Sign::Pos, 1, 4),
            },
        };
        assert!(params[1] == floor);
    }

    /// A ticker is its venue's statement of quantities its own logs determine. Each is an
    /// attestation of its own, given from the frames that say it.
    #[test]
    fn a_venue_s_statement_of_a_quantity_of_its_logs_is_an_attestation() {
        let stated_of = |projection: &str, at: usize| Output {
            changes: Opt::None,
            sequence: Opt::None,
            by: vec![passage()],
            scope: Vec::new(),
            condition: Condition::Always,
            key: key(projection, KeyAt { out: 0, at: 0 }, Vec::new()),
            valid: Opt::None,
            written: Template::Venue {
                listing: NameSlot::At {
                    key: KeyAt { out: 0, at: 0 },
                },
                entry: VenueTemplate::Attestation {
                    projection: stated("a venue's statistic", projection),
                    value: the_number(0, at),
                },
            },
        };
        let ticker = || Description {
            request: Opt::None,
            message: Group {
                shape: of(vec![
                    always("market_ticker", key_in("kalshi market", Written::Text)),
                    member(
                        "price",
                        Presence::MayBeLeftOut,
                        amount(named("a venue's statistic", "last price")),
                    ),
                    always("volume", amount(named("a venue's statistic", "volume"))),
                ]),
                instants: Vec::new(),
            },
            outputs: vec![stated_of("last price", 0), stated_of("volume", 1)],
        };
        let statistic =
            |name: &str| Quantity::of(Scoped::of(b"a venue's statistic", name.as_bytes()));
        let quiet = object(vec![
            ("market_ticker", text("KXBTC")),
            ("volume", text("0")),
        ]);
        let all = established(ticker(), &quiet);
        // No trade yet, so no last price is said, and none is entered. A volume of zero is said.
        assert!(all.given.len() == 1);
        let (of_listing, entry) = venue_entry(&all.given[0]);
        assert!(*of_listing == listing("KXBTC"));
        let no_volume = VenueEntry::Attestation {
            projection: statistic("volume"),
            value: Q::zero(),
        };
        assert!(*entry == no_volume);

        let traded = object(vec![
            ("market_ticker", text("KXBTC")),
            ("price", text("0.42")),
            ("volume", text("7")),
        ]);
        let all = established(ticker(), &traded);
        assert!(all.given.len() == 2);
        let last = VenueEntry::Attestation {
            projection: statistic("last price"),
            value: ratio(Sign::Pos, 42, 100),
        };
        assert!(*venue_entry(&all.given[0]).1 == last);
    }
}
