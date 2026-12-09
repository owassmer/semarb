//! A row: the description of one kind of message, held as a fact.
//!
//! A `Description` is a proposal: plain data that anyone may put together, and so may be wrong
//! in ways a type cannot stop. It may name the third number of a group that binds two. It may
//! list a key twice, or a token twice in one table, so that one frame would have two readings.
//! A `Row` is a description of which none of that is so. It has one constructor, `compile`, and
//! what `compile` establishes is what lets everything after it be a total function:
//!
//! - **Every place is a place.** A place named by an instant is of a binding its group has, or
//!   one a group around it has. Fitting reads what was bound by place, and establishing will
//!   too, so neither has a case for a place that is not there.
//! - **A shape has one reading.** No object's shape has a key twice. No table has a token
//!   twice. No token is both in a binding's table and one of the tokens that mean its source
//!   has nothing to say.
//! - **An output is given somewhere, and reads what is there.** Each list of its scope's chain
//!   is a list of the group before it. Each place its condition, its key, its valid time and
//!   its slots name is a place of the group it is given in or of one around that; a slot read
//!   at each element of a list names places from the element's group. An expression reads only
//!   the inputs its slot gathers.
//! - **A number is of what its part of the entry takes.** A binding says what its field is in
//!   (a price of the subject, a quantity of it, an amount of an asset, a named quantity), and
//!   a slot takes the dimension of the part it fills (`table.rs`). Each slot's expression,
//!   over what its inputs are in, has the dimension its slot takes: a quantity is not wired
//!   into a price, one currency's amount into another's posting, or one term's number into
//!   another term, and `1 - price` fills nothing. Zero alone is of every dimension.
//!
//! Compiling has two answers: this is a row, or it is not one. It keeps no account of the ways
//! a description fails to be one (evidence statement, sections 0 and 6).
//!
//! A group's places are counted as fitting binds them: by type, in the shape's order, a list or
//! a map being one place among its group's lists. A map's member is a group in which the key's
//! binding is one more of its type.

use alloc::vec::Vec;

use crate::amount::{ScalarExpr, Shapes};
use crate::description::{
    BasisAt, BasisSlot, Binding, Choice, CodeSlot, Condition, Coordinate, CountAt, CountSlot,
    Description, DigestAt, DirectionAt, ExerciseTemplate, FlagAt, FlagSlot, Group, Instant,
    InstantAt, IssuerTemplate, KeeperTemplate, Key, KeyAt, KeyPart, Legs, LevelSlots, Levels, Made,
    Measure, NamePart, NameSlot, NamedSlot, NumberAt, NumberSlot, OffsetFrom, Output, ParamSlot,
    Part, PartiesTemplate, Place, ProvisionSlot, ReportTemplate, Request, SequenceSlot, Shape,
    SideAt, SideSlot, StatedDimension, TargetSlot, Template, TextAt, TextSlot, Token, UnitSlot,
    Unsaid, ValueSlot, VenueTemplate, VersionSlot,
};
use crate::name::{Asset, Scoped};
use crate::opt::Opt;
use crate::unit::{self, Base, Called};

/// A description of which every place exists and every shape has one reading.
pub struct Row {
    written: Description,
}

impl Row {
    /// The description this row is.
    pub fn written(&self) -> &Description {
        &self.written
    }
}

/// How many bindings of each type a group has, how many instants it makes, and how many lists.
#[derive(Clone, Copy)]
struct Counts {
    keys: usize,
    numbers: usize,
    counts: usize,
    texts: usize,
    flags: usize,
    sides: usize,
    bases: usize,
    directions: usize,
    digests: usize,
    instants: usize,
    lists: usize,
}

fn nothing() -> Counts {
    Counts {
        keys: 0,
        numbers: 0,
        counts: 0,
        texts: 0,
        flags: 0,
        sides: 0,
        bases: 0,
        directions: 0,
        digests: 0,
        instants: 0,
        lists: 0,
    }
}

/// One more binding, counted with those of its type.
fn with_binding(so_far: Counts, kind: &Binding) -> Counts {
    match kind {
        Binding::Key {
            registry: _,
            written: _,
        }
        | Binding::KeyOf {
            registry: _,
            table: _,
        } => Counts {
            keys: so_far.keys + 1,
            ..so_far
        },
        Binding::Number {
            written: _,
            exponents: _,
            scale: _,
            measure: _,
            unbound_text: _,
        } => Counts {
            numbers: so_far.numbers + 1,
            ..so_far
        },
        Binding::Count {
            written: _,
            exponents: _,
        }
        | Binding::CountOf { table: _ } => Counts {
            counts: so_far.counts + 1,
            ..so_far
        },
        Binding::Text => Counts {
            texts: so_far.texts + 1,
            ..so_far
        },
        Binding::Flag | Binding::FlagOf { table: _ } => Counts {
            flags: so_far.flags + 1,
            ..so_far
        },
        Binding::Digest => Counts {
            digests: so_far.digests + 1,
            ..so_far
        },
        Binding::SideOf { table: _ } => Counts {
            sides: so_far.sides + 1,
            ..so_far
        },
        Binding::BasisOf { table: _ } => Counts {
            bases: so_far.bases + 1,
            ..so_far
        },
        Binding::DirectionOf { table: _ } => Counts {
            directions: so_far.directions + 1,
            ..so_far
        },
    }
}

fn with_bindings(so_far: Counts, kinds: &[Binding]) -> Counts {
    let mut counted = so_far;
    let mut i: usize = 0;
    while i < kinds.len() {
        counted = with_binding(counted, &kinds[i]);
        i += 1;
    }
    counted
}

fn with_list(so_far: Counts) -> Counts {
    Counts {
        lists: so_far.lists + 1,
        ..so_far
    }
}

/// What a shape binds in its own group, after what was counted before it. What is within a
/// list or a map is another group's.
fn counted(shape: &Shape, so_far: Counts) -> Counts {
    match shape {
        Shape::Token {
            read,
            also,
            unsaid: _,
        } => with_bindings(with_binding(so_far, read), also),
        Shape::List { element: _ } => with_list(so_far),
        Shape::Map { key: _, element: _ } => with_list(so_far),
        Shape::Object {
            members,
            additional: _,
        } => counted_members(members, 0, so_far),
        Shape::Tuple { parts } => counted_parts(parts, 0, so_far),
        Shape::Telling | Shape::NotHeld { form: _ } => so_far,
    }
}

fn counted_part(part: &Part, so_far: Counts) -> Counts {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => counted(shape, so_far),
        Part::ListOrNone {
            key: _,
            element: _,
            by: _,
        } => with_list(so_far),
        Part::Carries { key: _, coordinate } => counted_carried(*coordinate, so_far),
    }
}

/// What a key that carries one of the act's coordinates binds, as fitting binds it: the record,
/// the sequence and the departure are counts, the identity a digest, and a credential's token,
/// which no tree holds, nothing.
fn counted_carried(coordinate: Coordinate, so_far: Counts) -> Counts {
    match coordinate {
        Coordinate::Record | Coordinate::Sequence | Coordinate::Departure { form: _ } => Counts {
            counts: so_far.counts + 1,
            ..so_far
        },
        Coordinate::Identity { form: _ } => Counts {
            digests: so_far.digests + 1,
            ..so_far
        },
        Coordinate::Credential => so_far,
    }
}

fn counted_members(members: &[Part], from: usize, so_far: Counts) -> Counts {
    if from < members.len() {
        counted_members(members, from + 1, counted_part(&members[from], so_far))
    } else {
        so_far
    }
}

fn counted_parts(parts: &[Shape], from: usize, so_far: Counts) -> Counts {
    if from < parts.len() {
        counted_parts(parts, from + 1, counted(&parts[from], so_far))
    } else {
        so_far
    }
}

/// What a group has: its shape's bindings and lists, and the instants it makes.
fn counts_of(group: &Group) -> Counts {
    let bound = counted(&group.shape, nothing());
    Counts {
        instants: group.instants.len(),
        ..bound
    }
}

/// What a map's member has: its key's binding, and what the element's group has.
fn counts_of_member(key: &Binding, element: &Group) -> Counts {
    with_binding(counts_of(element), key)
}

/// A group's counts after those of the groups around it, outermost first.
fn enclosed(around: &[Counts], own: Counts) -> Vec<Counts> {
    let mut env: Vec<Counts> = Vec::new();
    let mut i: usize = 0;
    while i < around.len() {
        env.push(around[i]);
        i += 1;
    }
    env.push(own);
    env
}

/// What the group `out` groups outward has. A group that is not there has nothing.
fn group_at(env: &[Counts], out: usize) -> Counts {
    if out < env.len() {
        env[env.len() - 1 - out]
    } else {
        nothing()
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

fn is_number(env: &[Counts], place: NumberAt) -> bool {
    place.at < group_at(env, place.out).numbers
}

fn is_count(env: &[Counts], place: CountAt) -> bool {
    place.at < group_at(env, place.out).counts
}

fn is_direction(env: &[Counts], place: DirectionAt) -> bool {
    place.at < group_at(env, place.out).directions
}

fn offset_is_placed(env: &[Counts], from: &OffsetFrom) -> bool {
    match from {
        OffsetFrom::Stated { offset: _ } => true,
        OffsetFrom::Message {
            direction,
            hours,
            minutes,
        } => {
            let directed = is_direction(env, *direction);
            let sized = both(is_count(env, *hours), is_count(env, *minutes));
            both(directed, sized)
        }
    }
}

fn date_is_placed(env: &[Counts], year: CountAt, month: CountAt, day: CountAt) -> bool {
    let of_year = is_count(env, year);
    let of_month = is_count(env, month);
    let of_day = is_count(env, day);
    both(of_year, both(of_month, of_day))
}

/// Every place an instant is made of is a place of its group or of one around it.
fn made_is_placed(env: &[Counts], made: &Made) -> bool {
    match made {
        Made::Count { count, step: _ } => is_number(env, *count),
        Made::Date {
            year,
            month,
            day,
            offset,
        } => {
            let dated = date_is_placed(env, *year, *month, *day);
            let offset_placed = offset_is_placed(env, offset);
            both(dated, offset_placed)
        }
        Made::DateTime {
            year,
            month,
            day,
            hour,
            minute,
            second,
            offset,
        } => {
            let dated = date_is_placed(env, *year, *month, *day);
            let timed = both(
                is_count(env, *hour),
                both(is_count(env, *minute), is_number(env, *second)),
            );
            let offset_placed = offset_is_placed(env, offset);
            both(dated, both(timed, offset_placed))
        }
    }
}

fn instants_are_placed(instants: &[Instant], env: &[Counts]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < instants.len() {
        let placed = made_is_placed(env, &instants[i].made);
        all = both(all, placed);
        i += 1;
    }
    all
}

/// Two tokens of a table are one token: text of the same bytes, numbers of one value, the same
/// flag, or null and null.
pub(crate) fn same_token(left: &Token, right: &Token) -> bool {
    match left {
        Token::Text { bytes } => match right {
            Token::Text { bytes: other } => bytes.is(other.bytes()),
            Token::Number { value: _ } | Token::Flag { value: _ } | Token::Null => false,
        },
        Token::Number { value } => match right {
            Token::Number { value: other } => *value == *other,
            Token::Text { bytes: _ } | Token::Flag { value: _ } | Token::Null => false,
        },
        Token::Flag { value } => match right {
            Token::Flag { value: other } => *value == *other,
            Token::Text { bytes: _ } | Token::Number { value: _ } | Token::Null => false,
        },
        Token::Null => match right {
            Token::Null => true,
            Token::Text { bytes: _ } | Token::Number { value: _ } | Token::Flag { value: _ } => {
                false
            }
        },
    }
}

/// Whether a token is among the first `before` entries of a choice's table.
fn chosen_before<S>(table: &[Choice<S>], before: usize, token: &Token) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_token(&table[j].token, token);
        found = either(found, same);
        j += 1;
    }
    found
}

/// No token is in a choice's table twice.
fn table_is_a_table<S>(table: &[Choice<S>]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < table.len() {
        let again = chosen_before(table, i, &table[i].token);
        twice = either(twice, again);
        i += 1;
    }
    !twice
}

/// A binding's table, where it has one, has no token twice.
fn binding_has_one_reading(kind: &Binding) -> bool {
    match kind {
        Binding::KeyOf { registry: _, table } => table_is_a_table(table),
        Binding::CountOf { table } => table_is_a_table(table),
        Binding::FlagOf { table } => table_is_a_table(table),
        Binding::SideOf { table } => table_is_a_table(table),
        Binding::BasisOf { table } => table_is_a_table(table),
        Binding::DirectionOf { table } => table_is_a_table(table),
        Binding::Key {
            registry: _,
            written: _,
        }
        | Binding::Number {
            written: _,
            exponents: _,
            scale: _,
            measure: _,
            unbound_text: _,
        }
        | Binding::Count {
            written: _,
            exponents: _,
        }
        | Binding::Text
        | Binding::Flag
        | Binding::Digest => true,
    }
}

/// Whether a token is in a binding's table, where the binding has one.
fn binding_chooses(kind: &Binding, token: &Token) -> bool {
    match kind {
        Binding::KeyOf { registry: _, table } => chosen_before(table, table.len(), token),
        Binding::CountOf { table } => chosen_before(table, table.len(), token),
        Binding::FlagOf { table } => chosen_before(table, table.len(), token),
        Binding::SideOf { table } => chosen_before(table, table.len(), token),
        Binding::BasisOf { table } => chosen_before(table, table.len(), token),
        Binding::DirectionOf { table } => chosen_before(table, table.len(), token),
        Binding::Key {
            registry: _,
            written: _,
        }
        | Binding::Number {
            written: _,
            exponents: _,
            scale: _,
            measure: _,
            unbound_text: _,
        }
        | Binding::Count {
            written: _,
            exponents: _,
        }
        | Binding::Text
        | Binding::Flag
        | Binding::Digest => false,
    }
}

/// Whether any binding of a token has this token in its table.
fn bindings_choose(read: &Binding, also: &[Binding], token: &Token) -> bool {
    let mut chosen = binding_chooses(read, token);
    let mut i: usize = 0;
    while i < also.len() {
        let by_this = binding_chooses(&also[i], token);
        chosen = either(chosen, by_this);
        i += 1;
    }
    chosen
}

/// Whether a token is among the first `before` of these.
fn listed_before(tokens: &[Token], before: usize, token: &Token) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = same_token(&tokens[j], token);
        found = either(found, same);
        j += 1;
    }
    found
}

/// The tokens that mean nothing to say are each listed once, and none is a token one of the
/// bindings would read as a value.
fn silence_has_one_reading(read: &Binding, also: &[Binding], tokens: &[Token]) -> bool {
    let mut two_readings = false;
    let mut i: usize = 0;
    while i < tokens.len() {
        let again = listed_before(tokens, i, &tokens[i]);
        let as_a_value = bindings_choose(read, also, &tokens[i]);
        two_readings = either(two_readings, either(again, as_a_value));
        i += 1;
    }
    !two_readings
}

fn unsaid_has_one_reading(read: &Binding, also: &[Binding], sentinels: &Opt<Unsaid>) -> bool {
    match sentinels {
        Opt::None => true,
        Opt::Some { value } => silence_has_one_reading(read, also, &value.tokens),
    }
}

/// A token's shape has one reading: each of its bindings' tables is a table, and what means
/// nothing to say is not also a value.
fn token_has_one_reading(read: &Binding, also: &[Binding], sentinels: &Opt<Unsaid>) -> bool {
    let mut tables = binding_has_one_reading(read);
    let mut i: usize = 0;
    while i < also.len() {
        let this = binding_has_one_reading(&also[i]);
        tables = both(tables, this);
        i += 1;
    }
    let silence = unsaid_has_one_reading(read, also, sentinels);
    both(tables, silence)
}

/// Whether a key is that of one of the first `before` members.
fn keyed_before(members: &[Part], before: usize, key: &[u8]) -> bool {
    let mut found = false;
    let mut j: usize = 0;
    while j < before {
        let same = members[j].key().is(key);
        found = either(found, same);
        j += 1;
    }
    found
}

/// No key is a member of an object's shape twice.
fn keys_are_distinct(members: &[Part]) -> bool {
    let mut twice = false;
    let mut i: usize = 0;
    while i < members.len() {
        let again = keyed_before(members, i, members[i].key().bytes());
        twice = either(twice, again);
        i += 1;
    }
    !twice
}

// Whether a group is one a row may have. The functions from here to `shape_is_sound` call one
// another, so each goes over a sequence by calling itself on the rest (see `fit`).

/// A group: its instants are made of places that exist, and its shape is sound.
fn group_is_sound(group: &Group, own: Counts, around: &[Counts]) -> bool {
    let env = enclosed(around, own);
    let placed = instants_are_placed(&group.instants, &env);
    let within = shape_is_sound(&group.shape, &env);
    both(placed, within)
}

fn part_is_sound(part: &Part, env: &[Counts]) -> bool {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => shape_is_sound(shape, env),
        Part::ListOrNone {
            key: _,
            element,
            by: _,
        } => group_is_sound(element, counts_of(element), env),
        Part::Carries {
            key: _,
            coordinate: _,
        } => true,
    }
}

fn members_are_sound(members: &[Part], from: usize, env: &[Counts]) -> bool {
    if from < members.len() {
        let this = part_is_sound(&members[from], env);
        let rest = members_are_sound(members, from + 1, env);
        both(this, rest)
    } else {
        true
    }
}

fn parts_are_sound(parts: &[Shape], from: usize, env: &[Counts]) -> bool {
    if from < parts.len() {
        let this = shape_is_sound(&parts[from], env);
        let rest = parts_are_sound(parts, from + 1, env);
        both(this, rest)
    } else {
        true
    }
}

/// A shape, in the group whose counts end `env`: every group within it is sound, no object in
/// it has a key twice, and each of its tokens has one reading.
fn shape_is_sound(shape: &Shape, env: &[Counts]) -> bool {
    match shape {
        Shape::Token {
            read,
            also,
            unsaid: sentinels,
        } => {
            let one_reading = token_has_one_reading(read, also, sentinels);
            let placed = bindings_are_placed(read, also, env);
            both(one_reading, placed)
        }
        Shape::List { element } => group_is_sound(element, counts_of(element), env),
        Shape::Map { key, element } => {
            let keyed = binding_has_one_reading(key);
            // The key is a binding of the member's group, and its measure is read from there.
            let member = counts_of_member(key, element);
            let inner = enclosed(env, member);
            let key_placed = binding_is_placed(key, &inner);
            let within = group_is_sound(element, member, env);
            both(both(keyed, key_placed), within)
        }
        Shape::Object {
            members,
            additional: _,
        } => {
            let distinct = keys_are_distinct(members);
            let within = members_are_sound(members, 0, env);
            both(distinct, within)
        }
        Shape::Tuple { parts } => parts_are_sound(parts, 0, env),
        Shape::Telling | Shape::NotHeld { form: _ } => true,
    }
}

// What an output reads. A group's counts are kept with those of the groups its lists hold, in
// the lists' order, so that a chain of lists can be followed and an element's places checked.

/// A group's counts; what each of its number bindings is in, in their order; and the groups
/// its lists and maps hold, in theirs.
struct Counted {
    own: Counts,
    numbers: Vec<Option<unit::Shape>>,
    lists: Vec<Counted>,
}

// What a number is in, as a description says it. A description is read before any frame, so a
// name it takes from a key is known by the key's place: how many lists its group is from the
// root along the chain being read, and which key of that group it is.

/// What a name slot calls a thing by, read from the group `depth` lists from the root: the
/// code it states, or the key binding at its place. There is no group further out than the
/// root. A credential, or a name made of parts, names an account and is known only of a record,
/// so it calls nothing a number is measured in.
fn called(slot: &NameSlot, depth: usize) -> Option<Called> {
    match slot {
        NameSlot::Stated { code } => Some(Called::Code {
            id: Scoped::of(code.registry.bytes(), code.code.bytes()),
        }),
        NameSlot::Credential { registry: _ } => None,
        NameSlot::Parts {
            registry: _,
            parts: _,
        } => None,
        NameSlot::At { key } => {
            if key.out <= depth {
                Some(Called::At {
                    depth: depth - key.out,
                    at: key.at,
                })
            } else {
                None
            }
        }
    }
}

fn asset_called(known: Called) -> Base {
    match known {
        Called::Code { id } => Base::Asset {
            asset: Asset::of(id),
        },
        Called::At { depth, at } => Base::AssetAt { depth, at },
    }
}

/// The asset a name slot gives, as a base dimension.
fn asset_base(slot: &NameSlot, depth: usize) -> Option<Base> {
    match called(slot, depth) {
        Some(known) => Some(asset_called(known)),
        None => None,
    }
}

/// The quantity a name slot gives, of the entry's subject, as a base dimension.
fn quantity_base(slot: &NameSlot, depth: usize) -> Option<Base> {
    match called(slot, depth) {
        Some(known) => Some(Base::Named { quantity: known }),
        None => None,
    }
}

/// The price of the instrument a name slot gives, as a base dimension.
fn price_base(slot: &NameSlot, depth: usize) -> Option<Base> {
    match called(slot, depth) {
        Some(known) => Some(Base::PriceOf { instrument: known }),
        None => None,
    }
}

fn atom_of(base: Option<Base>) -> Option<unit::Shape> {
    match base {
        Some(base) => Some(unit::Shape::atom(&base)),
        None => None,
    }
}

fn by_asset(so_far: unit::Shape, base: Option<Base>, on_top: bool) -> Option<unit::Shape> {
    match base {
        Some(base) => Some(so_far.by_base(&base, on_top)),
        None => None,
    }
}

/// A shape times a stated dimension where `on_top`, and over it otherwise. A ratio and a count
/// are pure numbers and leave it as it was.
fn by_stated(
    so_far: unit::Shape,
    stated: &StatedDimension,
    depth: usize,
    on_top: bool,
) -> Option<unit::Shape> {
    match stated {
        StatedDimension::Asset { asset } => by_asset(so_far, asset_base(asset, depth), on_top),
        StatedDimension::Nanoseconds => Some(so_far.by_base(&Base::Nanoseconds, on_top)),
        StatedDimension::Probability => Some(so_far.by_base(&Base::Probability, on_top)),
        StatedDimension::Ratio | StatedDimension::Count => Some(so_far),
    }
}

/// The shape of stated dimensions: the numerator's, over the denominator's where there is one.
fn stated_shape(
    numerator: &StatedDimension,
    denominator: &Opt<StatedDimension>,
    depth: usize,
) -> Option<unit::Shape> {
    match by_stated(unit::Shape::pure(), numerator, depth, true) {
        None => None,
        Some(over) => match denominator {
            Opt::None => Some(over),
            Opt::Some { value } => by_stated(over, value, depth, false),
        },
    }
}

/// What a number binding's number is in, for a binding of the group `depth` lists from the
/// root.
fn measure_shape(measure: &Measure, depth: usize) -> Option<unit::Shape> {
    match measure {
        Measure::SubjectPrice => Some(unit::Shape::atom(&Base::SubjectPrice)),
        Measure::SubjectQuantity => Some(unit::Shape::atom(&Base::SubjectQuantity)),
        Measure::SubjectNamed { quantity } => atom_of(quantity_base(quantity, depth)),
        Measure::PriceOf { instrument } => atom_of(price_base(instrument, depth)),
        Measure::Stated {
            numerator,
            denominator,
        } => stated_shape(numerator, denominator, depth),
    }
}

/// What the number bindings so far are in, and this binding's number where it is one.
fn with_number(
    so_far: Vec<Option<unit::Shape>>,
    kind: &Binding,
    depth: usize,
) -> Vec<Option<unit::Shape>> {
    match kind {
        Binding::Number {
            written: _,
            exponents: _,
            scale: _,
            measure,
            unbound_text: _,
        } => {
            let mut held = so_far;
            held.push(measure_shape(measure, depth));
            held
        }
        Binding::Key {
            registry: _,
            written: _,
        }
        | Binding::KeyOf {
            registry: _,
            table: _,
        }
        | Binding::Count {
            written: _,
            exponents: _,
        }
        | Binding::CountOf { table: _ }
        | Binding::Text
        | Binding::Flag
        | Binding::FlagOf { table: _ }
        | Binding::Digest
        | Binding::SideOf { table: _ }
        | Binding::BasisOf { table: _ }
        | Binding::DirectionOf { table: _ } => so_far,
    }
}

fn with_numbers(
    so_far: Vec<Option<unit::Shape>>,
    kinds: &[Binding],
    depth: usize,
) -> Vec<Option<unit::Shape>> {
    let mut held = so_far;
    let mut i: usize = 0;
    while i < kinds.len() {
        held = with_number(held, &kinds[i], depth);
        i += 1;
    }
    held
}

/// What each number binding of a shape's own group is in, after those found before it, in
/// the order fitting binds them: the order `counted` counts them in.
fn numbers_of(
    shape: &Shape,
    depth: usize,
    so_far: Vec<Option<unit::Shape>>,
) -> Vec<Option<unit::Shape>> {
    match shape {
        Shape::Token {
            read,
            also,
            unsaid: _,
        } => with_numbers(with_number(so_far, read, depth), also, depth),
        Shape::Object {
            members,
            additional: _,
        } => numbers_of_members(members, 0, depth, so_far),
        Shape::Tuple { parts } => numbers_of_parts(parts, 0, depth, so_far),
        Shape::List { element: _ }
        | Shape::Map { key: _, element: _ }
        | Shape::Telling
        | Shape::NotHeld { form: _ } => so_far,
    }
}

fn numbers_of_part(
    part: &Part,
    depth: usize,
    so_far: Vec<Option<unit::Shape>>,
) -> Vec<Option<unit::Shape>> {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => numbers_of(shape, depth, so_far),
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

fn numbers_of_members(
    members: &[Part],
    from: usize,
    depth: usize,
    so_far: Vec<Option<unit::Shape>>,
) -> Vec<Option<unit::Shape>> {
    if from < members.len() {
        numbers_of_members(
            members,
            from + 1,
            depth,
            numbers_of_part(&members[from], depth, so_far),
        )
    } else {
        so_far
    }
}

fn numbers_of_parts(
    parts: &[Shape],
    from: usize,
    depth: usize,
    so_far: Vec<Option<unit::Shape>>,
) -> Vec<Option<unit::Shape>> {
    if from < parts.len() {
        numbers_of_parts(
            parts,
            from + 1,
            depth,
            numbers_of(&parts[from], depth, so_far),
        )
    } else {
        so_far
    }
}

fn with_tree(so_far: Vec<Counted>, tree: Counted) -> Vec<Counted> {
    let mut so_far = so_far;
    so_far.push(tree);
    so_far
}

/// A group `depth` lists from the root, as counted: `keyed` is what a map's key adds before
/// the numbers its shape binds, and is empty for any other group.
fn tree_of(group: &Group, own: Counts, keyed: Vec<Option<unit::Shape>>, depth: usize) -> Counted {
    Counted {
        own,
        numbers: numbers_of(&group.shape, depth, keyed),
        lists: lists_of(&group.shape, depth + 1, Vec::new()),
    }
}

/// The groups a shape's lists and maps hold, each `depth` lists from the root, after those
/// found before it, in the shape's order.
fn lists_of(shape: &Shape, depth: usize, so_far: Vec<Counted>) -> Vec<Counted> {
    match shape {
        Shape::List { element } => with_tree(
            so_far,
            tree_of(element, counts_of(element), Vec::new(), depth),
        ),
        Shape::Map { key, element } => with_tree(
            so_far,
            tree_of(
                element,
                counts_of_member(key, element),
                with_number(Vec::new(), key, depth),
                depth,
            ),
        ),
        Shape::Object {
            members,
            additional: _,
        } => lists_of_members(members, 0, depth, so_far),
        Shape::Tuple { parts } => lists_of_parts(parts, 0, depth, so_far),
        Shape::Token {
            read: _,
            also: _,
            unsaid: _,
        }
        | Shape::Telling
        | Shape::NotHeld { form: _ } => so_far,
    }
}

fn lists_of_part(part: &Part, depth: usize, so_far: Vec<Counted>) -> Vec<Counted> {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => lists_of(shape, depth, so_far),
        Part::ListOrNone {
            key: _,
            element,
            by: _,
        } => with_tree(
            so_far,
            tree_of(element, counts_of(element), Vec::new(), depth),
        ),
        Part::Carries {
            key: _,
            coordinate: _,
        } => so_far,
    }
}

fn lists_of_members(
    members: &[Part],
    from: usize,
    depth: usize,
    so_far: Vec<Counted>,
) -> Vec<Counted> {
    if from < members.len() {
        lists_of_members(
            members,
            from + 1,
            depth,
            lists_of_part(&members[from], depth, so_far),
        )
    } else {
        so_far
    }
}

fn lists_of_parts(
    parts: &[Shape],
    from: usize,
    depth: usize,
    so_far: Vec<Counted>,
) -> Vec<Counted> {
    if from < parts.len() {
        lists_of_parts(
            parts,
            from + 1,
            depth,
            lists_of(&parts[from], depth, so_far),
        )
    } else {
        so_far
    }
}

fn is_key(env: &[Counts], place: KeyAt) -> bool {
    place.at < group_at(env, place.out).keys
}

fn is_text(env: &[Counts], place: TextAt) -> bool {
    place.at < group_at(env, place.out).texts
}

fn is_flag(env: &[Counts], place: FlagAt) -> bool {
    place.at < group_at(env, place.out).flags
}

fn is_side(env: &[Counts], place: SideAt) -> bool {
    place.at < group_at(env, place.out).sides
}

fn is_basis(env: &[Counts], place: BasisAt) -> bool {
    place.at < group_at(env, place.out).bases
}

fn is_digest(env: &[Counts], place: DigestAt) -> bool {
    place.at < group_at(env, place.out).digests
}

fn is_instant(env: &[Counts], place: InstantAt) -> bool {
    place.at < group_at(env, place.out).instants
}

fn is_a_place(env: &[Counts], place: Place) -> bool {
    match place {
        Place::Key { at } => is_key(env, at),
        Place::Number { at } => is_number(env, at),
        Place::Count { at } => is_count(env, at),
        Place::Text { at } => is_text(env, at),
        Place::Flag { at } => is_flag(env, at),
        Place::Side { at } => is_side(env, at),
        Place::Basis { at } => is_basis(env, at),
        Place::Direction { at } => is_direction(env, at),
        Place::Digest { at } => is_digest(env, at),
        Place::Instant { at } => is_instant(env, at),
    }
}

/// Every place a condition reads is a place.
fn condition_is_placed(condition: &Condition, env: &[Counts]) -> bool {
    match condition {
        Condition::Always => true,
        Condition::Said { place } => is_a_place(env, *place),
        Condition::NotSaid { place } => is_a_place(env, *place),
        Condition::IsSide { side, is: _ } => is_side(env, *side),
        Condition::IsFlag { flag, is: _ } => is_flag(env, *flag),
        Condition::IsBasis { basis, is: _ } => is_basis(env, *basis),
        Condition::IsDirection { direction, is: _ } => is_direction(env, *direction),
        Condition::IsCount { count, is: _ } => is_count(env, *count),
        Condition::IsZero { number, is: _ } => is_number(env, *number),
        Condition::IsCode { key, is: _ } => is_key(env, *key),
        Condition::Both { left, right } => {
            let of_left = condition_is_placed(left, env);
            let of_right = condition_is_placed(right, env);
            both(of_left, of_right)
        }
        Condition::Either { left, right } => {
            let of_left = condition_is_placed(left, env);
            let of_right = condition_is_placed(right, env);
            both(of_left, of_right)
        }
    }
}

fn name_is_placed(slot: &NameSlot, env: &[Counts]) -> bool {
    match slot {
        NameSlot::At { key } => is_key(env, *key),
        NameSlot::Stated { code: _ } => true,
        NameSlot::Credential { registry: _ } => true,
        NameSlot::Parts { registry: _, parts } => parts_are_placed(parts, env),
    }
}

fn part_is_placed(part: &NamePart, env: &[Counts]) -> bool {
    match part {
        NamePart::At { key } => is_key(env, *key),
        NamePart::Stated { code: _ } => true,
        NamePart::Credential { registry: _ } => true,
    }
}

/// A name made of parts has at least one, and every one is placed.
fn parts_are_placed(parts: &[NamePart], env: &[Counts]) -> bool {
    let mut all = !parts.is_empty();
    let mut i: usize = 0;
    while i < parts.len() {
        all = both(all, part_is_placed(&parts[i], env));
        i += 1;
    }
    all
}

fn code_is_placed(slot: &CodeSlot, env: &[Counts]) -> bool {
    match slot {
        CodeSlot::At { key } => is_key(env, *key),
        CodeSlot::Stated { code: _ } => true,
    }
}

fn side_is_placed(slot: &SideSlot, env: &[Counts]) -> bool {
    match slot {
        SideSlot::At { side } => is_side(env, *side),
        SideSlot::Stated { side: _ } => true,
    }
}

fn count_is_placed(slot: &CountSlot, env: &[Counts]) -> bool {
    match slot {
        CountSlot::At { count } => is_count(env, *count),
        CountSlot::Stated { count: _ } => true,
    }
}

/// An expression reads only inputs before `gathered`, the number its slot gathers.
fn reads_within(expr: &ScalarExpr<usize>, gathered: usize) -> bool {
    match expr {
        ScalarExpr::Const { value: _ } => true,
        ScalarExpr::Input { name: input } => *input < gathered,
        ScalarExpr::Neg { a } => reads_within(a, gathered),
        ScalarExpr::Round {
            mode: _,
            quantum: _,
            a,
        } => reads_within(a, gathered),
        ScalarExpr::Add { a, b } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            both(of_a, of_b)
        }
        ScalarExpr::Mul { a, b } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            both(of_a, of_b)
        }
        ScalarExpr::Least { a, b } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            both(of_a, of_b)
        }
        ScalarExpr::Greatest { a, b } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            both(of_a, of_b)
        }
        ScalarExpr::DivOr { a, b, otherwise } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            let of_otherwise = reads_within(otherwise, gathered);
            both(of_a, both(of_b, of_otherwise))
        }
        ScalarExpr::IfLe {
            a,
            b,
            when_le,
            otherwise,
        } => {
            let of_a = reads_within(a, gathered);
            let of_b = reads_within(b, gathered);
            let of_when = reads_within(when_le, gathered);
            let of_otherwise = reads_within(otherwise, gathered);
            both(both(of_a, of_b), both(of_when, of_otherwise))
        }
    }
}

/// A number slot gathers numbers that are there, and its expression reads only those.
fn number_is_placed(slot: &NumberSlot, env: &[Counts]) -> bool {
    let mut all = reads_within(&slot.expr, slot.inputs.len());
    let mut i: usize = 0;
    while i < slot.inputs.len() {
        let placed = is_number(env, slot.inputs[i]);
        all = both(all, placed);
        i += 1;
    }
    all
}

fn optional_number_is_placed(slot: &Opt<NumberSlot>, env: &[Counts]) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => number_is_placed(value, env),
    }
}

fn key_is_placed(key: &Key, env: &[Counts]) -> bool {
    let mut all = is_key(env, key.first);
    let mut i: usize = 0;
    while i < key.more.len() {
        let placed = key_part_is_placed(&key.more[i], env);
        all = both(all, placed);
        i += 1;
    }
    let timed = optional_instant_is_placed(&key.at, env);
    let numbered = optional_count_is_placed(&key.seq, env);
    both(all, both(timed, numbered))
}

/// Whether a key's part reads what is there: its key binding, or every number its value reads.
fn key_part_is_placed(part: &KeyPart, env: &[Counts]) -> bool {
    match part {
        KeyPart::At { key } => is_key(env, *key),
        KeyPart::Number { slot } => number_is_placed(slot, env),
    }
}

fn optional_instant_is_placed(at: &Opt<InstantAt>, env: &[Counts]) -> bool {
    match at {
        Opt::None => true,
        Opt::Some { value } => is_instant(env, *value),
    }
}

fn optional_count_is_placed(at: &Opt<CountAt>, env: &[Counts]) -> bool {
    match at {
        Opt::None => true,
        Opt::Some { value } => is_count(env, *value),
    }
}

/// Where a frame states its place among its writer's deliveries: the subscription it is delivered
/// on and its number, each a count that is there where the row says the frame states it, and one
/// of them at least, since a place of neither is no place.
fn sequence_is_placed(slot: &Opt<SequenceSlot>, env: &[Counts]) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => {
            let numbered = optional_count_is_placed(&value.number, env);
            let within = optional_count_is_placed(&value.subscription, env);
            let stated = either(is_asked(&value.number), is_asked(&value.subscription));
            both(both(numbered, within), stated)
        }
    }
}

/// Whether a row says a frame states this coordinate of its place.
fn is_asked(at: &Opt<CountAt>) -> bool {
    match at {
        Opt::None => false,
        Opt::Some { value: _ } => true,
    }
}

/// A side's levels: read from a list, the list is one the group has and what is read at each
/// element is placed from the element's group; read as the side's best level alone, what is read
/// is placed from the output's own group.
fn levels_are_placed(levels: &Levels, here: &Counted, env: &[Counts]) -> bool {
    match levels {
        Levels::List { list, when, each } => listed_levels_are_placed(*list, when, each, here, env),
        Levels::One { when, level } => level_is_placed(when, level, env),
    }
}

fn listed_levels_are_placed(
    list: usize,
    when: &Condition,
    each: &LevelSlots,
    here: &Counted,
    env: &[Counts],
) -> bool {
    if list < here.lists.len() {
        let inner = enclosed(env, here.lists[list].own);
        level_is_placed(when, each, &inner)
    } else {
        false
    }
}

/// A level's condition, price and quantity are placed in these groups.
fn level_is_placed(when: &Condition, level: &LevelSlots, env: &[Counts]) -> bool {
    let stated = condition_is_placed(when, env);
    let price = number_is_placed(&level.price, env);
    let qty = number_is_placed(&level.qty, env);
    both(stated, both(price, qty))
}

fn legs_are_placed(legs: &Legs, here: &Counted, env: &[Counts]) -> bool {
    if legs.list < here.lists.len() {
        let inner = enclosed(env, here.lists[legs.list].own);
        let instrument = name_is_placed(&legs.each.instrument, &inner);
        let signed_qty = number_is_placed(&legs.each.signed_qty, &inner);
        let price = optional_number_is_placed(&legs.each.price, &inner);
        both(instrument, both(signed_qty, price))
    } else {
        false
    }
}

fn optional_legs_are_placed(legs: &Opt<Legs>, here: &Counted, env: &[Counts]) -> bool {
    match legs {
        Opt::None => true,
        Opt::Some { value } => legs_are_placed(value, here, env),
    }
}

fn optional_name_is_placed(slot: &Opt<NameSlot>, env: &[Counts]) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => name_is_placed(value, env),
    }
}

fn optional_code_is_placed(slot: &Opt<CodeSlot>, env: &[Counts]) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => code_is_placed(value, env),
    }
}

fn flag_is_placed(slot: &FlagSlot, env: &[Counts]) -> bool {
    match slot {
        FlagSlot::At { flag } => is_flag(env, *flag),
        FlagSlot::Stated { flag: _ } => true,
    }
}

fn optional_flag_is_placed(slot: &Opt<FlagSlot>, env: &[Counts]) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => flag_is_placed(value, env),
    }
}

fn basis_is_placed(slot: &BasisSlot, env: &[Counts]) -> bool {
    match slot {
        BasisSlot::At { basis } => is_basis(env, *basis),
        BasisSlot::Stated { basis: _ } => true,
    }
}

fn optional_basis_is_placed(slot: &Opt<BasisSlot>, env: &[Counts]) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => basis_is_placed(value, env),
    }
}

fn text_is_placed(slot: &TextSlot, env: &[Counts]) -> bool {
    match slot {
        TextSlot::At { at } => is_text(env, *at),
        TextSlot::Stated { stated: _ } => true,
    }
}

fn optional_text_is_placed(slot: &Opt<TextSlot>, env: &[Counts]) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => text_is_placed(value, env),
    }
}

/// A stated dimension names an asset by a key only where that key is a place.
fn dimension_is_placed(stated: &StatedDimension, env: &[Counts]) -> bool {
    match stated {
        StatedDimension::Asset { asset } => name_is_placed(asset, env),
        StatedDimension::Nanoseconds
        | StatedDimension::Ratio
        | StatedDimension::Probability
        | StatedDimension::Count => true,
    }
}

fn optional_dimension_is_placed(stated: &Opt<StatedDimension>, env: &[Counts]) -> bool {
    match stated {
        Opt::None => true,
        Opt::Some { value } => dimension_is_placed(value, env),
    }
}

fn unit_is_placed(slot: &UnitSlot, env: &[Counts]) -> bool {
    let over = dimension_is_placed(&slot.numerator, env);
    let under = optional_dimension_is_placed(&slot.denominator, env);
    both(over, under)
}

/// A measure names a thing by a key only where that key is a place of the binding's own group
/// or of one around it.
fn measure_is_placed(measure: &Measure, env: &[Counts]) -> bool {
    match measure {
        Measure::SubjectPrice | Measure::SubjectQuantity => true,
        Measure::SubjectNamed { quantity } => name_is_placed(quantity, env),
        Measure::PriceOf { instrument } => name_is_placed(instrument, env),
        Measure::Stated {
            numerator,
            denominator,
        } => {
            let over = dimension_is_placed(numerator, env);
            let under = optional_dimension_is_placed(denominator, env);
            both(over, under)
        }
    }
}

fn binding_is_placed(kind: &Binding, env: &[Counts]) -> bool {
    match kind {
        Binding::Number {
            written: _,
            exponents: _,
            scale: _,
            measure,
            unbound_text: _,
        } => measure_is_placed(measure, env),
        Binding::Key {
            registry: _,
            written: _,
        }
        | Binding::KeyOf {
            registry: _,
            table: _,
        }
        | Binding::Count {
            written: _,
            exponents: _,
        }
        | Binding::CountOf { table: _ }
        | Binding::Text
        | Binding::Flag
        | Binding::FlagOf { table: _ }
        | Binding::Digest
        | Binding::SideOf { table: _ }
        | Binding::BasisOf { table: _ }
        | Binding::DirectionOf { table: _ } => true,
    }
}

/// Each binding of a token names, in its measure, only keys that are places.
fn bindings_are_placed(read: &Binding, also: &[Binding], env: &[Counts]) -> bool {
    let mut all = binding_is_placed(read, env);
    let mut i: usize = 0;
    while i < also.len() {
        let placed = binding_is_placed(&also[i], env);
        all = both(all, placed);
        i += 1;
    }
    all
}

fn provision_is_placed(slot: &ProvisionSlot, env: &[Counts]) -> bool {
    let of_source = name_is_placed(&slot.source, env);
    let located = text_is_placed(&slot.locator, env);
    both(of_source, located)
}

fn target_is_placed(slot: &TargetSlot, env: &[Counts]) -> bool {
    match slot {
        TargetSlot::Balance => true,
        TargetSlot::Encumbrance { purpose } => provision_is_placed(purpose, env),
    }
}

fn version_is_placed(slot: &VersionSlot, env: &[Counts]) -> bool {
    let of_source = name_is_placed(&slot.source, env);
    let digested = is_digest(env, slot.digest);
    both(of_source, digested)
}

fn named_are_placed(named: &[NamedSlot], env: &[Counts]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < named.len() {
        let of_quantity = name_is_placed(&named[i].quantity, env);
        let of_value = number_is_placed(&named[i].value, env);
        all = both(all, both(of_quantity, of_value));
        i += 1;
    }
    all
}

fn value_is_placed(slot: &ValueSlot, env: &[Counts]) -> bool {
    match slot {
        ValueSlot::Number { value } => number_is_placed(value, env),
        ValueSlot::Instant { at } => is_instant(env, *at),
        ValueSlot::Asset { asset } => name_is_placed(asset, env),
        ValueSlot::Quantity { quantity } => name_is_placed(quantity, env),
        ValueSlot::Flag { flag } => flag_is_placed(flag, env),
        ValueSlot::Agreement { agreement } => name_is_placed(agreement, env),
        ValueSlot::Source { source } => name_is_placed(source, env),
        ValueSlot::Inline { source, text } => {
            both(name_is_placed(source, env), text_is_placed(text, env))
        }
    }
}

fn params_are_placed(params: &[ParamSlot], env: &[Counts]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < params.len() {
        let of_quantity = name_is_placed(&params[i].quantity, env);
        let of_value = value_is_placed(&params[i].value, env);
        all = both(all, both(of_quantity, of_value));
        i += 1;
    }
    all
}

// The check of each entry's slots, generated from its table in `table.rs`.
venue_entries!(placed_of);
report_entries!(placed_of);
exercise_entries!(placed_of);
keeper_entries!(placed_of);
issuer_entries!(placed_of);
parties_entries!(placed_of);

fn template_is_placed(written: &Template, here: &Counted, env: &[Counts]) -> bool {
    match written {
        Template::Publisher {
            party,
            quantity,
            entry,
        } => {
            let named = both(name_is_placed(party, env), name_is_placed(quantity, env));
            let filled = report_is_placed(entry, here, env);
            both(named, filled)
        }
        Template::Power {
            agreement,
            provision,
            entry,
        } => {
            let named = both(
                name_is_placed(agreement, env),
                provision_is_placed(provision, env),
            );
            let filled = exercise_is_placed(entry, here, env);
            both(named, filled)
        }
        Template::Venue { listing, entry } => {
            let named = name_is_placed(listing, env);
            let filled = venue_entry_is_placed(entry, here, env);
            both(named, filled)
        }
        Template::Keeper { account, entry } => {
            let named = name_is_placed(account, env);
            let filled = keeper_entry_is_placed(entry, here, env);
            both(named, filled)
        }
        Template::Issuer { source, entry } => {
            let named = name_is_placed(source, env);
            let filled = issuer_entry_is_placed(entry, here, env);
            both(named, filled)
        }
        Template::Parties { agreement, entry } => {
            let named = name_is_placed(agreement, env);
            let filled = parties_entry_is_placed(entry, here, env);
            both(named, filled)
        }
    }
}

/// An output, in the group its scope's chain leads to: everything it reads is a place.
fn output_reads_places(output: &Output, here: &Counted, env: &[Counts]) -> bool {
    let when = condition_is_placed(&output.condition, env);
    let keyed = key_is_placed(&output.key, env);
    let timed = optional_instant_is_placed(&output.valid, env);
    let filled = template_is_placed(&output.written, here, env);
    let sequenced = sequence_is_placed(&output.sequence, env);
    both(both(when, keyed), both(both(timed, filled), sequenced))
}

/// An output's scope is followed from `here`, a list at a time, and the output is sound in the
/// group the chain ends at. A link that is no list of its group is no scope.
fn output_is_sound(output: &Output, depth: usize, here: &Counted, env: Vec<Counts>) -> bool {
    if depth < output.scope.len() {
        let list = output.scope[depth];
        if list < here.lists.len() {
            let inner = enclosed(&env, here.lists[list].own);
            output_is_sound(output, depth + 1, &here.lists[list], inner)
        } else {
            false
        }
    } else {
        output_reads_places(output, here, &env)
    }
}

fn outputs_are_sound(outputs: &[Output], root: &Counted) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < outputs.len() {
        let around: Vec<Counts> = Vec::new();
        let sound = output_is_sound(&outputs[i], 0, root, enclosed(&around, root.own));
        all = both(all, sound);
        i += 1;
    }
    all
}

// What each number slot gives is of the dimension its part of the entry takes. A slot is read
// from the group at the end of `path`, the chain of lists from the root; a place `out` groups
// outward is that many lists back along it.

fn copy_of(shape: &Option<unit::Shape>) -> Option<unit::Shape> {
    match shape {
        Some(shape) => Some(shape.clone()),
        None => None,
    }
}

/// What the number at place `at` is in, in the group `depth` lists along `path` from `here`,
/// `from` of them already followed. A place that is not there is in nothing.
fn number_along(
    here: &Counted,
    path: &[usize],
    from: usize,
    depth: usize,
    at: usize,
) -> Option<unit::Shape> {
    if from < depth {
        if from < path.len() {
            let list = path[from];
            if list < here.lists.len() {
                number_along(&here.lists[list], path, from + 1, depth, at)
            } else {
                None
            }
        } else {
            None
        }
    } else if at < here.numbers.len() {
        copy_of(&here.numbers[at])
    } else {
        None
    }
}

/// What the number at a place is in, read from the group at the end of `path`.
fn input_shape(root: &Counted, path: &[usize], place: NumberAt) -> Option<unit::Shape> {
    if place.out <= path.len() {
        number_along(root, path, 0, path.len() - place.out, place.at)
    } else {
        None
    }
}

/// What each number a slot gathers is in.
struct Gathered {
    shapes: Vec<Option<unit::Shape>>,
}

impl Shapes<usize> for Gathered {
    fn shape(&self, input: &usize) -> Option<unit::Shape> {
        if *input < self.shapes.len() {
            copy_of(&self.shapes[*input])
        } else {
            None
        }
    }
}

fn gathered(slot: &NumberSlot, root: &Counted, path: &[usize]) -> Gathered {
    let mut shapes: Vec<Option<unit::Shape>> = Vec::new();
    let mut i: usize = 0;
    while i < slot.inputs.len() {
        let of_input = input_shape(root, path, slot.inputs[i]);
        shapes.push(of_input);
        i += 1;
    }
    Gathered { shapes }
}

/// A number slot's expression, over what its inputs are in, has the dimension its slot takes.
fn number_is_in(
    slot: &NumberSlot,
    root: &Counted,
    path: &[usize],
    takes: Option<unit::Shape>,
) -> bool {
    let inputs = gathered(slot, root, path);
    match takes {
        None => false,
        Some(expected) => match slot.expr.shape(&inputs) {
            Some(dim) => dim.is(&expected),
            None => false,
        },
    }
}

fn number_is_a_price(slot: &NumberSlot, root: &Counted, path: &[usize]) -> bool {
    number_is_in(
        slot,
        root,
        path,
        Some(unit::Shape::atom(&Base::SubjectPrice)),
    )
}

fn number_is_a_quantity(slot: &NumberSlot, root: &Counted, path: &[usize]) -> bool {
    number_is_in(
        slot,
        root,
        path,
        Some(unit::Shape::atom(&Base::SubjectQuantity)),
    )
}

/// The number is an amount of the asset the name slot beside it gives.
fn amount_is_of(slot: &NumberSlot, of: &NameSlot, root: &Counted, path: &[usize]) -> bool {
    number_is_in(slot, root, path, atom_of(asset_base(of, path.len())))
}

fn optional_amount_is_of(
    slot: &Opt<NumberSlot>,
    of: &NameSlot,
    root: &Counted,
    path: &[usize],
) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => amount_is_of(value, of, root, path),
    }
}

/// The number is in the unit the unit slot beside it states.
fn number_is_in_unit(slot: &NumberSlot, of: &UnitSlot, root: &Counted, path: &[usize]) -> bool {
    number_is_in(
        slot,
        root,
        path,
        stated_shape(&of.numerator, &of.denominator, path.len()),
    )
}

/// The number is of the quantity the name slot beside it gives.
fn number_is_of_quantity(slot: &NumberSlot, of: &NameSlot, root: &Counted, path: &[usize]) -> bool {
    number_is_in(slot, root, path, atom_of(quantity_base(of, path.len())))
}

/// The chain of lists to a group, and one list more.
fn extended(path: &[usize], list: usize) -> Vec<usize> {
    let mut inner: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < path.len() {
        inner.push(path[i]);
        i += 1;
    }
    inner.push(list);
    inner
}

/// A level's price and quantity are the subject's: read at each element of a list, or in the
/// output's own group.
fn levels_are_measured(levels: &Levels, root: &Counted, path: &[usize]) -> bool {
    match levels {
        Levels::List {
            list,
            when: _,
            each,
        } => level_is_measured(each, root, &extended(path, *list)),
        Levels::One { when: _, level } => level_is_measured(level, root, path),
    }
}

fn level_is_measured(level: &LevelSlots, root: &Counted, path: &[usize]) -> bool {
    let price = number_is_a_price(&level.price, root, path);
    let qty = number_is_a_quantity(&level.qty, root, path);
    both(price, qty)
}

/// The number is the price of the instrument the name slot beside it gives.
fn optional_price_is_of(
    slot: &Opt<NumberSlot>,
    of: &NameSlot,
    root: &Counted,
    path: &[usize],
) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => number_is_in(value, root, path, atom_of(price_base(of, path.len()))),
    }
}

/// A leg's quantity is an amount of the leg's instrument, and its price the price of it.
fn legs_are_measured(legs: &Legs, root: &Counted, path: &[usize]) -> bool {
    let inner = extended(path, legs.list);
    let signed_qty = amount_is_of(&legs.each.signed_qty, &legs.each.instrument, root, &inner);
    let price = optional_price_is_of(&legs.each.price, &legs.each.instrument, root, &inner);
    both(signed_qty, price)
}

fn optional_legs_are_measured(legs: &Opt<Legs>, root: &Counted, path: &[usize]) -> bool {
    match legs {
        Opt::None => true,
        Opt::Some { value } => legs_are_measured(value, root, path),
    }
}

/// Each named number is of the quantity it is named for.
fn named_are_measured(named: &[NamedSlot], root: &Counted, path: &[usize]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < named.len() {
        let of_its_name = number_is_of_quantity(&named[i].value, &named[i].quantity, root, path);
        all = both(all, of_its_name);
        i += 1;
    }
    all
}

/// A parameter's number is of the quantity the parameter is. What a parameter holds that is
/// not a number has no dimension to hold to.
fn value_is_measured(slot: &ValueSlot, of: &NameSlot, root: &Counted, path: &[usize]) -> bool {
    match slot {
        ValueSlot::Number { value } => number_is_of_quantity(value, of, root, path),
        ValueSlot::Instant { at: _ }
        | ValueSlot::Asset { asset: _ }
        | ValueSlot::Quantity { quantity: _ }
        | ValueSlot::Flag { flag: _ }
        | ValueSlot::Agreement { agreement: _ }
        | ValueSlot::Source { source: _ }
        | ValueSlot::Inline { source: _, text: _ } => true,
    }
}

fn params_are_measured(params: &[ParamSlot], root: &Counted, path: &[usize]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < params.len() {
        let of_its_name = value_is_measured(&params[i].value, &params[i].quantity, root, path);
        all = both(all, of_its_name);
        i += 1;
    }
    all
}

// The second check of each entry's slots, generated from its table in `table.rs`.
venue_entries!(measured_of);
report_entries!(measured_of);
exercise_entries!(measured_of);
keeper_entries!(measured_of);
issuer_entries!(measured_of);
parties_entries!(measured_of);

/// The mechanism's names give no number. The entry's slots do.
fn template_is_measured(written: &Template, root: &Counted, path: &[usize]) -> bool {
    match written {
        Template::Publisher {
            party: _,
            quantity: _,
            entry,
        } => report_is_measured(entry, root, path),
        Template::Power {
            agreement: _,
            provision: _,
            entry,
        } => exercise_is_measured(entry, root, path),
        Template::Venue { listing: _, entry } => venue_entry_is_measured(entry, root, path),
        Template::Keeper { account: _, entry } => keeper_entry_is_measured(entry, root, path),
        Template::Issuer { source: _, entry } => issuer_entry_is_measured(entry, root, path),
        Template::Parties {
            agreement: _,
            entry,
        } => parties_entry_is_measured(entry, root, path),
    }
}

fn outputs_are_measured(outputs: &[Output], root: &Counted) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < outputs.len() {
        let of_slots = template_is_measured(&outputs[i].written, root, &outputs[i].scope);
        all = both(all, of_slots);
        i += 1;
    }
    all
}

// The keys that carry the act's coordinates. These call one another, so each goes over a
// sequence by calling itself on the rest (see `fit`).

/// How many keys carry each of the act's coordinates in the root group, and how many in any
/// group a list or a map holds.
#[derive(Clone, Copy)]
struct Carried {
    records: usize,
    identities: usize,
    credentials: usize,
    sequences: usize,
    departures: usize,
    within_lists: usize,
}

fn with_carried(so_far: Carried, coordinate: Coordinate, within_lists: bool) -> Carried {
    if within_lists {
        Carried {
            within_lists: so_far.within_lists + 1,
            ..so_far
        }
    } else {
        match coordinate {
            Coordinate::Record => Carried {
                records: so_far.records + 1,
                ..so_far
            },
            Coordinate::Identity { form: _ } => Carried {
                identities: so_far.identities + 1,
                ..so_far
            },
            Coordinate::Credential => Carried {
                credentials: so_far.credentials + 1,
                ..so_far
            },
            Coordinate::Sequence => Carried {
                sequences: so_far.sequences + 1,
                ..so_far
            },
            Coordinate::Departure { form: _ } => Carried {
                departures: so_far.departures + 1,
                ..so_far
            },
        }
    }
}

fn carried_of(shape: &Shape, within_lists: bool, so_far: Carried) -> Carried {
    match shape {
        Shape::Object {
            members,
            additional: _,
        } => carried_of_members(members, 0, within_lists, so_far),
        Shape::Tuple { parts } => carried_of_parts(parts, 0, within_lists, so_far),
        Shape::List { element } => carried_of(&element.shape, true, so_far),
        Shape::Map { key: _, element } => carried_of(&element.shape, true, so_far),
        Shape::Token {
            read: _,
            also: _,
            unsaid: _,
        }
        | Shape::Telling
        | Shape::NotHeld { form: _ } => so_far,
    }
}

fn carried_of_part(part: &Part, within_lists: bool, so_far: Carried) -> Carried {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => carried_of(shape, within_lists, so_far),
        Part::ListOrNone {
            key: _,
            element,
            by: _,
        } => carried_of(&element.shape, true, so_far),
        Part::Carries { key: _, coordinate } => with_carried(so_far, *coordinate, within_lists),
    }
}

fn carried_of_members(
    members: &[Part],
    from: usize,
    within_lists: bool,
    so_far: Carried,
) -> Carried {
    if from < members.len() {
        carried_of_members(
            members,
            from + 1,
            within_lists,
            carried_of_part(&members[from], within_lists, so_far),
        )
    } else {
        so_far
    }
}

fn carried_of_parts(parts: &[Shape], from: usize, within_lists: bool, so_far: Carried) -> Carried {
    if from < parts.len() {
        carried_of_parts(
            parts,
            from + 1,
            within_lists,
            carried_of(&parts[from], within_lists, so_far),
        )
    } else {
        so_far
    }
}

/// The keys that carry the act's coordinates are in the root group, since a unit is sent once
/// and has one of each, and at most one key carries each.
fn carried_are_sound(message: &Group) -> bool {
    let start = Carried {
        records: 0,
        identities: 0,
        credentials: 0,
        sequences: 0,
        departures: 0,
        within_lists: 0,
    };
    let found = carried_of(&message.shape, false, start);
    let root_only = found.within_lists == 0;
    let once = both(
        both(
            both(found.records <= 1, found.sequences <= 1),
            found.departures <= 1,
        ),
        both(found.identities <= 1, found.credentials <= 1),
    );
    both(root_only, once)
}

fn optional_side_is_placed(slot: &Opt<SideSlot>, env: &[Counts]) -> bool {
    match slot {
        Opt::None => true,
        Opt::Some { value } => side_is_placed(value, env),
    }
}

/// What a row's frames ask of their origin reads places of the root group, and each of the
/// step's named numbers, and each of its terms that is a number, is of the quantity it is named
/// for.
fn request_is_sound(request: &Opt<Request>, root: &Counted) -> bool {
    match request {
        Opt::None => true,
        Opt::Some { value } => {
            let around: Vec<Counts> = Vec::new();
            let env = enclosed(&around, root.own);
            let named = both(
                optional_name_is_placed(&value.interest, &env),
                both(
                    optional_name_is_placed(&value.account, &env),
                    optional_name_is_placed(&value.listing, &env),
                ),
            );
            let sided = optional_side_is_placed(&value.side, &env);
            let fielded = named_are_placed(&value.fields, &env);
            let measured = named_are_measured(&value.fields, root, &around_path());
            let termed = params_are_placed(&value.terms, &env);
            let terms_measured = params_are_measured(&value.terms, root, &around_path());
            both(
                both(both(named, sided), both(fielded, measured)),
                both(termed, terms_measured),
            )
        }
    }
}

/// The chain of lists to the root group: none.
fn around_path() -> Vec<usize> {
    Vec::new()
}

/// Every output cites at least one passage that licenses what it establishes.
fn outputs_are_cited(outputs: &[Output]) -> bool {
    let mut all = true;
    let mut i: usize = 0;
    while i < outputs.len() {
        all = both(all, !outputs[i].by.is_empty());
        i += 1;
    }
    all
}

/// A description as a row, where it is one.
pub fn compile(written: Description) -> Option<Row> {
    let around: Vec<Counts> = Vec::new();
    let own = counts_of(&written.message);
    let shaped = group_is_sound(&written.message, own, &around);
    let carried = carried_are_sound(&written.message);
    let root = tree_of(&written.message, own, Vec::new(), 0);
    let given = outputs_are_sound(&written.outputs, &root);
    let dimensioned = outputs_are_measured(&written.outputs, &root);
    let cited = outputs_are_cited(&written.outputs);
    let asked = request_is_sound(&written.request, &root);
    if both(
        both(shaped, carried),
        both(both(given, dimensioned), both(cited, asked)),
    ) {
        Some(Row { written })
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    //! Claims about which descriptions are rows.

    use super::compile;
    use crate::amount::ScalarExpr;
    use crate::decimal::Exponents;
    use crate::description::{
        Additional, Binding, Choice, Citation, Code, CodeSlot, Condition, CountAt, Description,
        ExtentSlot, Group, Instant, KeeperTemplate, Key, KeyAt, LegSlots, Legs, LevelSlots, Levels,
        Made, Measure, NameSlot, NamedSlot, NumberAt, NumberSlot, OffsetFrom, Output, ParamSlot,
        Part, Presence, ProvisionSlot, ReportTemplate, Shape, SideSlot, StatedDimension,
        TargetSlot, Template, TextSlot, Token, UnitSlot, Unsaid, ValueSlot, VenueTemplate, Written,
    };
    use crate::fit::{fit, Fitted};
    use crate::history::{BookExtent, Side};
    use crate::instant::{Offset, Precision};
    use crate::num::{Mag, PosMag, PosQ, Q};
    use crate::opt::Opt;
    use crate::schema::{ByteSpan, Digest};
    use crate::text::Text;
    use crate::tree::{Member, Node};

    fn held(text: &str) -> Text {
        Text::from_bytes(text.as_bytes())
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

    fn token(read: Binding) -> Shape {
        Shape::Token {
            read,
            also: Vec::new(),
            unsaid: Opt::None,
        }
    }

    fn count() -> Shape {
        token(Binding::Count {
            written: Written::Number,
            exponents: Exponents::None,
        })
    }

    fn always(key: &str, shape: Shape) -> Part {
        Part::Of {
            key: held(key),
            presence: Presence::Always,
            shape,
        }
    }

    fn of(members: Vec<Part>) -> Shape {
        Shape::Object {
            members,
            additional: Additional::Absent,
        }
    }

    fn at(out: usize, at: usize) -> CountAt {
        CountAt { out, at }
    }

    /// An instant made of a date, each part a count at a place, in universal time.
    fn dated(year: CountAt, month: CountAt, day: CountAt) -> Instant {
        Instant {
            clock: Code {
                registry: held("clock"),
                code: held("a venue's clock"),
            },
            precision: Precision::of(PosMag::from_u64(1).expect("one is not zero")),
            made: Made::Date {
                year,
                month,
                day,
                offset: OffsetFrom::Stated {
                    offset: Offset::Universal,
                },
            },
        }
    }

    fn described(shape: Shape, instants: Vec<Instant>) -> Description {
        Description {
            request: Opt::None,
            message: Group { shape, instants },
            outputs: Vec::new(),
        }
    }

    fn date_fields() -> Vec<Part> {
        vec![
            always("year", count()),
            always("month", count()),
            always("day", count()),
        ]
    }

    fn is_a_row(written: Description) -> bool {
        compile(written).is_some()
    }

    /// A place is a place of its own group, or of a group around it.
    #[test]
    fn a_row_s_places_are_places() {
        let own = |day: usize| {
            described(
                of(date_fields()),
                vec![dated(at(0, 0), at(0, 1), at(0, day))],
            )
        };
        assert!(is_a_row(own(2)));
        // The group binds three counts: there is no fourth.
        assert!(!is_a_row(own(3)));

        // An instant made within a list may read the group around the list, and no further out.
        let within = |out: usize| {
            let element = Group {
                shape: of(vec![always("day", count())]),
                instants: vec![dated(at(out, 0), at(out, 1), at(0, 0))],
            };
            described(
                of(vec![
                    always("year", count()),
                    always("month", count()),
                    always(
                        "days",
                        Shape::List {
                            element: Box::new(element),
                        },
                    ),
                ]),
                Vec::new(),
            )
        };
        assert!(is_a_row(within(1)));
        assert!(!is_a_row(within(2)));
        // The element's own group binds one count, so its second is no place.
        assert!(!is_a_row(within(0)));
        // And the root reads nothing outward: there is no group around it.
        let outward = described(of(date_fields()), vec![dated(at(1, 0), at(0, 1), at(0, 2))]);
        assert!(!is_a_row(outward));
    }

    /// A map's member is a group in which the key's binding is one more of its type.
    #[test]
    fn a_map_s_key_is_a_place_of_its_member() {
        let keyed_by = |key: Binding, year: usize| {
            let element = Group {
                shape: of(vec![always("month", count()), always("day", count())]),
                instants: vec![dated(at(0, year), at(0, 1), at(0, 2))],
            };
            described(
                Shape::Map {
                    key,
                    element: Box::new(element),
                },
                Vec::new(),
            )
        };
        let by_year = Binding::Count {
            written: Written::Text,
            exponents: Exponents::None,
        };
        assert!(is_a_row(keyed_by(by_year, 0)));
        // A key that is text adds no count, so the member has two and no third.
        assert!(!is_a_row(keyed_by(Binding::Text, 0)));
    }

    /// A shape has one reading: no key twice, no token twice in a table, and no token that is
    /// both a value and a way of not saying.
    #[test]
    fn a_row_s_shape_has_one_reading() {
        let twice = described(
            of(vec![always("sid", count()), always("sid", count())]),
            Vec::new(),
        );
        assert!(!is_a_row(twice));
        // The same key in two objects is two keys.
        let apart = described(
            of(vec![
                always("sid", count()),
                always("msg", of(vec![always("sid", count())])),
            ]),
            Vec::new(),
        );
        assert!(is_a_row(apart));

        let side = |token: &str, symbol: Side| Choice {
            token: Token::Text { bytes: held(token) },
            symbol,
        };
        let sides = |table: Vec<Choice<Side>>, unsaid: Opt<Unsaid>| {
            described(
                of(vec![always(
                    "side",
                    Shape::Token {
                        read: Binding::SideOf { table },
                        also: vec![Binding::Text],
                        unsaid,
                    },
                )]),
                Vec::new(),
            )
        };
        let silence = |token: &str| Opt::Some {
            value: Unsaid {
                tokens: vec![Token::Text { bytes: held(token) }],
                by: passage(),
            },
        };
        let two = || vec![side("bid", Side::Buy), side("offer", Side::Sell)];
        assert!(is_a_row(sides(two(), Opt::None)));
        assert!(is_a_row(sides(two(), silence("unknown"))));
        // One token, two symbols.
        let both = vec![side("bid", Side::Buy), side("bid", Side::Sell)];
        assert!(!is_a_row(sides(both, Opt::None)));
        // A token the table reads as a side cannot also mean that nothing was said.
        assert!(!is_a_row(sides(two(), silence("offer"))));
    }

    /// A row is what a frame is fitted to, and fitting it reads every place it names.
    #[test]
    fn a_frame_is_fitted_to_a_row() {
        let written = described(of(date_fields()), vec![dated(at(0, 0), at(0, 1), at(0, 2))]);
        let row = compile(written).expect("every place is a place");
        let number = |digits: &str| Node::Number {
            bytes: held(digits),
        };
        let frame = Node::Object {
            members: vec![
                Member {
                    key: held("year"),
                    value: number("2026"),
                },
                Member {
                    key: held("month"),
                    value: number("12"),
                },
                Member {
                    key: held("day"),
                    value: number("7"),
                },
            ],
        };
        match fit(&row, &frame, &Opt::None) {
            Fitted::As { scope } => {
                assert!(scope.values.counts.len() == 3 && scope.values.instants.len() == 1);
                assert!(matches!(scope.values.instants[0], Opt::Some { .. }));
            }
            Fitted::Not { .. } => panic!("the frame is as described"),
        }
        // The same use of a number place, to see that both kinds of place are held to their own.
        let by_count = described(
            of(vec![always("ts", count())]),
            vec![Instant {
                clock: Code {
                    registry: held("clock"),
                    code: held("a venue's clock"),
                },
                precision: Precision::of(PosMag::from_u64(1).expect("one is not zero")),
                made: Made::Count {
                    count: NumberAt { out: 0, at: 0 },
                    step: Precision::of(PosMag::from_u64(1).expect("one is not zero")),
                },
            }],
        );
        // `ts` is bound as a count, and the instant names a number: there is none.
        assert!(!is_a_row(by_count));
    }

    // What a number is in. Each description below is one group and the outputs named.

    fn number(measure: Measure) -> Shape {
        token(Binding::Number {
            written: Written::Text,
            exponents: Exponents::None,
            scale: PosQ::one(),
            measure,
            unbound_text: false,
        })
    }

    fn a_key() -> Shape {
        token(Binding::Key {
            registry: held("a registry"),
            written: Written::Text,
        })
    }

    fn stated(name: &str) -> NameSlot {
        NameSlot::Stated {
            code: Code {
                registry: held("a registry"),
                code: held(name),
            },
        }
    }

    fn key_at(out: usize, at: usize) -> NameSlot {
        NameSlot::At {
            key: KeyAt { out, at },
        }
    }

    /// The number at a place, as it is.
    fn the_number(out: usize, at: usize) -> NumberSlot {
        NumberSlot {
            inputs: vec![NumberAt { out, at }],
            expr: ScalarExpr::Input { name: 0 },
        }
    }

    /// An amount of an asset: one the row states, or the one a key names.
    fn amount_of(asset: NameSlot) -> Measure {
        Measure::Stated {
            numerator: StatedDimension::Asset { asset },
            denominator: Opt::None,
        }
    }

    /// An output keyed by the key at a place, given in the group a chain of lists leads to.
    fn output(scope: Vec<usize>, first: KeyAt, written: Template) -> Output {
        Output {
            changes: Opt::None,
            sequence: Opt::None,
            by: vec![passage()],
            scope,
            condition: Condition::Always,
            key: Key {
                registry: held("entries"),
                first,
                more: Vec::new(),
                at: Opt::None,
                seq: Opt::None,
            },
            valid: Opt::None,
            written,
        }
    }

    fn at_root(written: Template) -> Output {
        output(Vec::new(), KeyAt { out: 0, at: 0 }, written)
    }

    fn gives(shape: Shape, outputs: Vec<Output>) -> bool {
        is_a_row(Description {
            request: Opt::None,
            message: Group {
                shape,
                instants: Vec::new(),
            },
            outputs,
        })
    }

    fn level_now(listing: NameSlot, price: NumberSlot, qty: NumberSlot) -> Template {
        Template::Venue {
            listing,
            entry: VenueTemplate::LevelNow {
                protocol: stated("a book"),
                side: SideSlot::Stated { side: Side::Buy },
                price,
                qty,
            },
        }
    }

    /// A level: a listing's key, a price and a quantity, entered by these slots.
    fn level(price: NumberSlot, qty: NumberSlot) -> bool {
        gives(
            of(vec![
                always("id", a_key()),
                always("price", number(Measure::SubjectPrice)),
                always("qty", number(Measure::SubjectQuantity)),
            ]),
            vec![at_root(level_now(key_at(0, 0), price, qty))],
        )
    }

    /// A book of one side: its levels, each a price and a quantity read by these slots.
    fn book(price: NumberSlot, qty: NumberSlot) -> bool {
        let a_level = Group {
            shape: Shape::Tuple {
                parts: vec![
                    number(Measure::SubjectPrice),
                    number(Measure::SubjectQuantity),
                ],
            },
            instants: Vec::new(),
        };
        let side = |price: NumberSlot, qty: NumberSlot| Levels::List {
            list: 0,
            when: Condition::Always,
            each: LevelSlots { price, qty },
        };
        gives(
            of(vec![
                always("id", a_key()),
                always(
                    "bids",
                    Shape::List {
                        element: Box::new(a_level),
                    },
                ),
            ]),
            vec![at_root(Template::Venue {
                listing: key_at(0, 0),
                entry: VenueTemplate::BookSnapshot {
                    protocol: stated("a book"),
                    bids: side(price, qty),
                    asks: side(the_number(0, 0), the_number(0, 1)),
                    extent: ExtentSlot::Stated {
                        extent: BookExtent::Whole,
                    },
                },
            })],
        )
    }

    /// A price slot takes a price of the subject and a quantity slot a quantity of it, whether
    /// a binding fills it or an expression does. Zero alone is of either.
    #[test]
    fn a_price_slot_takes_a_price_and_a_quantity_slot_a_quantity() {
        assert!(level(the_number(0, 0), the_number(0, 1)));
        // A quantity where a price is taken, and a price where a quantity is.
        assert!(!level(the_number(0, 1), the_number(0, 1)));
        assert!(!level(the_number(0, 0), the_number(0, 0)));

        let over = |expr: ScalarExpr<usize>| NumberSlot {
            inputs: vec![NumberAt { out: 0, at: 0 }, NumberAt { out: 0, at: 1 }],
            expr,
        };
        let price = || Box::new(ScalarExpr::Input { name: 0 });
        let qty = || Box::new(ScalarExpr::Input { name: 1 });
        let constant = |value: Q| Box::new(ScalarExpr::Const { value });
        // `1 - price` takes a price from a pure number, and fills nothing.
        let one_less = over(ScalarExpr::Add {
            a: constant(Q::one()),
            b: Box::new(ScalarExpr::Neg { a: price() }),
        });
        assert!(!level(one_less, the_number(0, 1)));
        // A price times a quantity is not a price. Twice a price is one.
        let notional = over(ScalarExpr::Mul {
            a: price(),
            b: qty(),
        });
        assert!(!level(notional, the_number(0, 1)));
        let doubled = over(ScalarExpr::Mul {
            a: constant(Q::from_u64(2)),
            b: price(),
        });
        assert!(level(doubled, the_number(0, 1)));
        // The greater of a quantity and zero is a quantity. The greater of it and one is not.
        let floored = |floor: Q| {
            over(ScalarExpr::Greatest {
                a: qty(),
                b: constant(floor),
            })
        };
        assert!(level(the_number(0, 0), floored(Q::zero())));
        assert!(!level(the_number(0, 0), floored(Q::one())));

        // A level of a book is held to the same, read from the level's own group.
        assert!(book(the_number(0, 0), the_number(0, 1)));
        assert!(!book(the_number(0, 1), the_number(0, 1)));
        assert!(!book(the_number(0, 0), the_number(0, 0)));
    }

    /// A posting read from a frame that states two amounts, each with its own currency (what
    /// was posted, and a fee), and a rebate in an asset the row states.
    fn posting(asset: NameSlot, posted: NumberSlot, balance: Opt<NumberSlot>) -> bool {
        let money = |currency: usize| {
            of(vec![
                always("value", number(amount_of(key_at(0, currency)))),
                always("currency", a_key()),
            ])
        };
        gives(
            of(vec![
                // The keys: the account, then each amount's currency. The numbers: what was
                // posted, the fee, the rebate.
                always("account", a_key()),
                always("amount", money(1)),
                always("fee", money(2)),
                always("rebate", number(amount_of(stated("USD")))),
            ]),
            vec![at_root(Template::Keeper {
                account: key_at(0, 0),
                entry: KeeperTemplate::Posting {
                    term: ProvisionSlot {
                        source: stated("a fee schedule"),
                        locator: TextSlot::Stated {
                            stated: held("section 2"),
                        },
                    },
                    cause: CodeSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    asset,
                    target: TargetSlot::Balance,
                    posted,
                    resulting_balance: balance,
                },
            })],
        )
    }

    /// A posting's amount is an amount of the asset the posting names: the same key of the
    /// frame, or the same code of the row.
    #[test]
    fn an_amount_is_of_the_asset_its_entry_names() {
        // What was posted, in the currency the frame states it in.
        assert!(posting(key_at(0, 1), the_number(0, 0), Opt::None));
        // The fee is an amount of the fee's currency, which another key names.
        assert!(!posting(key_at(0, 1), the_number(0, 1), Opt::None));
        assert!(posting(key_at(0, 2), the_number(0, 1), Opt::None));
        // An asset the row states is itself and no other.
        assert!(posting(stated("USD"), the_number(0, 2), Opt::None));
        assert!(!posting(stated("BTC"), the_number(0, 2), Opt::None));
        // What a key will name is not what the row states, whatever the frame says.
        assert!(!posting(stated("USD"), the_number(0, 0), Opt::None));
        // The balance a posting leaves is held to the asset as the amount is.
        let balance = |at: usize| Opt::Some {
            value: the_number(0, at),
        };
        assert!(posting(key_at(0, 1), the_number(0, 0), balance(0)));
        assert!(!posting(key_at(0, 1), the_number(0, 0), balance(1)));
    }

    /// A publisher's report of a number, in the unit the row states for it.
    fn report(
        value: NumberSlot,
        numerator: StatedDimension,
        denominator: Opt<StatedDimension>,
    ) -> bool {
        let asset = |name: &str| StatedDimension::Asset {
            asset: stated(name),
        };
        let in_unit = |numerator: StatedDimension, denominator: Opt<StatedDimension>| {
            number(Measure::Stated {
                numerator,
                denominator,
            })
        };
        gives(
            of(vec![
                always("id", a_key()),
                always(
                    "rate",
                    in_unit(
                        asset("USD"),
                        Opt::Some {
                            value: asset("BTC"),
                        },
                    ),
                ),
                always("dollars", in_unit(asset("USD"), Opt::None)),
                always("coins", in_unit(asset("BTC"), Opt::None)),
                always("n", in_unit(StatedDimension::Count, Opt::None)),
            ]),
            vec![at_root(Template::Publisher {
                party: stated("a publisher"),
                quantity: stated("an index"),
                entry: ReportTemplate::Number {
                    value,
                    in_unit: UnitSlot {
                        numerator,
                        denominator,
                    },
                    revises: Opt::None,
                },
            })],
        )
    }

    /// A number its entry carries a unit for is in that unit.
    #[test]
    fn a_number_is_in_the_unit_its_entry_states() {
        let asset = |name: &str| StatedDimension::Asset {
            asset: stated(name),
        };
        let per = |name: &str| Opt::Some { value: asset(name) };
        assert!(report(the_number(0, 0), asset("USD"), per("BTC")));
        // The other way up is another unit, and so is the numerator alone.
        assert!(!report(the_number(0, 0), asset("BTC"), per("USD")));
        assert!(!report(the_number(0, 0), asset("USD"), Opt::None));
        // Dollars over coins are dollars for a coin.
        let quotient = NumberSlot {
            inputs: vec![NumberAt { out: 0, at: 1 }, NumberAt { out: 0, at: 2 }],
            expr: ScalarExpr::DivOr {
                a: Box::new(ScalarExpr::Input { name: 0 }),
                b: Box::new(ScalarExpr::Input { name: 1 }),
                otherwise: Box::new(ScalarExpr::Const { value: Q::zero() }),
            },
        };
        assert!(report(quotient, asset("USD"), per("BTC")));
        // A count is a pure number: it fills a ratio, and a unit over itself, and not dollars.
        assert!(report(the_number(0, 3), StatedDimension::Ratio, Opt::None));
        assert!(report(the_number(0, 3), asset("USD"), per("USD")));
        assert!(!report(the_number(0, 3), asset("USD"), Opt::None));
    }

    /// A listing's tick as a term, a quantity the frame names by a key as its venue's
    /// statement, and a step of two named numbers.
    fn terms(tick: NumberSlot, projection: NameSlot, second_field: NumberSlot) -> bool {
        let named = |quantity: NameSlot| number(Measure::SubjectNamed { quantity });
        gives(
            of(vec![
                // The keys: the listing, then the name of the statistic. The numbers: the
                // tick, the strike, the statistic's value.
                always("id", a_key()),
                always("tick", named(stated("tick"))),
                always("strike", named(stated("strike"))),
                always("field", a_key()),
                always("value", named(key_at(0, 1))),
            ]),
            vec![
                at_root(Template::Venue {
                    listing: key_at(0, 0),
                    entry: VenueTemplate::ListingTerms {
                        params: vec![
                            ParamSlot {
                                quantity: stated("strike"),
                                value: ValueSlot::Number {
                                    value: the_number(0, 1),
                                },
                            },
                            ParamSlot {
                                quantity: stated("tick"),
                                value: ValueSlot::Number { value: tick },
                            },
                        ],
                        trading_state: Opt::None,
                    },
                }),
                at_root(Template::Venue {
                    listing: key_at(0, 0),
                    entry: VenueTemplate::Attestation {
                        projection,
                        value: the_number(0, 2),
                    },
                }),
                at_root(Template::Venue {
                    listing: key_at(0, 0),
                    entry: VenueTemplate::InterestStep {
                        interest: stated("an order"),
                        protocol: stated("a book"),
                        step: stated("resting"),
                        account: Opt::None,
                        fields: vec![
                            NamedSlot {
                                quantity: stated("tick"),
                                value: the_number(0, 0),
                            },
                            NamedSlot {
                                quantity: stated("strike"),
                                value: second_field,
                            },
                        ],
                        deadline: Opt::None,
                        causing_act: Opt::None,
                        spawned_interest: Opt::None,
                    },
                }),
            ],
        )
    }

    /// A parameter's number, a step's named number and a venue's stated quantity are each of
    /// the quantity they are named for: the same code of the row, or the same key of the frame.
    #[test]
    fn a_named_number_is_of_the_quantity_it_is_named_for() {
        assert!(terms(the_number(0, 0), key_at(0, 1), the_number(0, 1)));
        // The strike's number is not the tick, as a parameter or as a step's field.
        assert!(!terms(the_number(0, 1), key_at(0, 1), the_number(0, 1)));
        assert!(!terms(the_number(0, 0), key_at(0, 1), the_number(0, 0)));
        // What one key names is not what another names, nor what the row states.
        assert!(!terms(the_number(0, 0), key_at(0, 0), the_number(0, 1)));
        assert!(!terms(the_number(0, 0), stated("tick"), the_number(0, 1)));
    }

    /// A trade whose legs each name an instrument, with the leg's quantity and price in these.
    fn trade(leg_qty: Measure, leg_price: Measure) -> bool {
        let leg = Group {
            shape: of(vec![
                always("instrument", a_key()),
                always("qty", number(leg_qty)),
                always("price", number(leg_price)),
            ]),
            instants: Vec::new(),
        };
        gives(
            of(vec![
                always("id", a_key()),
                always("price", number(Measure::SubjectPrice)),
                always("qty", number(Measure::SubjectQuantity)),
                always(
                    "legs",
                    Shape::List {
                        element: Box::new(leg),
                    },
                ),
            ]),
            vec![at_root(Template::Venue {
                listing: key_at(0, 0),
                entry: VenueTemplate::Trade {
                    protocol: stated("a book"),
                    trade_id: CodeSlot::At {
                        key: KeyAt { out: 0, at: 0 },
                    },
                    aggressor_side: SideSlot::Stated { side: Side::Buy },
                    price: the_number(0, 0),
                    qty: the_number(0, 1),
                    legs: Opt::Some {
                        value: Legs {
                            list: 0,
                            each: LegSlots {
                                instrument: key_at(0, 0),
                                signed_qty: the_number(0, 0),
                                price: Opt::Some {
                                    value: the_number(0, 1),
                                },
                            },
                        },
                    },
                },
            })],
        )
    }

    /// A leg's quantity is an amount of the instrument the leg names, and its price is the
    /// price of that instrument. Neither is the listing's, and a key is the key of its own
    /// group: the leg's first key is not the trade's.
    #[test]
    fn a_leg_s_numbers_are_of_the_leg_s_instrument() {
        let price_of_it = || Measure::PriceOf {
            instrument: key_at(0, 0),
        };
        assert!(trade(amount_of(key_at(0, 0)), price_of_it()));
        assert!(!trade(Measure::SubjectQuantity, price_of_it()));
        assert!(!trade(amount_of(key_at(0, 0)), Measure::SubjectPrice));
        // One group outward, the first key is the trade's listing.
        assert!(!trade(amount_of(key_at(1, 0)), price_of_it()));
    }

    /// A measure names a thing by a key only where that key is a place, whether or not any
    /// slot reads the number.
    #[test]
    fn a_measure_names_a_key_that_is_there() {
        let priced_by = |instrument: NameSlot| {
            gives(
                of(vec![
                    always("id", a_key()),
                    always("price", number(Measure::PriceOf { instrument })),
                ]),
                Vec::new(),
            )
        };
        assert!(priced_by(key_at(0, 0)));
        assert!(priced_by(stated("an instrument")));
        // The group binds one key, and there is no group around the root.
        assert!(!priced_by(key_at(0, 1)));
        assert!(!priced_by(key_at(1, 0)));
    }

    /// What a number is in goes by its place among its group's numbers, in the order fitting
    /// binds them: a token's first reading before its others, and a map's key before what its
    /// member holds.
    #[test]
    fn a_number_s_measure_is_at_its_place() {
        let plain = |measure: Measure| Binding::Number {
            written: Written::Text,
            exponents: Exponents::None,
            scale: PosQ::one(),
            measure,
            unbound_text: false,
        };
        // One token read as a quantity and also as a price.
        let twice_read = |price: NumberSlot, qty: NumberSlot| {
            gives(
                of(vec![
                    always("id", a_key()),
                    always(
                        "both",
                        Shape::Token {
                            read: plain(Measure::SubjectQuantity),
                            also: vec![plain(Measure::SubjectPrice)],
                            unsaid: Opt::None,
                        },
                    ),
                ]),
                vec![at_root(level_now(key_at(0, 0), price, qty))],
            )
        };
        assert!(twice_read(the_number(0, 1), the_number(0, 0)));
        assert!(!twice_read(the_number(0, 0), the_number(0, 1)));

        // A map from prices to quantities, a level given for each member.
        let by_price = |price: NumberSlot, qty: NumberSlot| {
            gives(
                of(vec![
                    always("id", a_key()),
                    always(
                        "levels",
                        Shape::Map {
                            key: plain(Measure::SubjectPrice),
                            element: Box::new(Group {
                                shape: number(Measure::SubjectQuantity),
                                instants: Vec::new(),
                            }),
                        },
                    ),
                ]),
                vec![output(
                    vec![0],
                    KeyAt { out: 1, at: 0 },
                    level_now(key_at(1, 0), price, qty),
                )],
            )
        };
        assert!(by_price(the_number(0, 0), the_number(0, 1)));
        assert!(!by_price(the_number(0, 1), the_number(0, 0)));
    }
}
