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
//!
//! Compiling has two answers: this is a row, or it is not one. It keeps no account of the ways
//! a description fails to be one (evidence statement, sections 0 and 6).
//!
//! A group's places are counted as fitting binds them: by type, in the shape's order, a list or
//! a map being one place among its group's lists. A map's member is a group in which the key's
//! binding is one more of its type.

use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::description::{
    AssetFrom, BasisAt, BasisSlot, Binding, Choice, CodeSlot, Condition, CountAt, CountSlot,
    Description, DigestAt, DirectionAt, ExerciseTemplate, FlagAt, FlagSlot, Group, Instant,
    InstantAt, IssuerTemplate, KeeperTemplate, Key, KeyAt, Legs, Levels, Made, NameSlot, NamedSlot,
    NumberAt, NumberSlot, OffsetFrom, Output, ParamSlot, Part, PartiesTemplate, Place,
    ProvisionSlot, ReportTemplate, Shape, SideAt, SideSlot, StatedDimension, TargetSlot, Template,
    TextAt, TextSlot, Token, UnitSlot, Unsaid, ValueSlot, VenueTemplate, VersionSlot,
};
use crate::opt::Opt;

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
        } => token_has_one_reading(read, also, sentinels),
        Shape::List { element } => group_is_sound(element, counts_of(element), env),
        Shape::Map { key, element } => {
            let keyed = binding_has_one_reading(key);
            let within = group_is_sound(element, counts_of_member(key, element), env);
            both(keyed, within)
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

/// A group's counts, and those of the groups its lists and maps hold, in their order.
struct Counted {
    own: Counts,
    lists: Vec<Counted>,
}

fn with_tree(so_far: Vec<Counted>, tree: Counted) -> Vec<Counted> {
    let mut so_far = so_far;
    so_far.push(tree);
    so_far
}

fn tree_of(group: &Group, own: Counts) -> Counted {
    Counted {
        own,
        lists: lists_of(&group.shape, Vec::new()),
    }
}

/// The groups a shape's lists and maps hold, after those found before it, in the shape's order.
fn lists_of(shape: &Shape, so_far: Vec<Counted>) -> Vec<Counted> {
    match shape {
        Shape::List { element } => with_tree(so_far, tree_of(element, counts_of(element))),
        Shape::Map { key, element } => {
            with_tree(so_far, tree_of(element, counts_of_member(key, element)))
        }
        Shape::Object {
            members,
            additional: _,
        } => lists_of_members(members, 0, so_far),
        Shape::Tuple { parts } => lists_of_parts(parts, 0, so_far),
        Shape::Token {
            read: _,
            also: _,
            unsaid: _,
        }
        | Shape::Telling
        | Shape::NotHeld { form: _ } => so_far,
    }
}

fn lists_of_part(part: &Part, so_far: Vec<Counted>) -> Vec<Counted> {
    match part {
        Part::Of {
            key: _,
            presence: _,
            shape,
        } => lists_of(shape, so_far),
        Part::ListOrNone {
            key: _,
            element,
            by: _,
        } => with_tree(so_far, tree_of(element, counts_of(element))),
    }
}

fn lists_of_members(members: &[Part], from: usize, so_far: Vec<Counted>) -> Vec<Counted> {
    if from < members.len() {
        lists_of_members(members, from + 1, lists_of_part(&members[from], so_far))
    } else {
        so_far
    }
}

fn lists_of_parts(parts: &[Shape], from: usize, so_far: Vec<Counted>) -> Vec<Counted> {
    if from < parts.len() {
        lists_of_parts(parts, from + 1, lists_of(&parts[from], so_far))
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
    }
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
        let placed = is_key(env, key.more[i]);
        all = both(all, placed);
        i += 1;
    }
    let timed = optional_instant_is_placed(&key.at, env);
    let numbered = optional_count_is_placed(&key.seq, env);
    both(all, both(timed, numbered))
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

/// A side's levels: the list is one the group has, and what is read at each element is placed
/// from the element's group.
fn levels_are_placed(levels: &Levels, here: &Counted, env: &[Counts]) -> bool {
    if levels.list < here.lists.len() {
        let inner = enclosed(env, here.lists[levels.list].own);
        let when = condition_is_placed(&levels.when, &inner);
        let price = number_is_placed(&levels.each.price, &inner);
        let qty = number_is_placed(&levels.each.qty, &inner);
        both(when, both(price, qty))
    } else {
        false
    }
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
        StatedDimension::Asset { asset } => match asset {
            AssetFrom::Stated { asset: _ } => true,
            AssetFrom::Key { key } => is_key(env, *key),
        },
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
    both(both(when, keyed), both(timed, filled))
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

/// A description as a row, where it is one.
pub fn compile(written: Description) -> Option<Row> {
    let around: Vec<Counts> = Vec::new();
    let own = counts_of(&written.message);
    let shaped = group_is_sound(&written.message, own, &around);
    let root = tree_of(&written.message, own);
    let given = outputs_are_sound(&written.outputs, &root);
    if both(shaped, given) {
        Some(Row { written })
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    //! Claims about which descriptions are rows.

    use super::compile;
    use crate::decimal::Exponents;
    use crate::description::{
        Additional, Binding, Choice, Citation, Code, CountAt, Description, Group, Instant, Made,
        NumberAt, OffsetFrom, Part, Presence, Shape, Token, Unsaid, Written,
    };
    use crate::fit::{fit, Fitted};
    use crate::history::Side;
    use crate::instant::{Offset, Precision};
    use crate::num::{Mag, PosMag};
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
        match fit(&row, &frame) {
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
}
