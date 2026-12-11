//! Simultaneous native updates of finite-support maps with arbitrary future keys.
//!
//! Template coordinates denote one arbitrary cell, not a price bin or a canonical state.
//! Every access reads the same original map. Equal native keys therefore have equal lookup
//! values and receive the sum of all their original increments exactly once. An untouched
//! cell still sees the complete simultaneous change to the original global coordinates.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::num::{Cmp, Q};
use crate::opt::Opt;
use crate::policy_expression::expression_is_constant;
use crate::policy_invariant::{
    event_claims, event_update, expression_in_dimension, state_indices_valid, InvariantClaimGroup,
    InvariantProgram, InvariantWitness, StateConstraint,
};
use crate::policy_operator::{
    add_expression, constant_expression, substitute_expression, subtract_expression,
};

type Expr = ScalarExpr<usize>;

#[derive(Clone)]
pub struct MapCell {
    pub key: Vec<Q>,
    /// Observed amounts are constants; an unobserved original amount or mark retains
    /// its world coordinate and the source initial relation that constrains it.
    pub values: Vec<Expr>,
}

/// The source owns the complete initial map and the rule for an absent key. A default
/// supplied for an unread native cell does not establish this correspondence.
#[derive(Clone)]
pub struct MapSchema {
    pub key: Vec<usize>,
    pub values: Vec<usize>,
    pub initial: Vec<MapCell>,
    pub default_values: Vec<Q>,
}

/// One original native lookup and additive update. Key tuples preserve independent native
/// identities (for example order and exact price); a hash is not an equality witness.
#[derive(Clone)]
pub struct MapAccess {
    pub key: Vec<Expr>,
    pub values: Vec<usize>,
    pub increments: Vec<Expr>,
}

/// A source-owned aggregate of one contribution over every owned map cell. Its relation to
/// the full map is established initially and preserved by the aggregate and frame claims.
#[derive(Clone)]
pub struct MapAggregate {
    pub coordinate: usize,
    pub contribution: Expr,
}

#[derive(Clone)]
pub struct MapClaimGroup {
    pub state: Vec<usize>,
    pub claims: InvariantClaimGroup,
}

fn multiply(left: &Expr, right: &Expr) -> Expr {
    Expr::Mul {
        a: Box::new(left.clone()),
        b: Box::new(right.clone()),
    }
}

fn input(index: usize) -> Expr {
    Expr::Input { name: index }
}

fn contains(indices: &[usize], coordinate: usize) -> bool {
    let mut index = 0;
    let mut found = false;
    while index < indices.len() {
        found |= indices[index] == coordinate;
        index += 1;
    }
    found
}

fn append_indices(indices: &mut Vec<usize>, added: &[usize]) {
    let mut index = 0;
    while index < added.len() {
        indices.push(added[index]);
        index += 1;
    }
}

fn independent(expression: &Expr, coordinates: &[usize]) -> bool {
    let mut index = 0;
    let mut valid = true;
    while index < coordinates.len() && valid {
        valid = expression_is_constant(expression, coordinates[index]);
        index += 1;
    }
    valid
}

fn key_less(left: &[Q], right: &[Q]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut index = 0;
    let mut order = Cmp::Equal;
    while index < left.len() && matches!(order, Cmp::Equal) {
        order = left[index].compare(&right[index]);
        index += 1;
    }
    matches!(order, Cmp::Less)
}

/// Canonical exact-key order validates a complete initial map in one pass. A source
/// compiler may sort its retained native identities; it may not merge unequal keys or
/// discard a repeated key. Later cell claims need only their own shape, so checking a
/// large source inventory does not rescan every earlier key for every emitted claim.
pub fn map_initial_valid(schema: &MapSchema) -> bool {
    if schema.key.is_empty()
        || schema.values.is_empty()
        || schema.default_values.len() != schema.values.len()
    {
        return false;
    }
    let mut index = 0;
    let mut valid = true;
    while index < schema.initial.len() && valid {
        let key_shape = schema.initial[index].key.len() == schema.key.len();
        let value_shape = schema.initial[index].values.len() == schema.values.len();
        let ordered = if index == 0 {
            true
        } else {
            key_less(&schema.initial[index - 1].key, &schema.initial[index].key)
        };
        valid = key_shape & value_shape & ordered;
        index += 1;
    }
    valid
}

/// Template, original state and lookup coordinates have different meanings. Their storage
/// must be distinct even when two dynamic native keys evaluate to the same value.
pub fn map_coordinates(
    dimension: usize,
    globals: &[usize],
    schema: &MapSchema,
    accesses: &[MapAccess],
) -> Opt<Vec<usize>> {
    if schema.key.is_empty()
        || schema.values.is_empty()
        || schema.default_values.len() != schema.values.len()
    {
        return Opt::None;
    }
    let mut coordinates = Vec::new();
    append_indices(&mut coordinates, globals);
    append_indices(&mut coordinates, &schema.key);
    append_indices(&mut coordinates, &schema.values);
    let mut index = 0;
    let mut valid = true;
    while index < accesses.len() && valid {
        let access = &accesses[index];
        let key_valid = access.key.len() == schema.key.len();
        let values_valid = access.values.len() == schema.values.len();
        let increments_valid = access.increments.len() == schema.values.len();
        valid = key_valid & values_valid & increments_valid;
        append_indices(&mut coordinates, &access.values);
        index += 1;
    }
    if !valid || !state_indices_valid(dimension, &coordinates) {
        return Opt::None;
    }
    let mut templates = schema.key.clone();
    append_indices(&mut templates, &schema.values);
    let mut lookup = Vec::new();
    index = 0;
    while index < accesses.len() {
        append_indices(&mut lookup, &accesses[index].values);
        index += 1;
    }
    index = 0;
    while index < accesses.len() && valid {
        let access = &accesses[index];
        let mut part = 0;
        while part < access.key.len() && valid {
            let expression = &access.key[part];
            let in_dimension = expression_in_dimension(expression, dimension);
            let no_template = independent(expression, &templates);
            let no_lookup = independent(expression, &lookup);
            valid = in_dimension & no_template & no_lookup;
            part += 1;
        }
        part = 0;
        while part < access.increments.len() && valid {
            let expression = &access.increments[part];
            let in_dimension = expression_in_dimension(expression, dimension);
            let no_template = independent(expression, &templates);
            valid = in_dimension & no_template;
            part += 1;
        }
        index += 1;
    }
    if valid {
        Opt::Some { value: coordinates }
    } else {
        Opt::None
    }
}

fn scalar_equal(left: &Expr, right: &Expr) -> Expr {
    if left == right {
        return constant_expression(&Q::one());
    }
    Expr::IfLe {
        a: Box::new(left.clone()),
        b: Box::new(right.clone()),
        when_le: Box::new(Expr::IfLe {
            a: Box::new(right.clone()),
            b: Box::new(left.clone()),
            when_le: Box::new(constant_expression(&Q::one())),
            otherwise: Box::new(constant_expression(&Q::zero())),
        }),
        otherwise: Box::new(constant_expression(&Q::zero())),
    }
}

/// Exactly one when all native key components agree, otherwise exactly zero.
pub fn map_key_equal(left: &[Expr], right: &[Expr]) -> Opt<Expr> {
    if left.len() != right.len() {
        return Opt::None;
    }
    let mut result = constant_expression(&Q::one());
    let mut index = 0;
    while index < left.len() {
        result = multiply(&result, &scalar_equal(&left[index], &right[index]));
        index += 1;
    }
    Opt::Some { value: result }
}

fn next_component(accesses: &[MapAccess], chosen: &MapAccess, component: usize) -> Opt<Expr> {
    if component >= chosen.values.len() {
        return Opt::None;
    }
    let mut value = input(chosen.values[component]);
    let mut index = 0;
    while index < accesses.len() {
        let access = &accesses[index];
        if access.values.len() != chosen.values.len()
            || access.increments.len() != chosen.values.len()
        {
            return Opt::None;
        }
        let same = match map_key_equal(&chosen.key, &access.key) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        value = add_expression(&value, &multiply(&same, &access.increments[component]));
        index += 1;
    }
    Opt::Some { value }
}

/// The original lookup plus every original increment at the selected exact key. Repeated
/// access to one cell is a simultaneous sum, never sequential reuse of a changed lookup.
pub fn map_next_values(accesses: &[MapAccess], selected: usize) -> Opt<Vec<Expr>> {
    if selected >= accesses.len() {
        return Opt::None;
    }
    let chosen = &accesses[selected];
    let mut values = Vec::new();
    let mut component = 0;
    while component < chosen.values.len() {
        let value = match next_component(accesses, chosen, component) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        values.push(value);
        component += 1;
    }
    Opt::Some { value: values }
}

fn identity(dimension: usize) -> Vec<Expr> {
    let mut result = Vec::new();
    let mut coordinate = 0;
    while coordinate < dimension {
        result.push(input(coordinate));
        coordinate += 1;
    }
    result
}

fn bind_coordinates(
    coordinates: &[usize],
    values: &[Expr],
    mut substitution: Vec<Expr>,
) -> Opt<Vec<Expr>> {
    if coordinates.len() != values.len() {
        return Opt::None;
    }
    let mut index = 0;
    while index < values.len() {
        if coordinates[index] >= substitution.len() {
            return Opt::None;
        }
        substitution[coordinates[index]] = values[index].clone();
        index += 1;
    }
    Opt::Some {
        value: substitution,
    }
}

/// Bind one template to original native key/value expressions on the same global successor.
pub fn bind_map_cell(
    schema: &MapSchema,
    key: &[Expr],
    values: &[Expr],
    substitution: Vec<Expr>,
) -> Opt<Vec<Expr>> {
    let substitution = match bind_coordinates(&schema.key, key, substitution) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    bind_coordinates(&schema.values, values, substitution)
}

fn values_at(access: &MapAccess) -> Vec<Expr> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < access.values.len() {
        result.push(input(access.values[index]));
        index += 1;
    }
    result
}

/// Equality of original lookups at coincident native keys follows from map semantics. Both
/// signs of each equality are constructed here, not supplied by a policy witness.
fn previous_alias_constraints(accesses: &[MapAccess], index: usize) -> Opt<Vec<Expr>> {
    if index >= accesses.len() {
        return Opt::None;
    }
    let mut result = Vec::new();
    let current = &accesses[index];
    let mut earlier = 0;
    while earlier < index {
        let previous = &accesses[earlier];
        if current.values.len() != previous.values.len() {
            return Opt::None;
        }
        let same = match map_key_equal(&current.key, &previous.key) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let mut component = 0;
        while component < current.values.len() {
            let difference = subtract_expression(
                &input(current.values[component]),
                &input(previous.values[component]),
            );
            let equality = multiply(&same, &difference);
            result.push(equality.clone());
            result.push(Expr::Neg {
                a: Box::new(equality),
            });
            component += 1;
        }
        earlier += 1;
    }
    Opt::Some { value: result }
}

pub fn map_alias_constraints(accesses: &[MapAccess]) -> Opt<Vec<Expr>> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < accesses.len() {
        let previous = match previous_alias_constraints(accesses, index) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let mut part = 0;
        while part < previous.len() {
            result.push(previous[part].clone());
            part += 1;
        }
        index += 1;
    }
    Opt::Some { value: result }
}

fn original_successor(program: &InvariantProgram, event: usize) -> Opt<Vec<Expr>> {
    if event >= program.events.len() {
        return Opt::None;
    }
    let source = &program.events[event];
    let mut index = 0;
    let mut valid = true;
    while index < source.updated.len() && valid {
        valid = contains(&program.state, source.updated[index]);
        index += 1;
    }
    if !valid {
        return Opt::None;
    }
    match event_update(program.dimension, &source.updated, &source.transition) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some {
            value: value.substitution,
        },
    }
}

/// The predicate's selected-cell successor includes every simultaneous native global update.
/// For an arbitrary unequal cell, its key/value template coordinates retain their identity.
pub fn map_event_predicate(
    program: &InvariantProgram,
    event: usize,
    schema: &MapSchema,
    accesses: &[MapAccess],
    selected: Opt<usize>,
    predicate: &Expr,
) -> Opt<Expr> {
    match map_coordinates(program.dimension, &program.state, schema, accesses) {
        Opt::None => return Opt::None,
        Opt::Some { value: _ } => {}
    }
    let substitution = match original_successor(program, event) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut templates = schema.key.clone();
    append_indices(&mut templates, &schema.values);
    let mut global = 0;
    let mut source_valid = true;
    while global < program.state.len() && source_valid {
        source_valid = independent(&substitution[program.state[global]], &templates);
        global += 1;
    }
    if !source_valid {
        return Opt::None;
    }
    let substitution = match selected {
        Opt::None => substitution,
        Opt::Some { value: index } => {
            let values = match map_next_values(accesses, index) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value,
            };
            match bind_map_cell(schema, &accesses[index].key, &values, substitution) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value,
            }
        }
    };
    substitute_expression(predicate, &substitution)
}

/// Premises for the arbitrary-cell frame case: the template key differs from every selected
/// native key. No old map value is assumed zero, and changed globals are not framed away.
pub fn map_unequal_constraints(schema: &MapSchema, accesses: &[MapAccess]) -> Opt<Vec<Expr>> {
    let mut key = Vec::new();
    let mut component = 0;
    while component < schema.key.len() {
        key.push(input(schema.key[component]));
        component += 1;
    }
    let mut constraints = Vec::new();
    let mut index = 0;
    while index < accesses.len() {
        let same = match map_key_equal(&key, &accesses[index].key) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        constraints.push(Expr::Neg { a: Box::new(same) });
        index += 1;
    }
    Opt::Some { value: constraints }
}

fn first_key(accesses: &[MapAccess], index: usize) -> Opt<Expr> {
    if index >= accesses.len() {
        return Opt::None;
    }
    let mut first = constant_expression(&Q::one());
    let mut earlier = 0;
    while earlier < index {
        let same = match map_key_equal(&accesses[index].key, &accesses[earlier].key) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        first = multiply(
            &first,
            &subtract_expression(&constant_expression(&Q::one()), &same),
        );
        earlier += 1;
    }
    Opt::Some { value: first }
}

/// The total value change at all touched cells, counting each exact native key once. A
/// separate arbitrary-cell frame obligation must establish that every untouched cell's
/// value is unchanged, including any dependence on changed global marks or exchange rates.
pub fn map_aggregate_change(
    program: &InvariantProgram,
    event: usize,
    schema: &MapSchema,
    accesses: &[MapAccess],
    value: &Expr,
) -> Opt<Expr> {
    match map_coordinates(program.dimension, &program.state, schema, accesses) {
        Opt::None => return Opt::None,
        Opt::Some { value: _ } => {}
    }
    let mut result = constant_expression(&Q::zero());
    let mut index = 0;
    while index < accesses.len() {
        let before = match bind_map_cell(
            schema,
            &accesses[index].key,
            &values_at(&accesses[index]),
            identity(program.dimension),
        ) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let before = match substitute_expression(value, &before) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let after = match map_event_predicate(
            program,
            event,
            schema,
            accesses,
            Opt::Some { value: index },
            value,
        ) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let first = match first_key(accesses, index) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        result = add_expression(
            &result,
            &multiply(&first, &subtract_expression(&after, &before)),
        );
        index += 1;
    }
    Opt::Some { value: result }
}

/// A nonnegative aggregate covers the contributions of every distinct native key
/// touched by this event. Its contribution must itself be one of the map's certified
/// universal predicates. The joint induction supplies the aggregate's equality to the
/// full owned-map sum; this expression does not introduce a new source assumption.
pub fn map_aggregate_bound(
    program: &InvariantProgram,
    schema: &MapSchema,
    accesses: &[MapAccess],
    aggregate: &MapAggregate,
    predicates: &[Expr],
) -> Opt<Expr> {
    if !contains(&program.state, aggregate.coordinate)
        || !map_template_valid(program, schema, &aggregate.contribution)
    {
        return Opt::None;
    }
    match map_coordinates(program.dimension, &program.state, schema, accesses) {
        Opt::None => return Opt::None,
        Opt::Some { value: _ } => {}
    }
    let mut predicate = 0;
    let mut nonnegative = false;
    while predicate < predicates.len() {
        nonnegative |= predicates[predicate] == aggregate.contribution;
        predicate += 1;
    }
    if !nonnegative {
        return Opt::None;
    }
    let mut total = constant_expression(&Q::zero());
    let mut index = 0;
    let mut valid = true;
    while index < accesses.len() && valid {
        match map_lookup_predicate(program, schema, &accesses[index], &aggregate.contribution) {
            Opt::None => valid = false,
            Opt::Some {
                value: contribution,
            } => match first_key(accesses, index) {
                Opt::None => valid = false,
                Opt::Some { value: first } => {
                    total = add_expression(&total, &multiply(&first, &contribution));
                }
            },
        }
        index += 1;
    }
    if valid {
        Opt::Some {
            value: subtract_expression(&input(aggregate.coordinate), &total),
        }
    } else {
        Opt::None
    }
}

/// A template may use global state and its own key/value coordinates, never another lookup
/// or a future outcome. This is independent of whether a particular proof succeeds.
pub fn map_template_valid(
    program: &InvariantProgram,
    schema: &MapSchema,
    expression: &Expr,
) -> bool {
    let mut state = program.state.clone();
    append_indices(&mut state, &schema.key);
    append_indices(&mut state, &schema.values);
    let coordinates_valid = match map_coordinates(program.dimension, &program.state, schema, &[]) {
        Opt::None => false,
        Opt::Some { value: _ } => true,
    };
    coordinates_valid && crate::policy_invariant::state_expression(expression, &state)
}

fn constants(values: &[Q]) -> Vec<Expr> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < values.len() {
        result.push(constant_expression(&values[index]));
        index += 1;
    }
    result
}

/// The retained cell or the source's absent-key rule, streamed one cell at a time. In the
/// default case the native key remains arbitrary; it is never picked from a finite grid.
pub fn map_initial_predicate(
    program: &InvariantProgram,
    schema: &MapSchema,
    selected: Opt<usize>,
    predicate: &Expr,
) -> Opt<Expr> {
    if !map_template_valid(program, schema, predicate) {
        return Opt::None;
    }
    let mut key = Vec::new();
    let mut index = 0;
    while index < schema.key.len() {
        key.push(input(schema.key[index]));
        index += 1;
    }
    let (key, values) = match selected {
        Opt::None => (key, constants(&schema.default_values)),
        Opt::Some { value } => {
            if value >= schema.initial.len() {
                return Opt::None;
            }
            let cell = &schema.initial[value];
            (constants(&cell.key), cell.values.clone())
        }
    };
    let substitution = match bind_map_cell(schema, &key, &values, identity(program.dimension)) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    substitute_expression(predicate, &substitution)
}

/// The default rule is used only outside the complete retained key inventory. This is a
/// semantic map condition; absence from a partial API page cannot supply that inventory.
pub fn map_default_constraints(schema: &MapSchema) -> Opt<Vec<Expr>> {
    let mut key = Vec::new();
    let mut component = 0;
    while component < schema.key.len() {
        key.push(input(schema.key[component]));
        component += 1;
    }
    let mut result = Vec::new();
    let mut index = 0;
    while index < schema.initial.len() {
        let same = match map_key_equal(&key, &constants(&schema.initial[index].key)) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        result.push(Expr::Neg { a: Box::new(same) });
        index += 1;
    }
    Opt::Some { value: result }
}

/// The original predicate at one native lookup. A joint map invariant supplies this fact
/// before every event; it is not a new source restriction on the outcome or the control.
pub fn map_lookup_predicate(
    program: &InvariantProgram,
    schema: &MapSchema,
    access: &MapAccess,
    predicate: &Expr,
) -> Opt<Expr> {
    if !map_template_valid(program, schema, predicate) {
        return Opt::None;
    }
    let substitution = match bind_map_cell(
        schema,
        &access.key,
        &values_at(access),
        identity(program.dimension),
    ) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    substitute_expression(predicate, &substitution)
}

fn claim_state(
    program: &InvariantProgram,
    schema: &MapSchema,
    accesses: &[MapAccess],
) -> Opt<Vec<usize>> {
    if program.bounds.len() != program.dimension {
        return Opt::None;
    }
    let state = match map_coordinates(program.dimension, &program.state, schema, accesses) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut index = program.state.len();
    let mut valid = true;
    while index < state.len() && valid {
        valid = match &program.bounds[state[index]] {
            Opt::None => true,
            Opt::Some { value: _ } => false,
        };
        index += 1;
    }
    let mut templates = schema.key.clone();
    append_indices(&mut templates, &schema.values);
    index = 0;
    while index < program.initial.len() && valid {
        valid = independent(&program.initial[index].remainder, &templates);
        index += 1;
    }
    index = 0;
    while index < program.premises.len() && valid {
        valid = independent(&program.premises[index].remainder, &templates);
        index += 1;
    }
    if valid {
        Opt::Some { value: state }
    } else {
        Opt::None
    }
}

fn map_event_scope_valid(program: &InvariantProgram, schema: &MapSchema, event: usize) -> bool {
    if event >= program.events.len() {
        return false;
    }
    let mut templates = schema.key.clone();
    append_indices(&mut templates, &schema.values);
    let transition = &program.events[event].transition;
    let mut valid = independent(&transition.elapsed, &templates);
    let mut index = 0;
    while index < transition.constraints.len() && valid {
        valid = independent(&transition.constraints[index], &templates);
        index += 1;
    }
    valid
}

fn lift_constraints(
    old: usize,
    new: usize,
    constraints: &[StateConstraint],
) -> Opt<Vec<StateConstraint>> {
    if old > new {
        return Opt::None;
    }
    let mut result = Vec::new();
    let mut index = 0;
    let mut valid = true;
    while index < constraints.len() && valid {
        let constraint = &constraints[index];
        if constraint.coefficients.len() != old {
            valid = false;
        } else {
            let mut coefficients = constraint.coefficients.clone();
            while coefficients.len() < new {
                coefficients.push(Q::zero());
            }
            result.push(StateConstraint {
                coefficients,
                remainder: constraint.remainder.clone(),
            });
        }
        index += 1;
    }
    if valid {
        Opt::Some { value: result }
    } else {
        Opt::None
    }
}

fn append_predicates(state: &[usize], target: &mut Vec<StateConstraint>, expressions: &[Expr]) {
    let mut index = 0;
    while index < expressions.len() {
        target.push(crate::policy_state::state_form(state, &expressions[index]));
        index += 1;
    }
}

fn append_equality(state: &[usize], target: &mut Vec<StateConstraint>, expression: Expr) {
    target.push(crate::policy_state::state_form(state, &expression));
    target.push(crate::policy_state::state_form(
        state,
        &Expr::Neg {
            a: Box::new(expression),
        },
    ));
}

fn map_predicates_valid(
    program: &InvariantProgram,
    schema: &MapSchema,
    predicates: &[Expr],
) -> bool {
    let mut index = 0;
    let mut valid = true;
    while index < predicates.len() && valid {
        valid = map_template_valid(program, schema, &predicates[index]);
        index += 1;
    }
    valid
}

/// Initial original-state premises and every bound predicate at one retained/default cell.
/// The caller streams all retained cells and the arbitrary default case through the same
/// implication checker; a finite selected-key list is never accepted as a universal cover.
pub fn map_initial_claims(
    program: &InvariantProgram,
    schema: &MapSchema,
    predicates: &[Expr],
    selected: Opt<usize>,
) -> Opt<MapClaimGroup> {
    if !map_predicates_valid(program, schema, predicates) {
        return Opt::None;
    }
    let state = match claim_state(program, schema, &[]) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut premises = match lift_constraints(program.state.len(), state.len(), &program.initial) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let source = match lift_constraints(program.state.len(), state.len(), &program.premises) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut index = 0;
    while index < source.len() {
        premises.push(source[index].clone());
        index += 1;
    }
    if matches!(selected, Opt::None) {
        let outside = match map_default_constraints(schema) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        append_predicates(&state, &mut premises, &outside);
    }
    let mut targets = Vec::new();
    index = 0;
    while index < predicates.len() {
        let predicate =
            match map_initial_predicate(program, schema, selected.clone(), &predicates[index]) {
                Opt::None => return Opt::None,
                Opt::Some { value } => value,
            };
        targets.push(crate::policy_state::state_form(&state, &predicate));
        index += 1;
    }
    Opt::Some {
        value: MapClaimGroup {
            state,
            claims: InvariantClaimGroup {
                targets,
                premises,
                bounds: program.bounds.clone(),
            },
        },
    }
}

/// Joint-map facts at every original lookup. These are inductive invariant premises, not
/// new probabilistic restrictions or silently narrowed source outcomes.
pub fn map_lookup_constraints(
    program: &InvariantProgram,
    schema: &MapSchema,
    accesses: &[MapAccess],
    predicates: &[Expr],
) -> Opt<Vec<Expr>> {
    if !map_predicates_valid(program, schema, predicates) {
        return Opt::None;
    }
    let mut result = match map_alias_constraints(accesses) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut access = 0;
    while access < accesses.len() {
        let lookup = match lookup_constraints(program, schema, &accesses[access], predicates) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        let mut index = 0;
        while index < lookup.len() {
            result.push(lookup[index].clone());
            index += 1;
        }
        access += 1;
    }
    Opt::Some { value: result }
}

fn lookup_constraints(
    program: &InvariantProgram,
    schema: &MapSchema,
    access: &MapAccess,
    predicates: &[Expr],
) -> Opt<Vec<Expr>> {
    let mut result = Vec::new();
    let mut index = 0;
    while index < predicates.len() {
        let predicate = match map_lookup_predicate(program, schema, access, &predicates[index]) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        result.push(predicate);
        index += 1;
    }
    Opt::Some { value: result }
}

/// The same original event premises and global invariant support all selected and arbitrary
/// unequal-cell obligations. The complete global successor is retained in every target.
pub fn map_event_claims(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    schema: &MapSchema,
    accesses: &[MapAccess],
    predicates: &[Expr],
    event: usize,
    selected: Opt<usize>,
) -> Opt<MapClaimGroup> {
    if !map_event_scope_valid(program, schema, event) {
        return Opt::None;
    }
    let state = match claim_state(program, schema, accesses) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let original = match event_claims(program, invariant, event) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut premises = match lift_constraints(program.state.len(), state.len(), &original.premises)
    {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let lookups = match map_lookup_constraints(program, schema, accesses, predicates) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    append_predicates(&state, &mut premises, &lookups);
    if matches!(selected, Opt::None) {
        let unequal = match map_unequal_constraints(schema, accesses) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        append_predicates(&state, &mut premises, &unequal);
        append_predicates(&state, &mut premises, predicates);
    }
    let mut targets = Vec::new();
    let mut index = 0;
    while index < predicates.len() {
        let predicate = match map_event_predicate(
            program,
            event,
            schema,
            accesses,
            selected.clone(),
            &predicates[index],
        ) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        targets.push(crate::policy_state::state_form(&state, &predicate));
        index += 1;
    }
    Opt::Some {
        value: MapClaimGroup {
            state,
            claims: InvariantClaimGroup {
                targets,
                premises,
                bounds: original.bounds,
            },
        },
    }
}

/// Both directions of the untouched-cell value equality. In particular a global mark
/// change cannot be omitted merely because the cell's own stored quantity is unchanged.
pub fn map_value_frame(
    program: &InvariantProgram,
    invariant: &InvariantWitness,
    schema: &MapSchema,
    accesses: &[MapAccess],
    predicates: &[Expr],
    event: usize,
    aggregate: &MapAggregate,
) -> Opt<MapClaimGroup> {
    if !contains(&program.state, aggregate.coordinate)
        || !map_template_valid(program, schema, &aggregate.contribution)
    {
        return Opt::None;
    }
    let mut group = match map_event_claims(
        program,
        invariant,
        schema,
        accesses,
        predicates,
        event,
        Opt::None,
    ) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let successor = match map_event_predicate(
        program,
        event,
        schema,
        accesses,
        Opt::None,
        &aggregate.contribution,
    ) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    group.claims.targets = Vec::new();
    append_equality(
        &group.state,
        &mut group.claims.targets,
        subtract_expression(&successor, &aggregate.contribution),
    );
    Opt::Some { value: group }
}
