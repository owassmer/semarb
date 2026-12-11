//! One joint invariant over native global coordinates and arbitrary-key source maps.
//!
//! The source owns every lookup, simultaneous increment and aggregate. The witness owns
//! predicates and implication proofs. Lookup predicates enter an event only as instances
//! of the same map invariant whose retained, default, selected and unequal cases are all
//! checked here. They are never appended to the source transition relation.

use alloc::boxed::Box;
use alloc::vec::Vec;

use crate::amount::ScalarExpr;
use crate::certificate::{RejectReason, Verdict};
use crate::num::Q;
use crate::opt::Opt;
use crate::policy_bellman::BellmanDirection;
use crate::policy_expression::expression_is_constant;
use crate::policy_growth::{
    check_bellman_claim_group, check_bias_bounds, ConditionalMoments, PolicyGrowthWitness,
};
use crate::policy_invariant::{
    check_claim_group, event_claims, event_update, expression_in_dimension, initial_claims,
    state_indices_valid, ImplicationProof, InvariantClaimGroup, InvariantProgram, InvariantWitness,
};
use crate::policy_map::{
    map_aggregate_bound, map_aggregate_change, map_coordinates, map_event_claims,
    map_initial_claims, map_initial_predicate, map_initial_valid, map_lookup_constraints,
    map_template_valid, map_value_frame, MapAccess, MapAggregate, MapClaimGroup, MapSchema,
};
use crate::policy_operator::{add_expression, constant_expression, subtract_expression};
use crate::policy_state::state_form;

type Expr = ScalarExpr<usize>;

#[derive(Clone)]
pub struct MapDeclaration {
    pub schema: MapSchema,
    pub aggregates: Vec<MapAggregate>,
}

#[derive(Clone)]
pub struct MapEvent {
    /// One row per declared source map, in the same order as `MapProgram.maps`.
    pub accesses: Vec<Vec<MapAccess>>,
}

#[derive(Clone)]
pub struct MapProgram {
    pub maps: Vec<MapDeclaration>,
    /// One original access/update declaration per global native event.
    pub events: Vec<MapEvent>,
}

#[derive(Clone)]
pub struct MapInvariantWitness {
    /// Its proof vector is the single stream consumed by the joint checker.
    pub global: InvariantWitness,
    /// One universally quantified predicate list per source map.
    pub predicates: Vec<Vec<Expr>>,
}

/// The cursor describes proof obligations, not financial states. Every caller starts at
/// `GlobalInitial`; the kernel advances it through the entire original source program.
#[derive(Clone)]
pub enum MapClaimCursor {
    GlobalInitial,
    InitialCell {
        map: usize,
        cell: usize,
    },
    InitialAggregate {
        map: usize,
        aggregate: usize,
        default: bool,
    },
    GlobalEvent {
        event: usize,
    },
    EventCell {
        event: usize,
        map: usize,
        access: usize,
    },
    EventAggregate {
        event: usize,
        map: usize,
        aggregate: usize,
        frame: bool,
    },
    Complete,
}

pub struct MapClaimStep {
    pub next: MapClaimCursor,
    pub group: Opt<MapClaimGroup>,
}

fn append_indices(target: &mut Vec<usize>, added: &[usize]) {
    let mut index = 0;
    while index < added.len() {
        target.push(added[index]);
        index += 1;
    }
}

fn contains_coordinate(coordinates: &[usize], coordinate: usize) -> bool {
    let mut index = 0;
    let mut found = false;
    while index < coordinates.len() {
        found |= coordinates[index] == coordinate;
        index += 1;
    }
    found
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

fn append_expressions(group: &mut MapClaimGroup, expressions: &[Expr]) {
    let mut index = 0;
    while index < expressions.len() {
        group
            .claims
            .premises
            .push(state_form(&group.state, &expressions[index]));
        index += 1;
    }
}

fn append_expression(target: &mut Vec<Expr>, expression: Expr) {
    target.push(expression);
}

fn equality_targets(group: &mut MapClaimGroup, expression: Expr) {
    group.claims.targets = Vec::new();
    group
        .claims
        .targets
        .push(state_form(&group.state, &expression));
    group.claims.targets.push(state_form(
        &group.state,
        &Expr::Neg {
            a: Box::new(expression),
        },
    ));
}

fn global_group(program: &InvariantProgram, claims: InvariantClaimGroup) -> MapClaimGroup {
    MapClaimGroup {
        state: program.state.clone(),
        claims,
    }
}

fn template_coordinates(maps: &MapProgram) -> Vec<usize> {
    let mut coordinates = Vec::new();
    let mut index = 0;
    while index < maps.maps.len() {
        append_indices(&mut coordinates, &maps.maps[index].schema.key);
        append_indices(&mut coordinates, &maps.maps[index].schema.values);
        index += 1;
    }
    coordinates
}

fn event_lookup_coordinates(event: &MapEvent) -> Vec<usize> {
    let mut coordinates = Vec::new();
    let mut map = 0;
    while map < event.accesses.len() {
        let mut access = 0;
        while access < event.accesses[map].len() {
            append_indices(&mut coordinates, &event.accesses[map][access].values);
            access += 1;
        }
        map += 1;
    }
    coordinates
}

fn source_independent(program: &InvariantProgram, templates: &[usize]) -> bool {
    let mut valid = independent(&program.wealth.remainder, templates);
    let mut index = 0;
    while index < program.initial.len() && valid {
        valid = independent(&program.initial[index].remainder, templates);
        index += 1;
    }
    index = 0;
    while index < program.premises.len() && valid {
        valid = independent(&program.premises[index].remainder, templates);
        index += 1;
    }
    valid
}

fn event_independent(program: &InvariantProgram, index: usize, templates: &[usize]) -> bool {
    let event = &program.events[index];
    let update = match event_update(program.dimension, &event.updated, &event.transition) {
        Opt::None => return false,
        Opt::Some { value } => value,
    };
    let mut valid = independent(&event.transition.elapsed, templates);
    let mut part = 0;
    while part < event.transition.constraints.len() && valid {
        valid = independent(&event.transition.constraints[part], templates);
        part += 1;
    }
    part = 0;
    while part < program.state.len() && valid {
        valid = independent(&update.substitution[program.state[part]], templates);
        part += 1;
    }
    part = 0;
    while part < event.cash.len() && valid {
        let mut prefix = 0;
        while prefix < event.cash[part].required.len() && valid {
            valid = independent(&event.cash[part].required[prefix], templates);
            prefix += 1;
        }
        part += 1;
    }
    valid
}

fn accesses_independent(event: &MapEvent, templates: &[usize], lookups: &[usize]) -> bool {
    let mut map = 0;
    let mut valid = true;
    while map < event.accesses.len() && valid {
        let mut access = 0;
        while access < event.accesses[map].len() && valid {
            let source = &event.accesses[map][access];
            let mut part = 0;
            while part < source.key.len() && valid {
                let no_template = independent(&source.key[part], templates);
                let no_lookup = independent(&source.key[part], lookups);
                valid = no_template & no_lookup;
                part += 1;
            }
            part = 0;
            while part < source.increments.len() && valid {
                valid = independent(&source.increments[part], templates);
                part += 1;
            }
            access += 1;
        }
        map += 1;
    }
    valid
}

fn declaration_predicates_valid(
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

fn declaration_aggregates_valid(
    program: &InvariantProgram,
    declaration: &MapDeclaration,
    coordinates: &mut Vec<usize>,
) -> bool {
    let mut index = 0;
    let mut valid = true;
    while index < declaration.aggregates.len() && valid {
        let coordinate = declaration.aggregates[index].coordinate;
        let coordinate_valid = contains_coordinate(&program.state, coordinate);
        let expression_valid = map_template_valid(
            program,
            &declaration.schema,
            &declaration.aggregates[index].contribution,
        );
        valid = coordinate_valid & expression_valid;
        coordinates.push(coordinate);
        index += 1;
    }
    valid
}

fn declarations_valid(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
) -> bool {
    let mut map = 0;
    let mut valid = true;
    let mut aggregates = Vec::new();
    while map < maps.maps.len() && valid {
        let initial_valid = map_initial_valid(&maps.maps[map].schema);
        let predicates_valid =
            declaration_predicates_valid(program, &maps.maps[map].schema, &witness.predicates[map]);
        let aggregates_valid =
            declaration_aggregates_valid(program, &maps.maps[map], &mut aggregates);
        valid = initial_valid & predicates_valid & aggregates_valid;
        map += 1;
    }
    valid && state_indices_valid(program.dimension, &aggregates)
}

fn initial_values_valid(dimension: usize, schema: &MapSchema, forbidden: &[usize]) -> bool {
    let mut cell = 0;
    let mut valid = true;
    while cell < schema.initial.len() && valid {
        let mut part = 0;
        while part < schema.initial[cell].values.len() && valid {
            let bounded = expression_in_dimension(&schema.initial[cell].values[part], dimension);
            let original = independent(&schema.initial[cell].values[part], forbidden);
            valid = bounded & original;
            part += 1;
        }
        cell += 1;
    }
    valid
}

fn original_initial_values_valid(program: &InvariantProgram, maps: &MapProgram) -> bool {
    let mut forbidden = template_coordinates(maps);
    let mut event = 0;
    while event < maps.events.len() {
        append_indices(
            &mut forbidden,
            &event_lookup_coordinates(&maps.events[event]),
        );
        event += 1;
    }
    let mut map = 0;
    let mut valid = true;
    while map < maps.maps.len() && valid {
        valid = initial_values_valid(program.dimension, &maps.maps[map].schema, &forbidden);
        map += 1;
    }
    valid
}

/// Validate source identities once, before streaming cells. Initial keys are strictly
/// ordered; template, lookup and global coordinates cannot alias across any native map.
pub fn map_program_valid(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
) -> bool {
    if maps.maps.len() != witness.predicates.len()
        || maps.events.len() != program.events.len()
        || program.bounds.len() != program.dimension
    {
        return false;
    }
    let templates = template_coordinates(maps);
    let mut coordinates = program.state.clone();
    append_indices(&mut coordinates, &templates);
    if !state_indices_valid(program.dimension, &coordinates)
        || !source_independent(program, &templates)
        || !declarations_valid(program, maps, witness)
        || !original_initial_values_valid(program, maps)
    {
        return false;
    }
    let mut index = 0;
    let mut valid = true;
    while index < maps.events.len() && valid {
        let event = &maps.events[index];
        if event.accesses.len() != maps.maps.len() {
            valid = false;
        } else {
            let lookups = event_lookup_coordinates(event);
            let mut all = coordinates.clone();
            append_indices(&mut all, &lookups);
            let coordinate_valid = state_indices_valid(program.dimension, &all);
            let original_valid = event_independent(program, index, &templates);
            let lookup_valid = accesses_independent(event, &templates, &lookups);
            valid = coordinate_valid & original_valid & lookup_valid;
            let mut map = 0;
            while map < maps.maps.len() && valid {
                valid = match map_coordinates(
                    program.dimension,
                    &program.state,
                    &maps.maps[map].schema,
                    &event.accesses[map],
                ) {
                    Opt::None => false,
                    Opt::Some { value: _ } => true,
                };
                map += 1;
            }
        }
        index += 1;
    }
    valid
}

fn append_map_support(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
    event: usize,
    omit: Opt<usize>,
    group: &mut MapClaimGroup,
) -> bool {
    if event >= maps.events.len()
        || maps.events[event].accesses.len() != maps.maps.len()
        || witness.predicates.len() != maps.maps.len()
    {
        return false;
    }
    let mut map = 0;
    let mut valid = true;
    while map < maps.maps.len() && valid {
        let included = match omit {
            Opt::None => true,
            Opt::Some { value } => value != map,
        };
        if included {
            match map_lookup_constraints(
                program,
                &maps.maps[map].schema,
                &maps.events[event].accesses[map],
                &witness.predicates[map],
            ) {
                Opt::None => valid = false,
                Opt::Some { value } => append_expressions(group, &value),
            }
        }
        map += 1;
    }
    valid
}

/// The only event-support constructor for a joint global/map certificate. The returned
/// extra facts are instances of the certified map invariant, not a second source law.
pub fn map_global_event_claims(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
    event: usize,
) -> Opt<MapClaimGroup> {
    let original = match event_claims(program, &witness.global, event) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut group = global_group(program, original);
    if append_map_support(program, maps, witness, event, Opt::None, &mut group) {
        Opt::Some { value: group }
    } else {
        Opt::None
    }
}

/// Global funding claims may additionally use the current aggregate correspondence
/// established by the same joint induction. Each added bound comes from a universally
/// nonnegative cell contribution and the exact full-map sum, with aliased keys counted
/// once. Local cell/frame constructors continue to use the unchanged lookup support.
pub fn map_global_event_claims_with_aggregates(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariant: &MapInvariantWitness,
    event: usize,
) -> Opt<MapClaimGroup> {
    let mut group = match map_global_event_claims(program, maps, invariant, event) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut map = 0;
    while map < maps.maps.len() {
        let declaration = &maps.maps[map];
        let mut aggregate = 0;
        while aggregate < declaration.aggregates.len() {
            match map_aggregate_bound(
                program,
                &declaration.schema,
                &maps.events[event].accesses[map],
                &declaration.aggregates[aggregate],
                &invariant.predicates[map],
            ) {
                Opt::None => {}
                Opt::Some { value } => group.claims.premises.push(state_form(&group.state, &value)),
            }
            aggregate += 1;
        }
        map += 1;
    }
    Opt::Some { value: group }
}

fn initial_aggregate_claims(
    program: &InvariantProgram,
    declaration: &MapDeclaration,
    witness: &InvariantWitness,
    aggregate: usize,
) -> Opt<MapClaimGroup> {
    if aggregate >= declaration.aggregates.len() {
        return Opt::None;
    }
    let aggregate = &declaration.aggregates[aggregate];
    let mut total = constant_expression(&Q::zero());
    let mut cell = 0;
    while cell < declaration.schema.initial.len() {
        let contribution = match map_initial_predicate(
            program,
            &declaration.schema,
            Opt::Some { value: cell },
            &aggregate.contribution,
        ) {
            Opt::None => return Opt::None,
            Opt::Some { value } => value,
        };
        total = add_expression(&total, &contribution);
        cell += 1;
    }
    let original = match initial_claims(program, witness) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let mut group = global_group(program, original);
    equality_targets(
        &mut group,
        subtract_expression(
            &Expr::Input {
                name: aggregate.coordinate,
            },
            &total,
        ),
    );
    Opt::Some { value: group }
}

fn default_value_claims(
    program: &InvariantProgram,
    declaration: &MapDeclaration,
    aggregate: usize,
) -> Opt<MapClaimGroup> {
    if aggregate >= declaration.aggregates.len() {
        return Opt::None;
    }
    let expression = &declaration.aggregates[aggregate].contribution;
    let mut predicates = Vec::new();
    append_expression(&mut predicates, expression.clone());
    append_expression(
        &mut predicates,
        Expr::Neg {
            a: Box::new(expression.clone()),
        },
    );
    map_initial_claims(program, &declaration.schema, &predicates, Opt::None)
}

fn event_aggregate_claims(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
    event: usize,
    map: usize,
    aggregate: usize,
) -> Opt<MapClaimGroup> {
    if map >= maps.maps.len()
        || event >= maps.events.len()
        || aggregate >= maps.maps[map].aggregates.len()
    {
        return Opt::None;
    }
    let declaration = &maps.maps[map];
    let aggregate = &declaration.aggregates[aggregate];
    if aggregate.coordinate >= program.dimension {
        return Opt::None;
    }
    let mut group = match map_global_event_claims(program, maps, witness, event) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let source = &program.events[event];
    let update = match event_update(program.dimension, &source.updated, &source.transition) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let map_change = match map_aggregate_change(
        program,
        event,
        &declaration.schema,
        &maps.events[event].accesses[map],
        &aggregate.contribution,
    ) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let global_change = subtract_expression(
        &update.substitution[aggregate.coordinate],
        &Expr::Input {
            name: aggregate.coordinate,
        },
    );
    equality_targets(&mut group, subtract_expression(&global_change, &map_change));
    Opt::Some { value: group }
}

fn cell_event_claims(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
    event: usize,
    map: usize,
    access: Opt<usize>,
) -> Opt<MapClaimGroup> {
    if map >= maps.maps.len()
        || event >= maps.events.len()
        || map >= maps.events[event].accesses.len()
        || map >= witness.predicates.len()
    {
        return Opt::None;
    }
    let mut group = match map_event_claims(
        program,
        &witness.global,
        &maps.maps[map].schema,
        &maps.events[event].accesses[map],
        &witness.predicates[map],
        event,
        access,
    ) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    if append_map_support(
        program,
        maps,
        witness,
        event,
        Opt::Some { value: map },
        &mut group,
    ) {
        Opt::Some { value: group }
    } else {
        Opt::None
    }
}

fn frame_claims(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
    event: usize,
    map: usize,
    aggregate: usize,
) -> Opt<MapClaimGroup> {
    if map >= maps.maps.len()
        || event >= maps.events.len()
        || aggregate >= maps.maps[map].aggregates.len()
        || map >= maps.events[event].accesses.len()
        || map >= witness.predicates.len()
    {
        return Opt::None;
    }
    let mut group = match map_value_frame(
        program,
        &witness.global,
        &maps.maps[map].schema,
        &maps.events[event].accesses[map],
        &witness.predicates[map],
        event,
        &maps.maps[map].aggregates[aggregate],
    ) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    if append_map_support(
        program,
        maps,
        witness,
        event,
        Opt::Some { value: map },
        &mut group,
    ) {
        Opt::Some { value: group }
    } else {
        Opt::None
    }
}

fn step(next: MapClaimCursor, group: MapClaimGroup) -> Opt<MapClaimStep> {
    Opt::Some {
        value: MapClaimStep {
            next,
            group: Opt::Some { value: group },
        },
    }
}

fn advance(next: MapClaimCursor) -> Opt<MapClaimStep> {
    Opt::Some {
        value: MapClaimStep {
            next,
            group: Opt::None,
        },
    }
}

/// Stream one original obligation group. The proposer and verifier use this same cursor;
/// an empty map or an event without lookups advances without inventing a claim or a state.
pub fn map_claim_step(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
    cursor: &MapClaimCursor,
) -> Opt<MapClaimStep> {
    match cursor {
        MapClaimCursor::GlobalInitial => match initial_claims(program, &witness.global) {
            Opt::None => Opt::None,
            Opt::Some { value } => step(
                MapClaimCursor::InitialCell { map: 0, cell: 0 },
                global_group(program, value),
            ),
        },
        MapClaimCursor::InitialCell { map, cell } => {
            if *map == maps.maps.len() && *cell == 0 {
                return advance(MapClaimCursor::GlobalEvent { event: 0 });
            }
            if *map >= maps.maps.len() || *map >= witness.predicates.len() {
                return Opt::None;
            }
            let count = maps.maps[*map].schema.initial.len();
            if *cell > count {
                return Opt::None;
            }
            let (selected, next) = if *cell == count {
                (
                    Opt::None,
                    MapClaimCursor::InitialAggregate {
                        map: *map,
                        aggregate: 0,
                        default: false,
                    },
                )
            } else {
                (
                    Opt::Some { value: *cell },
                    MapClaimCursor::InitialCell {
                        map: *map,
                        cell: cell + 1,
                    },
                )
            };
            match map_initial_claims(
                program,
                &maps.maps[*map].schema,
                &witness.predicates[*map],
                selected,
            ) {
                Opt::None => Opt::None,
                Opt::Some { value } => step(next, value),
            }
        }
        MapClaimCursor::InitialAggregate {
            map,
            aggregate,
            default,
        } => {
            if *map >= maps.maps.len() {
                return Opt::None;
            }
            let count = maps.maps[*map].aggregates.len();
            if *aggregate == count && !*default {
                return advance(MapClaimCursor::InitialCell {
                    map: map + 1,
                    cell: 0,
                });
            }
            if *aggregate >= count {
                return Opt::None;
            }
            let (group, next) = if *default {
                (
                    default_value_claims(program, &maps.maps[*map], *aggregate),
                    MapClaimCursor::InitialAggregate {
                        map: *map,
                        aggregate: aggregate + 1,
                        default: false,
                    },
                )
            } else {
                (
                    initial_aggregate_claims(
                        program,
                        &maps.maps[*map],
                        &witness.global,
                        *aggregate,
                    ),
                    MapClaimCursor::InitialAggregate {
                        map: *map,
                        aggregate: *aggregate,
                        default: true,
                    },
                )
            };
            match group {
                Opt::None => Opt::None,
                Opt::Some { value } => step(next, value),
            }
        }
        MapClaimCursor::GlobalEvent { event } => {
            if *event == program.events.len() {
                return advance(MapClaimCursor::Complete);
            }
            match map_global_event_claims_with_aggregates(program, maps, witness, *event) {
                Opt::None => Opt::None,
                Opt::Some { value } => step(
                    MapClaimCursor::EventCell {
                        event: *event,
                        map: 0,
                        access: 0,
                    },
                    value,
                ),
            }
        }
        MapClaimCursor::EventCell { event, map, access } => {
            if *event >= maps.events.len() {
                return Opt::None;
            }
            if *map == maps.maps.len() && *access == 0 {
                return advance(MapClaimCursor::GlobalEvent { event: event + 1 });
            }
            if *map >= maps.maps.len() || *map >= maps.events[*event].accesses.len() {
                return Opt::None;
            }
            let count = maps.events[*event].accesses[*map].len();
            if *access > count {
                return Opt::None;
            }
            let (selected, next) = if *access == count {
                (
                    Opt::None,
                    MapClaimCursor::EventAggregate {
                        event: *event,
                        map: *map,
                        aggregate: 0,
                        frame: true,
                    },
                )
            } else {
                (
                    Opt::Some { value: *access },
                    MapClaimCursor::EventCell {
                        event: *event,
                        map: *map,
                        access: access + 1,
                    },
                )
            };
            match cell_event_claims(program, maps, witness, *event, *map, selected) {
                Opt::None => Opt::None,
                Opt::Some { value } => step(next, value),
            }
        }
        MapClaimCursor::EventAggregate {
            event,
            map,
            aggregate,
            frame,
        } => {
            if *event >= maps.events.len() || *map >= maps.maps.len() {
                return Opt::None;
            }
            let count = maps.maps[*map].aggregates.len();
            if *aggregate == count && *frame {
                return advance(MapClaimCursor::EventCell {
                    event: *event,
                    map: map + 1,
                    access: 0,
                });
            }
            if *aggregate >= count {
                return Opt::None;
            }
            let (group, next) = if *frame {
                (
                    frame_claims(program, maps, witness, *event, *map, *aggregate),
                    MapClaimCursor::EventAggregate {
                        event: *event,
                        map: *map,
                        aggregate: *aggregate,
                        frame: false,
                    },
                )
            } else {
                (
                    event_aggregate_claims(program, maps, witness, *event, *map, *aggregate),
                    MapClaimCursor::EventAggregate {
                        event: *event,
                        map: *map,
                        aggregate: aggregate + 1,
                        frame: true,
                    },
                )
            };
            match group {
                Opt::None => Opt::None,
                Opt::Some { value } => step(next, value),
            }
        }
        MapClaimCursor::Complete => Opt::None,
    }
}

/// Establish global funding/solvency and every source map invariant in one induction. The
/// complete proof stream is consumed exactly; neither an unchecked cell nor trailing
/// favorable proofs can be hidden behind a global-only certificate.
pub fn check_map_program(
    program: &InvariantProgram,
    maps: &MapProgram,
    witness: &MapInvariantWitness,
) -> Verdict<()> {
    if !map_program_valid(program, maps, witness) {
        return Verdict::Rejected {
            reason: RejectReason::InvalidBasis,
        };
    }
    let mut cursor = MapClaimCursor::GlobalInitial;
    let mut next = 0;
    let mut status = Verdict::Established { checked: () };
    let mut valid = true;
    while !matches!(cursor, MapClaimCursor::Complete) && valid {
        match map_claim_step(program, maps, witness, &cursor) {
            Opt::None => {
                valid = false;
                status = Verdict::Rejected {
                    reason: RejectReason::InvalidBasis,
                };
            }
            Opt::Some { value } => {
                cursor = value.next;
                if let Opt::Some { value: group } = value.group {
                    match check_claim_group(
                        &group.state,
                        &group.claims,
                        &witness.global.proofs,
                        next,
                    ) {
                        Verdict::Established { checked } => next = checked,
                        Verdict::Rejected { reason } => {
                            valid = false;
                            status = Verdict::Rejected { reason };
                        }
                        Verdict::Refuted {
                            kind,
                            loc,
                            violation,
                        } => {
                            valid = false;
                            status = Verdict::Refuted {
                                kind,
                                loc,
                                violation,
                            };
                        }
                    }
                }
            }
        }
    }
    if valid && next != witness.global.proofs.len() {
        Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        }
    } else {
        status
    }
}

/// Continuing growth on the same original global/map operator. Every map and aggregate
/// is established by the joint cursor before its lookup facts support a Bellman residual.
/// No separate supplied economic model or standalone global admission is substituted.
pub fn check_map_policy_growth(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariant: &MapInvariantWitness,
    source_moments: &[ConditionalMoments],
    witness: &PolicyGrowthWitness,
) -> Verdict<()> {
    if program.events.is_empty()
        || source_moments.len() != program.events.len()
        || witness.events.len() != program.events.len()
    {
        return Verdict::Rejected {
            reason: RejectReason::DimensionMismatch,
        };
    }
    match check_map_program(program, maps, invariant) {
        Verdict::Established { checked: () } => {}
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    match check_bias_bounds(
        program,
        &invariant.global,
        &witness.parameters,
        &witness.bias_bounds,
    ) {
        Verdict::Established { checked: () } => {}
        Verdict::Rejected { reason } => return Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => {
            return Verdict::Refuted {
                kind,
                loc,
                violation,
            }
        }
    }
    let mut event = 0;
    let mut valid = true;
    let mut status = Verdict::Established { checked: () };
    while event < program.events.len() && valid {
        match map_global_event_claims_with_aggregates(program, maps, invariant, event) {
            Opt::None => {
                valid = false;
                status = Verdict::Rejected {
                    reason: RejectReason::InvalidBasis,
                };
            }
            Opt::Some { value } => {
                match check_bellman_claim_group(
                    program,
                    event,
                    BellmanDirection::Lower,
                    &source_moments[event],
                    &witness.parameters,
                    &witness.events[event],
                    &value.claims,
                ) {
                    Verdict::Established { checked: () } => {}
                    Verdict::Rejected { reason } => {
                        valid = false;
                        status = Verdict::Rejected { reason };
                    }
                    Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    } => {
                        valid = false;
                        status = Verdict::Refuted {
                            kind,
                            loc,
                            violation,
                        };
                    }
                }
            }
        }
        event += 1;
    }
    status
}

/// Prove the source-designated control conditions before using them to restrict an
/// event. All designated conditions are removed together: one proposed condition may
/// not establish another by making the original event impossible. The retained map
/// facts have the same universally quantified invariant as the joint map checker.
pub fn map_control_claims(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariant: &MapInvariantWitness,
    event: usize,
    conditions: &[usize],
) -> Opt<MapClaimGroup> {
    if event >= program.events.len() || conditions.is_empty() {
        return Opt::None;
    }
    let source = &program.events[event].transition.constraints;
    let mut index = 0;
    let mut valid = true;
    while index < conditions.len() && valid {
        let mut earlier = 0;
        valid = conditions[index] < source.len();
        while earlier < index && valid {
            valid = conditions[earlier] != conditions[index];
            earlier += 1;
        }
        index += 1;
    }
    if !valid {
        return Opt::None;
    }
    let mut group = match map_global_event_claims_with_aggregates(program, maps, invariant, event) {
        Opt::None => return Opt::None,
        Opt::Some { value } => value,
    };
    let source_start = program.premises.len() + invariant.global.invariants.len() + 1;
    let source_end = source_start + source.len();
    if source_end > group.claims.premises.len() {
        return Opt::None;
    }
    let mut retained = Vec::new();
    index = 0;
    while index < group.claims.premises.len() {
        let mut removed = false;
        if index >= source_start && index < source_end {
            let mut condition = 0;
            while condition < conditions.len() {
                removed |= index - source_start == conditions[condition];
                condition += 1;
            }
        }
        if !removed {
            retained.push(group.claims.premises[index].clone());
        }
        index += 1;
    }
    group.claims.premises = retained;
    group.claims.targets = Vec::new();
    index = 0;
    while index < conditions.len() {
        group
            .claims
            .targets
            .push(state_form(&group.state, &source[conditions[index]]));
        index += 1;
    }
    Opt::Some { value: group }
}

/// Exact control-admissibility check, conditional on the separately established joint
/// invariant. The native source owns the complete `conditions` list. This checker
/// consumes precisely the proofs of those conditions under their unguarded premises.
pub fn check_map_control_admissibility(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariant: &MapInvariantWitness,
    event: usize,
    conditions: &[usize],
    proofs: &[ImplicationProof],
) -> Verdict<()> {
    let group = match map_control_claims(program, maps, invariant, event, conditions) {
        Opt::None => {
            return Verdict::Rejected {
                reason: RejectReason::InvalidBasis,
            }
        }
        Opt::Some { value } => value,
    };
    match check_claim_group(&group.state, &group.claims, proofs, 0) {
        Verdict::Established { checked } => {
            if checked == proofs.len() {
                Verdict::Established { checked: () }
            } else {
                Verdict::Rejected {
                    reason: RejectReason::DimensionMismatch,
                }
            }
        }
        Verdict::Rejected { reason } => Verdict::Rejected { reason },
        Verdict::Refuted {
            kind,
            loc,
            violation,
        } => Verdict::Refuted {
            kind,
            loc,
            violation,
        },
    }
}
