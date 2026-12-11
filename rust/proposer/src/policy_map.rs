//! Untrusted proof search over the kernel's complete native map/global claim cursor.

use exact::amount::ScalarExpr;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_invariant::{InvariantProgram, InvariantWitness, StateConstraint};
use exact::policy_map_program::{
    check_map_program, map_claim_step, map_program_valid, MapClaimCursor, MapInvariantWitness,
    MapProgram,
};

use crate::invariant::prove_constraint;
use crate::qmath::{verdict_to_result, ProposerError};

fn claim_origin(cursor: &MapClaimCursor) -> String {
    match cursor {
        MapClaimCursor::GlobalInitial => "original global initial relation".to_owned(),
        MapClaimCursor::InitialCell { map, cell } => {
            format!("original map {map} initial cell {cell}")
        }
        MapClaimCursor::InitialAggregate {
            map,
            aggregate,
            default,
        } => format!("original map {map} aggregate {aggregate} initial default={default}"),
        MapClaimCursor::GlobalEvent { event } => format!("original global event {event}"),
        MapClaimCursor::EventCell { event, map, access } => {
            format!("original event {event} map {map} access {access}")
        }
        MapClaimCursor::EventAggregate {
            event,
            map,
            aggregate,
            frame,
        } => format!("original event {event} map {map} aggregate {aggregate} frame={frame}"),
        MapClaimCursor::Complete => "complete original claim stream".to_owned(),
    }
}

/// A search hint from the complete original initial relation, including the source's
/// absent-key value. These intervals constrain no future state until the joint checker
/// proves the proposed invariant under every original event.
pub fn initial_value_bounds(
    program: &InvariantProgram,
    maps: &MapProgram,
) -> Vec<Vec<Opt<exact::policy_interval::ScalarInterval>>> {
    maps.maps
        .iter()
        .map(|map| {
            let mut bounds = map
                .schema
                .default_values
                .iter()
                .map(|value| Opt::Some {
                    value: exact::policy_interval::interval_singleton(value),
                })
                .collect::<Vec<_>>();
            for cell in &map.schema.initial {
                for (bound, expression) in bounds.iter_mut().zip(&cell.values) {
                    let initial =
                        exact::policy_interval::expression_interval(expression, &program.bounds);
                    *bound = exact::policy_interval::hull_enclosures(bound, &initial);
                }
            }
            bounds
        })
        .collect()
}

/// The source supplies complete maps and event updates; search supplies only predicates
/// and exact implication witnesses. The kernel cursor emits every retained/default cell,
/// simultaneous event and aggregate/frame obligation without a selected-key shortcut.
pub fn prove_map_invariant(
    program: &InvariantProgram,
    maps: &MapProgram,
    invariants: Vec<StateConstraint>,
    predicates: Vec<Vec<ScalarExpr<usize>>>,
    positive_wealth_floor: Q,
) -> Result<MapInvariantWitness, ProposerError> {
    let mut witness = MapInvariantWitness {
        global: InvariantWitness {
            invariants,
            positive_wealth_floor,
            proofs: Vec::new(),
        },
        predicates,
    };
    if !map_program_valid(program, maps, &witness) {
        return Err(ProposerError::InvalidInput(
            "native map coordinates, initial inventory or event bindings are invalid".to_owned(),
        ));
    }
    let mut cursor = MapClaimCursor::GlobalInitial;
    let mut group_index = 0;
    while !matches!(cursor, MapClaimCursor::Complete) {
        let step = match map_claim_step(program, maps, &witness, &cursor) {
            Opt::None => {
                return Err(ProposerError::InvalidInput(format!(
                    "native map claim group {group_index} has an invalid source binding"
                )));
            }
            Opt::Some { value } => value,
        };
        if let Opt::Some { value: group } = step.group {
            for (target_index, target) in group.claims.targets.iter().enumerate() {
                let proof = prove_constraint(
                    &group.state,
                    target,
                    &group.claims.premises,
                    &group.claims.bounds,
                )
                .map_err(|error| {
                    ProposerError::VerificationFailed(format!(
                        "native map group {group_index} ({}) target {target_index}: {error}",
                        claim_origin(&cursor),
                    ))
                })?;
                witness.global.proofs.push(proof);
            }
            group_index += 1;
        }
        cursor = step.next;
    }
    verdict_to_result(check_map_program(program, maps, &witness))?;
    Ok(witness)
}
