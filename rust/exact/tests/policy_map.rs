//! Discriminating algebraic controls for arbitrary-key source map updates. The same
//! constructors are used by native order/position/assessment continuation; keys are never
//! selected from a numerical grid, and lookup identity is separate from the numeric value.

use exact::amount::ScalarExpr;
use exact::conservation::{Occurrence, PostingTerm};
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_invariant::{
    InvariantEvent, InvariantProgram, InvariantWitness, StateConstraint,
};
use exact::policy_map::{
    map_aggregate_bound, map_aggregate_change, map_alias_constraints, map_coordinates,
    map_default_constraints, map_initial_predicate, map_next_values, map_value_frame, MapAccess,
    MapAggregate, MapCell, MapSchema,
};
use exact::policy_operator::{
    constant_expression, SymbolicPath, SymbolicPosting, SymbolicTransition,
};

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}
fn constant(value: u64) -> ScalarExpr<usize> {
    constant_expression(&Q::from_u64(value))
}
fn some<T>(value: Opt<T>) -> T {
    match value {
        Opt::Some { value } => value,
        Opt::None => panic!("valid source map shape"),
    }
}
fn eval(expression: &ScalarExpr<usize>, values: &[Q]) -> Q {
    expression.eval(&Occurrence {
        id: 0,
        inputs: values.to_vec(),
    })
}
fn predicate_value(state: &[usize], constraint: &StateConstraint, values: &[Q]) -> Q {
    constraint.coefficients.iter().zip(state).fold(
        eval(&constraint.remainder, values),
        |sum, (coefficient, coordinate)| sum.add(&coefficient.mul(&values[*coordinate])),
    )
}
fn source() -> (InvariantProgram, MapSchema, Vec<MapAccess>, Vec<Q>) {
    let program = InvariantProgram {
        dimension: 7,
        state: vec![0],
        initial: vec![],
        bounds: vec![Opt::None; 7],
        premises: vec![],
        wealth: StateConstraint {
            coefficients: vec![Q::one()],
            remainder: constant(0),
        },
        events: vec![InvariantEvent {
            updated: vec![0],
            transition: SymbolicTransition {
                constraints: vec![],
                elapsed: constant(1),
                coordinates: vec![SymbolicPath {
                    opening: input(0),
                    postings: vec![SymbolicPosting {
                        occurrence_id: 1,
                        occurs: constant(1),
                        term: PostingTerm {
                            id: 1,
                            input_count: 1,
                            expression: input(0),
                        },
                        inputs: vec![constant(1)],
                    }],
                }],
            },
            cash: vec![],
        }],
    };
    let map = MapSchema {
        key: vec![1],
        values: vec![2],
        initial: vec![MapCell {
            key: vec![Q::from_u64(11)],
            values: vec![constant(7)],
        }],
        default_values: vec![Q::zero()],
    };
    let access = vec![
        MapAccess {
            key: vec![input(5)],
            values: vec![3],
            increments: vec![constant(2)],
        },
        MapAccess {
            key: vec![input(6)],
            values: vec![4],
            increments: vec![constant(3)],
        },
    ];
    let values = vec![2, 19, 7, 7, 7, 11, 11]
        .into_iter()
        .map(Q::from_u64)
        .collect();
    (program, map, access, values)
}

#[test]
fn coincident_native_keys_sum_original_increments_once() {
    let (program, map, accesses, mut values) = source();
    assert!(matches!(
        map_coordinates(program.dimension, &program.state, &map, &accesses),
        Opt::Some { .. }
    ));
    for selected in 0..accesses.len() {
        let next = some(map_next_values(&accesses, selected));
        assert!(eval(&next[0], &values) == Q::from_u64(12));
    }
    let change = some(map_aggregate_change(
        &program,
        0,
        &map,
        &accesses,
        &input(2),
    ));
    assert!(eval(&change, &values) == Q::from_u64(5));
    assert!(
        eval(&change, &values) != Q::from_u64(10),
        "the same cell cannot be counted twice"
    );
    values[6] = Q::from_u64(13);
    assert!(eval(&some(map_next_values(&accesses, 0))[0], &values) == Q::from_u64(9));
    assert!(eval(&some(map_next_values(&accesses, 1))[0], &values) == Q::from_u64(10));
    assert!(eval(&change, &values) == Q::from_u64(5));
}

#[test]
fn full_owned_aggregate_covers_each_distinct_original_lookup_once() {
    let (program, map, accesses, mut values) = source();
    let aggregate = MapAggregate {
        coordinate: 0,
        contribution: input(2),
    };
    // Three original owned cells contribute 7, 5 and 8; both first lookups name
    // the seven-unit cell, so the untouched commitment is thirteen, not six.
    values[0] = Q::from_u64(20);
    let bound = some(map_aggregate_bound(
        &program,
        &map,
        &accesses,
        &aggregate,
        &[input(2)],
    ));
    assert!(eval(&bound, &values) == Q::from_u64(13));
    values[6] = Q::from_u64(13);
    values[4] = Q::from_u64(5);
    assert!(eval(&bound, &values) == Q::from_u64(8));
    values[0] = Q::from_u64(3);
    assert!(
        eval(&bound, &values).is_negative(),
        "an invented aggregate cannot cover the original obligations"
    );
    assert!(matches!(
        map_aggregate_bound(&program, &map, &accesses, &aggregate, &[]),
        Opt::None
    ));
    assert!(
        matches!(
            map_aggregate_bound(
                &program,
                &map,
                &accesses,
                &aggregate,
                &[ScalarExpr::Neg {
                    a: Box::new(input(2))
                }]
            ),
            Opt::None
        ),
        "a signed or opposite predicate cannot establish a nonnegative contribution"
    );
}

#[test]
fn coincident_key_lookups_cannot_claim_different_original_values() {
    let (program, map, accesses, mut values) = source();
    let aliases = some(map_alias_constraints(&accesses));
    assert!(aliases
        .iter()
        .all(|expression| eval(expression, &values).is_zero()));
    values[4] = Q::from_u64(8);
    assert!(aliases
        .iter()
        .any(|expression| eval(expression, &values).is_negative()));
    values[6] = Q::from_u64(13);
    assert!(aliases
        .iter()
        .all(|expression| eval(expression, &values).is_zero()));
    let mut bad = map;
    bad.values[0] = program.state[0];
    assert!(matches!(
        map_coordinates(program.dimension, &program.state, &bad, &accesses),
        Opt::None
    ));
}

#[test]
fn arbitrary_cell_frame_retains_changed_global_value() {
    let (program, map, accesses, values) = source();
    let aggregate = MapAggregate {
        coordinate: 0,
        contribution: ScalarExpr::Mul {
            a: Box::new(input(0)),
            b: Box::new(input(2)),
        },
    };
    let invariant = InvariantWitness {
        invariants: vec![],
        positive_wealth_floor: Q::one(),
        proofs: vec![],
    };
    let group = some(map_value_frame(
        &program,
        &invariant,
        &map,
        &accesses,
        &[],
        0,
        &aggregate,
    ));
    assert_eq!(group.claims.targets.len(), 2);
    assert!(predicate_value(&group.state, &group.claims.targets[0], &values) == Q::from_u64(7));
    assert!(
        predicate_value(&group.state, &group.claims.targets[1], &values).is_negative(),
        "an untouched quantity does not make its value invariant under a changed global mark"
    );
}

#[test]
fn absent_key_rule_does_not_overwrite_a_retained_native_cell() {
    let (program, map, _, mut values) = source();
    let default = some(map_initial_predicate(&program, &map, Opt::None, &input(2)));
    let retained = some(map_initial_predicate(
        &program,
        &map,
        Opt::Some { value: 0 },
        &input(2),
    ));
    assert!(eval(&default, &values) == Q::zero());
    assert!(eval(&retained, &values) == Q::from_u64(7));
    let outside = some(map_default_constraints(&map));
    assert!(outside
        .iter()
        .all(|expression| !eval(expression, &values).is_negative()));
    values[1] = Q::from_u64(11);
    assert!(
        outside
            .iter()
            .any(|expression| eval(expression, &values).is_negative()),
        "default zero is inapplicable to the source-recorded existing key"
    );
}
