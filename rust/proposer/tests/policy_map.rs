//! Whole continuing-map controls. The key is arbitrary and can be absent from the original
//! inventory; the same event can recur without a finite inventory or wealth ceiling.

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::PostingTerm;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_growth::ConditionalMoments;
use exact::policy_invariant::{
    observed_state_constraints, ImplicationProof, InvariantEvent, InvariantProgram,
};
use exact::policy_map::{MapAccess, MapAggregate, MapCell, MapSchema};
use exact::policy_map_program::{
    check_map_policy_growth, check_map_program, MapDeclaration, MapEvent, MapProgram,
};
use exact::policy_operator::{
    constant_expression, SymbolicPath, SymbolicPosting, SymbolicTransition,
};
use exact::policy_state::state_form;
use proposer::policy_map::prove_map_invariant;

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}
fn constant(value: u64) -> ScalarExpr<usize> {
    constant_expression(&Q::from_u64(value))
}
fn some<T>(value: Opt<T>) -> T {
    match value {
        Opt::Some { value } => value,
        Opt::None => panic!("well-formed source relation"),
    }
}

fn source() -> (InvariantProgram, MapProgram) {
    let state = vec![0, 1];
    let program = InvariantProgram {
        dimension: 6,
        state: state.clone(),
        initial: some(observed_state_constraints(
            6,
            &state,
            &[
                Opt::Some {
                    value: Q::from_u64(10),
                },
                Opt::Some {
                    value: Q::from_u64(7),
                },
            ],
        )),
        bounds: vec![Opt::None; 6],
        premises: vec![],
        wealth: state_form(
            &state,
            &ScalarExpr::Add {
                a: Box::new(input(0)),
                b: Box::new(input(1)),
            },
        ),
        events: vec![InvariantEvent {
            updated: vec![1],
            cash: vec![],
            transition: SymbolicTransition {
                constraints: vec![],
                elapsed: constant(1),
                coordinates: vec![SymbolicPath {
                    opening: input(1),
                    postings: vec![SymbolicPosting {
                        occurrence_id: 1,
                        occurs: constant(1),
                        term: PostingTerm {
                            id: 1,
                            input_count: 1,
                            expression: input(0),
                        },
                        inputs: vec![constant(2)],
                    }],
                }],
            },
        }],
    };
    let maps = MapProgram {
        maps: vec![MapDeclaration {
            schema: MapSchema {
                key: vec![2],
                values: vec![3],
                initial: vec![MapCell {
                    key: vec![Q::from_u64(11)],
                    values: vec![constant(7)],
                }],
                default_values: vec![Q::zero()],
            },
            aggregates: vec![MapAggregate {
                coordinate: 1,
                contribution: input(3),
            }],
        }],
        events: vec![MapEvent {
            accesses: vec![vec![MapAccess {
                key: vec![input(5)],
                values: vec![4],
                increments: vec![constant(2)],
            }]],
        }],
    };
    (program, maps)
}

#[test]
fn original_global_map_and_aggregate_are_checked_in_one_stream() {
    let (program, maps) = source();
    let invariants = vec![
        state_form(
            &program.state,
            &ScalarExpr::Add {
                a: Box::new(input(0)),
                b: Box::new(constant_expression(&Q::from_u64(10).neg())),
            },
        ),
        state_form(&program.state, &input(1)),
    ];
    let witness = prove_map_invariant(
        &program,
        &maps,
        invariants,
        vec![vec![input(3)]],
        Q::from_u64(10),
    )
    .expect("arbitrary future keys and repeated native credit preserve the joint invariant");
    assert!(matches!(
        check_map_program(&program, &maps, &witness),
        Verdict::Established { checked: () }
    ));
    let moments = vec![ConditionalMoments { features: vec![] }];
    let anchor =
        proposer::qmath::q_pos_from_q(&Q::from_u64(17)).expect("positive original capital");
    let growth = proposer::policy_growth::prove_map_capital_floor_growth(
        &program, &maps, &witness, &moments, &anchor, 32,
    )
    .expect("the original unbounded native map has a checked continuing lower certificate");
    assert!(matches!(
        check_map_policy_growth(&program, &maps, &witness, &moments, &growth),
        Verdict::Established { checked: () }
    ));

    let mut changed = maps.clone();
    changed.events[0].accesses[0][0].increments[0] = constant(3);
    assert!(
        !matches!(
            check_map_program(&program, &changed, &witness),
            Verdict::Established { .. }
        ),
        "a map credit cannot differ from the original global aggregate posting"
    );
    assert!(
        !matches!(
            check_map_policy_growth(&program, &changed, &witness, &moments, &growth),
            Verdict::Established { .. }
        ),
        "a global-only Bellman certificate cannot hide a changed native map"
    );

    let mut omitted = maps.clone();
    omitted.maps[0].schema.initial.clear();
    assert!(
        !matches!(
            check_map_program(&program, &omitted, &witness),
            Verdict::Established { .. }
        ),
        "the recorded seven-unit holding cannot disappear behind default zero"
    );

    let mut alias = maps.clone();
    alias.events[0].accesses[0][0].values[0] = program.state[0];
    assert!(
        !matches!(
            check_map_program(&program, &alias, &witness),
            Verdict::Established { .. }
        ),
        "a caller cannot substitute global cash for a native map lookup"
    );

    let mut extra = witness.clone();
    extra.global.proofs.push(ImplicationProof::Region {
        multipliers: vec![],
    });
    assert!(
        !matches!(
            check_map_program(&program, &maps, &extra),
            Verdict::Established { .. }
        ),
        "the whole proof cursor must be consumed exactly"
    );
}

#[test]
fn an_unread_or_negative_native_map_is_not_admitted() {
    let (program, mut maps) = source();
    let cell = maps.maps[0].schema.initial[0].clone();
    maps.maps[0].schema.initial.push(cell);
    assert!(
        prove_map_invariant(&program, &maps, vec![], vec![vec![input(3)]], Q::one()).is_err(),
        "duplicate original native identities do not define a complete source map"
    );
    maps.maps[0].schema.initial.pop();
    maps.maps[0].schema.default_values[0] = Q::one().neg();
    assert!(
        prove_map_invariant(&program, &maps, vec![], vec![vec![input(3)]], Q::one()).is_err(),
        "the default predicate is proved for arbitrary unseen keys, not only retained cells"
    );
    maps.maps[0].schema.default_values[0] = Q::zero();
    maps.events.clear();
    assert!(
        prove_map_invariant(&program, &maps, vec![], vec![vec![input(3)]], Q::one()).is_err(),
        "every original event needs its exact map update binding"
    );
}

#[test]
fn original_unknown_value_remains_in_the_initial_relation() {
    let (mut program, mut maps) = source();
    program.dimension = 7;
    program.bounds.push(Opt::Some {
        value: exact::policy_interval::ScalarInterval {
            lower: Q::from_u64(2),
            upper: Q::from_u64(7),
        },
    });
    program.initial = some(observed_state_constraints(
        program.dimension,
        &program.state,
        &[
            Opt::Some {
                value: Q::from_u64(10),
            },
            Opt::None,
        ],
    ));
    let correspondence = exact::policy_operator::subtract_expression(&input(1), &input(6));
    program
        .initial
        .push(state_form(&program.state, &correspondence));
    program.initial.push(state_form(
        &program.state,
        &ScalarExpr::Neg {
            a: Box::new(correspondence),
        },
    ));
    maps.maps[0].schema.initial[0].values[0] = input(6);
    let invariants = vec![
        state_form(
            &program.state,
            &exact::policy_operator::subtract_expression(&input(0), &constant(10)),
        ),
        state_form(&program.state, &input(1)),
    ];
    let witness = prove_map_invariant(
        &program,
        &maps,
        invariants,
        vec![vec![input(3)]],
        Q::from_u64(10),
    )
    .expect("the complete original interval is retained in both cell and aggregate");
    assert!(matches!(
        check_map_program(&program, &maps, &witness),
        Verdict::Established { checked: () }
    ));

    let mut zero = maps.clone();
    zero.maps[0].schema.initial[0].values[0] = constant(0);
    assert!(
        !matches!(
            check_map_program(&program, &zero, &witness),
            Verdict::Established { .. }
        ),
        "an unobserved original value cannot become a point zero"
    );
    maps.maps[0].schema.initial[0].values[0] = input(4);
    assert!(
        !matches!(
            check_map_program(&program, &maps, &witness),
            Verdict::Established { .. }
        ),
        "initial ownership cannot depend on a future native lookup"
    );
}

#[test]
fn original_book_update_keeps_unbounded_native_quantity() {
    // The native book event replaces one arbitrary resource cell by its newly observed
    // nonnegative quantity. This is the same selected-key constructor used by production.
    let state = vec![0];
    let mut program = InvariantProgram {
        dimension: 6,
        state: state.clone(),
        initial: some(observed_state_constraints(
            6,
            &state,
            &[Opt::Some {
                value: Q::from_u64(10),
            }],
        )),
        bounds: vec![Opt::None; 6],
        premises: Vec::new(),
        wealth: state_form(&state, &input(0)),
        events: vec![InvariantEvent {
            updated: Vec::new(),
            cash: Vec::new(),
            transition: SymbolicTransition {
                constraints: vec![input(5)],
                elapsed: constant(1),
                coordinates: Vec::new(),
            },
        }],
    };
    let maps = MapProgram {
        maps: vec![MapDeclaration {
            schema: MapSchema {
                key: vec![1],
                values: vec![2],
                initial: Vec::new(),
                default_values: vec![Q::zero()],
            },
            aggregates: Vec::new(),
        }],
        events: vec![MapEvent {
            accesses: vec![vec![MapAccess {
                key: vec![input(4)],
                values: vec![3],
                increments: vec![exact::policy_operator::subtract_expression(
                    &input(5),
                    &input(3),
                )],
            }]],
        }],
    };
    let invariants = vec![state_form(
        &state,
        &exact::policy_operator::subtract_expression(&input(0), &constant(10)),
    )];
    prove_map_invariant(
        &program,
        &maps,
        invariants.clone(),
        vec![vec![input(2)]],
        Q::from_u64(10),
    )
    .expect("the exact source update sets any native key to its original nonnegative quantity");
    program.events[0].transition.constraints.clear();
    assert!(prove_map_invariant(&program, &maps, invariants, vec![vec![input(2)]], Q::from_u64(10)).is_err(),
        "the book update must not invent nonnegativity when its original source condition is absent");
}
