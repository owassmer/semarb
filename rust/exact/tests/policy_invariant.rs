//! Mathematical controls for continuous implication and prefix admission. Native source
//! correspondence is exercised separately by the production continuation capture.

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::PostingTerm;
use exact::num::{PosMag, Q, Sign};
use exact::opt::Opt;
use exact::policy_interval::ScalarInterval;
use exact::policy_invariant::{
    CashMaintenance, ImplicationProof, InvariantEvent, InvariantProgram, InvariantWitness,
    StateConstraint, check_implication, check_invariant_program, constraint_unchanged,
    event_claims, observed_state_constraints,
};
use exact::policy_operator::{
    SymbolicPath, SymbolicPosting, SymbolicTransition, constant_expression,
};

fn q(value: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        value,
        PosMag::from_u64(1).expect("positive denominator"),
    )
}
fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}
fn region(multipliers: Vec<Q>) -> ImplicationProof {
    ImplicationProof::Region { multipliers }
}
fn interval(lower: Q, upper: Q) -> Opt<ScalarInterval> {
    Opt::Some {
        value: ScalarInterval { lower, upper },
    }
}
fn established(value: Verdict<()>) -> bool {
    match value {
        Verdict::Established { checked: () } => true,
        Verdict::Refuted { .. } | Verdict::Rejected { .. } => false,
    }
}

fn initial(value: Q) -> Vec<StateConstraint> {
    match observed_state_constraints(3, &[0], &[Opt::Some { value }]) {
        Opt::Some { value } => value,
        Opt::None => panic!("the original one-coordinate observation is valid"),
    }
}

fn credit_program() -> (InvariantProgram, InvariantWitness) {
    let program = InvariantProgram {
        dimension: 3,
        state: vec![0],
        initial: initial(q(10)),
        bounds: vec![Opt::None, interval(Q::zero(), Q::one()), Opt::None],
        premises: vec![],
        events: vec![InvariantEvent {
            updated: vec![0],
            transition: SymbolicTransition {
                constraints: vec![],
                elapsed: input(2),
                coordinates: vec![SymbolicPath {
                    opening: input(0),
                    postings: vec![SymbolicPosting {
                        occurrence_id: 1,
                        occurs: constant_expression(&Q::one()),
                        term: PostingTerm {
                            id: 11,
                            input_count: 1,
                            expression: input(0),
                        },
                        inputs: vec![input(1)],
                    }],
                }],
            },
            cash: vec![CashMaintenance {
                coordinate: 0,
                required: vec![constant_expression(&Q::zero()); 2],
            }],
        }],
        wealth: StateConstraint {
            coefficients: vec![Q::one()],
            remainder: constant_expression(&Q::zero()),
        },
    };
    let witness = InvariantWitness {
        invariants: vec![],
        positive_wealth_floor: q(10),
        proofs: vec![
            region(vec![Q::one(), Q::zero()]),
            region(vec![Q::one()]),
            region(vec![Q::one()]),
            region(vec![Q::one()]),
        ],
    };
    (program, witness)
}

#[test]
fn arbitrary_wealth_and_unbounded_clock_are_not_clipped_by_the_invariant() {
    let (mut program, witness) = credit_program();
    assert!(established(check_invariant_program(&program, &witness)));
    program.initial = initial(q(1_000_000));
    assert!(established(check_invariant_program(&program, &witness)));
    program.bounds[0] = interval(q(10), q(1_000_000));
    assert!(
        !established(check_invariant_program(&program, &witness)),
        "a finite wealth enclosure is not an invariant certificate"
    );
}

#[test]
fn initial_source_relation_retains_correlated_unobserved_capital_components() {
    let (mut program, mut witness) = credit_program();
    program.dimension = 4;
    program.state = vec![0, 1];
    program.bounds = vec![
        Opt::None,
        Opt::None,
        interval(Q::zero(), Q::one()),
        Opt::None,
    ];
    program.initial = vec![StateConstraint {
        coefficients: vec![Q::one(), Q::one()],
        remainder: constant_expression(&q(10).neg()),
    }];
    program.premises = vec![
        StateConstraint {
            coefficients: vec![Q::one(), Q::zero()],
            remainder: constant_expression(&Q::zero()),
        },
        StateConstraint {
            coefficients: vec![Q::zero(), Q::one()],
            remainder: constant_expression(&Q::zero()),
        },
    ];
    program.wealth.coefficients = vec![Q::one(), Q::one()];
    program.events[0].transition.elapsed = input(3);
    program.events[0].transition.coordinates[0].postings[0].inputs = vec![input(2)];
    witness.proofs = vec![
        region(vec![Q::one(), Q::zero(), Q::zero()]),
        region(vec![Q::zero(), Q::zero(), Q::one()]),
        region(vec![Q::one(), Q::zero(), Q::zero()]),
        region(vec![Q::one(), Q::zero(), Q::zero()]),
    ];
    assert!(established(check_invariant_program(&program, &witness)));
    program.initial[0].remainder = constant_expression(&q(9).neg());
    assert!(
        !established(check_invariant_program(&program, &witness)),
        "an unobserved component must not be replaced by a convenient opening point"
    );
}

#[test]
fn every_original_transition_condition_enters_the_native_event_claims() {
    let (mut program, witness) = credit_program();
    program.events[0].transition.constraints = vec![
        input(1),
        exact::policy_operator::subtract_expression(&input(0), &constant_expression(&q(7))),
    ];
    let claims = match event_claims(&program, &witness, 0) {
        Opt::Some { value } => value,
        Opt::None => panic!("the original source event is well formed"),
    };
    assert_eq!(claims.premises.len(), 3);
    assert!(claims.premises[1].coefficients == vec![Q::zero()]);
    assert!(claims.premises[1].remainder == input(1));
    assert!(claims.premises[2].coefficients == vec![Q::one()]);
    for amount in [q(6), q(7), q(8)] {
        let original =
            program.events[0].transition.constraints[1].eval(&exact::conservation::Occurrence {
                id: 1,
                inputs: vec![amount.clone(), Q::zero(), Q::zero()],
            });
        let lowered = exact::policy_invariant::implication_residual(
            &program.state,
            &claims.premises[2],
            &[],
            &[],
        );
        let Opt::Some { value } = lowered else {
            panic!("the source form has the same state dimension");
        };
        assert!(
            value.eval(&exact::conservation::Occurrence {
                id: 1,
                inputs: vec![amount, Q::zero(), Q::zero()]
            }) == original
        );
    }
    program.events[0]
        .transition
        .constraints
        .push(input(program.dimension));
    assert!(
        matches!(event_claims(&program, &witness, 0), Opt::None),
        "an undeclared source coordinate cannot be dropped to produce a certificate"
    );
}

#[test]
fn a_profitable_final_cash_does_not_hide_an_unfunded_intermediate_prefix() {
    let (mut program, mut witness) = credit_program();
    let cash = &mut program.events[0].transition.coordinates[0];
    let mut debit = cash.postings[0].clone();
    debit.inputs = vec![constant_expression(&q(11).neg())];
    let mut credit = cash.postings[0].clone();
    credit.occurrence_id = 2;
    credit.inputs = vec![constant_expression(&q(12))];
    cash.postings = vec![debit, credit];
    program.events[0].cash[0]
        .required
        .push(constant_expression(&Q::zero()));
    witness.proofs.push(region(vec![Q::one()]));
    assert!(!established(check_invariant_program(&program, &witness)));
}

#[test]
fn a_proof_partition_covers_both_halves_and_never_clips_an_unbounded_coordinate() {
    let square = StateConstraint {
        coefficients: vec![],
        remainder: ScalarExpr::Mul {
            a: Box::new(input(0)),
            b: Box::new(input(0)),
        },
    };
    let proof = ImplicationProof::Split {
        coordinate: 0,
        at: Q::zero(),
        lower: Box::new(region(vec![])),
        upper: Box::new(region(vec![])),
    };
    assert!(established(check_implication(
        &[],
        &square,
        &[],
        &[interval(Q::one().neg(), Q::one())],
        &proof
    )));
    assert!(!established(check_implication(
        &[],
        &square,
        &[],
        &[Opt::None],
        &proof
    )));
    let fails_half = StateConstraint {
        coefficients: vec![],
        remainder: input(0),
    };
    assert!(!established(check_implication(
        &[],
        &fails_half,
        &[],
        &[interval(Q::one().neg(), Q::one())],
        &proof
    )));
}

#[test]
fn negative_multipliers_omitted_prefixes_and_future_information_do_not_establish_a_policy() {
    let target = StateConstraint {
        coefficients: vec![],
        remainder: constant_expression(&Q::one().neg()),
    };
    let premise = StateConstraint {
        coefficients: vec![],
        remainder: constant_expression(&Q::one()),
    };
    assert!(!established(check_implication(
        &[],
        &target,
        &[premise],
        &[],
        &region(vec![Q::one().neg()])
    )));
    let (program, mut witness) = credit_program();
    witness.proofs.pop();
    assert!(!established(check_invariant_program(&program, &witness)));
    let (program, mut witness) = credit_program();
    witness.invariants.push(StateConstraint {
        coefficients: vec![Q::zero()],
        remainder: input(1),
    });
    assert!(!established(check_invariant_program(&program, &witness)));
}

#[test]
fn conditional_state_bounds_are_proved_before_they_can_enclose_a_partial_closure() {
    let positive = StateConstraint {
        coefficients: vec![Q::one()],
        remainder: constant_expression(&Q::zero()),
    };
    let negative = StateConstraint {
        coefficients: vec![Q::one().neg()],
        remainder: constant_expression(&Q::zero()),
    };
    let target = StateConstraint {
        coefficients: vec![Q::zero()],
        remainder: ScalarExpr::Mul {
            a: Box::new(input(0)),
            b: Box::new(exact::policy_operator::subtract_expression(
                &constant_expression(&Q::one()),
                &input(1),
            )),
        },
    };
    let parent = [Opt::None, interval(Q::zero(), Q::one())];
    let proof = ImplicationProof::Bounds {
        coordinate: 0,
        interval: ScalarInterval {
            lower: Q::zero(),
            upper: Q::zero(),
        },
        lower: Box::new(region(vec![Q::one(), Q::zero()])),
        upper: Box::new(region(vec![Q::zero(), Q::one()])),
        child: Box::new(region(vec![Q::zero(), Q::zero()])),
    };
    assert!(established(check_implication(
        &[0],
        &target,
        &[positive.clone(), negative],
        &parent,
        &proof
    )));
    let unrestricted_positive = StateConstraint {
        coefficients: vec![Q::zero()],
        remainder: constant_expression(&Q::one()),
    };
    assert!(
        !established(check_implication(
            &[0],
            &target,
            &[positive, unrestricted_positive],
            &parent,
            &proof
        )),
        "a missing upper premise cannot turn a one-sided position bound into zero inventory"
    );
    let forged = ImplicationProof::Bounds {
        coordinate: 0,
        interval: ScalarInterval {
            lower: Q::one(),
            upper: Q::zero(),
        },
        lower: Box::new(region(vec![])),
        upper: Box::new(region(vec![])),
        child: Box::new(region(vec![])),
    };
    assert!(!established(check_implication(
        &[0],
        &target,
        &[],
        &parent,
        &forged
    )));
}

#[test]
fn framing_omits_only_predicates_independent_of_every_native_update() {
    let independent = StateConstraint {
        coefficients: vec![Q::zero(), Q::one()],
        remainder: constant_expression(&Q::zero()),
    };
    assert!(constraint_unchanged(&[0, 1], &[0], &independent));
    assert!(!constraint_unchanged(&[0, 1], &[1], &independent));
    let nonlinear = StateConstraint {
        coefficients: vec![Q::zero(), Q::zero()],
        remainder: ScalarExpr::Mul {
            a: Box::new(input(0)),
            b: Box::new(input(1)),
        },
    };
    assert!(!constraint_unchanged(&[0, 1], &[0], &nonlinear));
    let (mut program, witness) = credit_program();
    program.events[0].updated[0] = 1;
    program.events[0].transition.coordinates[0].opening = input(1);
    assert!(
        matches!(event_claims(&program, &witness, 0), Opt::None),
        "a framed wealth predicate must not skip validation of an update outside the original state"
    );
    assert!(!established(check_invariant_program(&program, &witness)));
}
