//! Continuing funding controls on exact algebraic source relations. A negative signed
//! settlement component remains paired with its prepaid basis, and reserved cash is used
//! once. These known-answer programs are not assertions about a venue's actual terms.

use exact::amount::ScalarExpr;
use exact::conservation::PostingTerm;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_invariant::{
    observed_state_constraints, CashMaintenance, InvariantEvent, InvariantProgram, StateConstraint,
};
use exact::policy_operator::{
    add_expression, constant_expression, subtract_expression, SymbolicPath, SymbolicPosting,
    SymbolicTransition,
};
use exact::policy_state::state_form;
use proposer::invariant::{
    capital_preservation_constraints, funded_policy_constraints, prove_invariant, PoolSolvency,
};

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}

fn constant(value: u64) -> ScalarExpr<usize> {
    constant_expression(&Q::from_u64(value))
}

fn negative(expression: ScalarExpr<usize>) -> ScalarExpr<usize> {
    ScalarExpr::Neg {
        a: Box::new(expression),
    }
}

fn path(coordinate: usize, increment: ScalarExpr<usize>) -> SymbolicPath {
    SymbolicPath {
        opening: input(coordinate),
        postings: vec![SymbolicPosting {
            occurrence_id: 1,
            occurs: constant(1),
            term: PostingTerm {
                id: 1,
                input_count: 1,
                expression: input(0),
            },
            inputs: vec![increment],
        }],
    }
}

fn source() -> (InvariantProgram, Vec<Opt<Q>>, Vec<StateConstraint>) {
    // cash, signed position, prepaid basis, outstanding reserve.
    let state = vec![0, 1, 2, 3];
    let observations = [10, 0, 0, 5]
        .into_iter()
        .map(|value| Opt::Some {
            value: Q::from_u64(value),
        })
        .collect::<Vec<_>>();
    let Opt::Some { value: initial } = observed_state_constraints(4, &state, &observations) else {
        panic!("complete original initial relation")
    };
    let funding = CashMaintenance {
        coordinate: 0,
        required: vec![input(3), input(3)],
    };
    let entitlement = add_expression(&input(1), &input(2));
    let basis_identity = add_expression(
        &input(2),
        &ScalarExpr::Mul {
            a: Box::new(constant(2)),
            b: Box::new(input(1)),
        },
    );
    let obligations = vec![
        state_form(&state, &input(2)),
        state_form(&state, &basis_identity),
        state_form(&state, &negative(basis_identity)),
    ];
    let program = InvariantProgram {
        dimension: 4,
        state: state.clone(),
        initial,
        bounds: vec![Opt::None; 4],
        premises: vec![],
        events: vec![
            InvariantEvent {
                updated: vec![0, 1, 2],
                transition: SymbolicTransition {
                    constraints: vec![subtract_expression(
                        &subtract_expression(&input(0), &input(3)),
                        &constant(1),
                    )],
                    coordinates: vec![
                        path(0, negative(constant(1))),
                        path(1, negative(constant(1))),
                        path(2, constant(2)),
                    ],
                    elapsed: constant(1),
                },
                cash: vec![funding.clone()],
            },
            InvariantEvent {
                updated: vec![0, 1, 2],
                transition: SymbolicTransition {
                    constraints: vec![],
                    coordinates: vec![
                        path(0, entitlement.clone()),
                        path(1, negative(input(1))),
                        path(2, negative(input(2))),
                    ],
                    elapsed: constant(1),
                },
                cash: vec![funding],
            },
        ],
        wealth: state_form(&state, &add_expression(&input(0), &entitlement)),
    };
    (program, observations, obligations)
}

fn pools() -> Vec<PoolSolvency> {
    vec![PoolSolvency {
        cash_coordinate: 0,
        maintenance: constant(0),
        reserved: input(3),
    }]
}

#[test]
fn funded_continuation_spends_cash_without_clamping_signed_positions() {
    let (program, observations, obligations) = source();
    let constraints = funded_policy_constraints(&program, &pools(), obligations.clone())
        .expect("source pool obligations");
    assert_eq!(constraints.len(), obligations.len() + 1);
    prove_invariant(&program, constraints, Q::from_u64(10))
        .expect("repeated funded purchases and settlement preserve the same bankroll");

    let fixed_opening =
        capital_preservation_constraints(&program, &observations, &[0], obligations.clone())
            .expect("preservation-only candidate");
    assert!(prove_invariant(&program, fixed_opening, Q::from_u64(10)).is_err());

    let mut positive_position =
        funded_policy_constraints(&program, &pools(), obligations).expect("funded candidate");
    positive_position.push(state_form(&program.state, &input(1)));
    assert!(prove_invariant(&program, positive_position, Q::from_u64(10)).is_err());
}

#[test]
fn outstanding_cash_cannot_fund_another_purchase() {
    let (mut program, _, obligations) = source();
    program.events[0].transition.constraints = vec![subtract_expression(&input(0), &constant(1))];
    let constraints = funded_policy_constraints(&program, &pools(), obligations)
        .expect("the same original reserve remains outstanding");
    assert!(prove_invariant(&program, constraints, Q::from_u64(10)).is_err());
}

#[test]
fn future_world_coordinates_cannot_enter_current_reservations() {
    let (mut program, _, obligations) = source();
    program.dimension += 1;
    program.bounds.push(Opt::None);
    let future_reserve = [PoolSolvency {
        cash_coordinate: 0,
        maintenance: constant(0),
        reserved: input(4),
    }];
    assert!(funded_policy_constraints(&program, &future_reserve, obligations).is_err());
}

fn loss_feedback(buffer: u64) -> InvariantProgram {
    let state = vec![0];
    let Opt::Some { value: initial } = observed_state_constraints(
        1,
        &state,
        &[Opt::Some {
            value: Q::from_u64(10),
        }],
    ) else {
        panic!("complete opening cash")
    };
    let quantity = ScalarExpr::IfLe {
        a: Box::new(constant(1)),
        b: Box::new(subtract_expression(&input(0), &constant(buffer))),
        when_le: Box::new(constant(1)),
        otherwise: Box::new(constant(0)),
    };
    InvariantProgram {
        dimension: 1,
        state: state.clone(),
        initial,
        bounds: vec![Opt::None],
        premises: Vec::new(),
        events: vec![InvariantEvent {
            updated: vec![0],
            transition: SymbolicTransition {
                // The chosen feedback, rather than a new event support restriction,
                // stops spending when one unit would consume the retained buffer.
                constraints: Vec::new(),
                coordinates: vec![path(0, negative(quantity))],
                elapsed: constant(1),
            },
            cash: vec![CashMaintenance {
                coordinate: 0,
                required: vec![constant(0), constant(0)],
            }],
        }],
        wealth: state_form(&state, &input(0)),
    }
}

#[test]
fn cash_buffer_feedback_survives_repeated_losses_without_clipping_cash() {
    let program = loss_feedback(5);
    let pools = [PoolSolvency {
        cash_coordinate: 0,
        maintenance: constant(5),
        reserved: constant(0),
    }];
    let constraints = funded_policy_constraints(&program, &pools, Vec::new())
        .expect("chosen five-unit buffer is a candidate invariant");
    prove_invariant(&program, constraints.clone(), Q::from_u64(5))
        .expect("cash may fall from ten to five, then original feedback stops every further loss");

    // An asserted lower floor does not repair feedback that continues to spend it.
    let unsafe_program = loss_feedback(0);
    assert!(prove_invariant(&unsafe_program, constraints, Q::from_u64(5)).is_err());
    assert!(prove_invariant(&unsafe_program, Vec::new(), Q::from_u64(5)).is_err());
}
