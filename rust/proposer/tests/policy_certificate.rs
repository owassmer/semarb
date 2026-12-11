use exact::amount::ScalarExpr;
use exact::certificate::{Verdict, WitnessKind};
use exact::conservation::{Occurrence, PostingTerm, TermPosting};
use exact::num::Q;
use exact::policy_certificate::{
    check_policy_certificate, InputScaling, PolicyAction, PolicyCoordinates, PolicyLaw,
    PolicyModel, PolicyOutcome, PolicyPool, PolicyPoolPath, PolicyPosting, PolicyState,
};
use proposer::growth::solve_certified_policy;
use proposer::{q_ratio_u64, ProposerError};

fn q(numerator: u64, denominator: u64) -> Q {
    q_ratio_u64(numerator, denominator).expect("positive denominator")
}

fn state(information_class: u64) -> PolicyState {
    PolicyState {
        information_class,
        pools: vec![PolicyPool {
            pool_id: 1,
            unit_id: 1,
            opening_cash: Q::one(),
            numeraire_rate: Q::one(),
        }],
    }
}

fn outcome(next_state: usize, elapsed: Q, postings: Vec<Q>) -> PolicyOutcome {
    let maintenance = vec![Q::zero(); postings.len() + 1];
    let postings = postings
        .into_iter()
        .enumerate()
        .map(|(index, amount)| {
            let id = u64::try_from(index).expect("small control");
            PolicyPosting {
                term_input_scaling: vec![InputScaling::Capital],
                occurrence: Occurrence {
                    id,
                    inputs: vec![amount.clone()],
                },
                term: PostingTerm {
                    id,
                    input_count: 1,
                    expression: ScalarExpr::Input { name: 0 },
                },
                posting: TermPosting {
                    occurrence_id: id,
                    term_id: id,
                    amount,
                },
            }
        })
        .collect();
    PolicyOutcome {
        next_state,
        elapsed,
        pool_paths: vec![PolicyPoolPath {
            postings,
            maintenance,
        }],
    }
}

fn deterministic_law(actions: usize) -> PolicyLaw {
    PolicyLaw {
        law_id: 1,
        probabilities: vec![vec![Q::one()]; actions],
    }
}

#[test]
fn proposer_returns_an_admitted_after_cost_time_normalized_policy() {
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1)],
        actions: vec![PolicyAction {
            from_state: 0,
            decision_id: 1,
            outcomes: vec![outcome(0, q(2, 1), vec![Q::one(), q(1, 10).neg()])],
        }],
        laws: vec![deterministic_law(1)],
    };
    let solution =
        solve_certified_policy(&model, 8, &q(1, 1_000_000)).expect("after-cost positive control");
    assert!(solution.checked.lower_rate.sub(&q(3, 10)).is_positive());
    assert!(q(1, 3).sub(&solution.checked.upper_rate).is_positive());
    assert!(solution.witness.occupancy[0] == vec![q(1, 2)]);
    assert!(matches!(
        check_policy_certificate(&model, &solution.witness, 8),
        Verdict::Established { .. }
    ));
}

#[test]
fn proposer_cycles_through_both_states_and_counts_elapsed_time() {
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1), state(2)],
        actions: vec![
            PolicyAction {
                from_state: 0,
                decision_id: 1,
                outcomes: vec![outcome(1, Q::one(), vec![Q::one()])],
            },
            PolicyAction {
                from_state: 1,
                decision_id: 2,
                outcomes: vec![outcome(0, q(2, 1), vec![])],
            },
        ],
        laws: vec![deterministic_law(2)],
    };
    let solution = solve_certified_policy(&model, 8, &q(1, 1_000_000))
        .expect("three units of time for log two of growth");
    assert!(solution.witness.occupancy[0] == vec![q(1, 3), q(1, 3)]);
    assert!(solution.checked.lower_rate.sub(&q(23, 100)).is_positive());
    assert!(q(24, 100).sub(&solution.checked.upper_rate).is_positive());
}

#[test]
fn proposer_keeps_the_losing_recurrent_class_in_its_lower_bound() {
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1), state(2)],
        actions: vec![
            PolicyAction {
                from_state: 0,
                decision_id: 1,
                outcomes: vec![outcome(0, Q::one(), vec![Q::one()])],
            },
            PolicyAction {
                from_state: 1,
                decision_id: 2,
                outcomes: vec![outcome(1, Q::one(), vec![q(1, 2).neg()])],
            },
        ],
        laws: vec![deterministic_law(2)],
    };
    let solution = solve_certified_policy(&model, 8, &q(2, 1))
        .expect("honest wide bracket across disconnected classes");
    assert!(solution.checked.lower_rate.is_negative());
    assert!(solution.checked.upper_rate.is_positive());
    assert!(matches!(
        solve_certified_policy(&model, 8, &q(1, 1_000_000)),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PolicyGrowthGap,
            ..
        })
    ));
}

#[test]
fn proposer_evaluates_one_candidate_under_both_whole_laws() {
    let positive = outcome(0, Q::one(), vec![Q::one()]);
    let negative = outcome(0, Q::one(), vec![q(1, 2).neg()]);
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1)],
        actions: vec![
            PolicyAction {
                from_state: 0,
                decision_id: 1,
                outcomes: vec![positive.clone(), negative.clone()],
            },
            PolicyAction {
                from_state: 0,
                decision_id: 2,
                outcomes: vec![positive, negative],
            },
        ],
        laws: vec![
            PolicyLaw {
                law_id: 1,
                probabilities: vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]],
            },
            PolicyLaw {
                law_id: 2,
                probabilities: vec![vec![Q::zero(), Q::one()], vec![Q::one(), Q::zero()]],
            },
        ],
    };
    let solution = solve_certified_policy(&model, 8, &q(2, 1))
        .expect("a valid common policy can have a wide robust bracket");
    assert!(solution.checked.lower_rate.is_negative());
    assert!(solution.witness.action_probability == vec![Q::one(), Q::zero()]);
    assert!(solution.witness.occupancy[0] == solution.witness.occupancy[1]);
    assert!(matches!(
        solve_certified_policy(&model, 8, &q(1, 1_000_000)),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PolicyGrowthGap,
            ..
        })
    ));
}
