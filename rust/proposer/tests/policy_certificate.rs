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
fn crossed_laws_mix_complete_decisions_not_positions_or_marginal_returns() {
    let action = |id, elapsed: Q| PolicyAction {
        from_state: 0,
        decision_id: id,
        outcomes: vec![
            outcome(0, elapsed.clone(), vec![Q::one()]),
            outcome(0, elapsed, vec![q(1, 4).neg()]),
        ],
    };
    let up = vec![Q::one(), Q::zero()];
    let down = vec![Q::zero(), Q::one()];
    let mut model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1)],
        actions: vec![
            action(8, Q::one()),
            action(2, Q::from_u64(3)),
            PolicyAction {
                from_state: 0,
                decision_id: 6,
                outcomes: vec![outcome(0, Q::one(), vec![])],
            },
        ],
        laws: vec![
            PolicyLaw {
                law_id: 1,
                probabilities: vec![up.clone(), down.clone(), vec![Q::one()]],
            },
            PolicyLaw {
                law_id: 2,
                probabilities: vec![down, up, vec![Q::one()]],
            },
        ],
    };
    for _ in 0..2 {
        let s = solve_certified_policy(&model, 9, &Q::one()).unwrap();
        assert!(s.checked.action_probability == [q(1, 2), q(1, 2), Q::zero()]);
        // E log W / E time = log(3/2)/4, not the mean of per-leg rates.
        assert!(s.checked.lower_rate.sub(&q(101, 1000)).is_positive());
        assert!(s.checked.lower_rate.sub(&q(102, 1000)).is_negative());
        let mut unpaired = s.witness;
        unpaired.action_probability = vec![Q::one(), Q::zero(), Q::zero()];
        assert!(!matches!(
            check_policy_certificate(&model, &unpaired, 9),
            Verdict::Established { .. }
        ));
        model.laws.reverse();
    }
    // Zero probability cannot hide an insolvent intra-action posting.
    model.actions[0].outcomes.push(outcome(
        0,
        Q::one(),
        vec![Q::from_u64(2).neg(), Q::from_u64(3)],
    ));
    for law in &mut model.laws {
        law.probabilities[0].push(Q::zero());
    }
    assert!(matches!(
        solve_certified_policy(&model, 9, &Q::one()),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PoolShortfall,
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
    // Either law-specific optimizer loses log(2) under the other law. Draw
    // between whole baskets, never buy the union of the two positive weights.
    assert!(solution
        .checked
        .lower_rate
        .abs()
        .sub(&q(1, 1_000_000))
        .is_negative());
    assert!(solution.witness.action_probability == vec![q(1, 2), q(1, 2)]);
    assert!(solution.witness.occupancy[0] == solution.witness.occupancy[1]);
    assert!(matches!(
        solve_certified_policy(&model, 8, &q(1, 1_000_000)),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PolicyGrowthGap,
            ..
        })
    ));
}
