//! Algebraic controls for the recovery witness. These transition and duration
//! interventions are not empirical execution laws or permission to trade.
use exact::amount::ScalarExpr;
use exact::certificate::RejectReason;
use exact::conservation::{Occurrence, PostingTerm, TermPosting};
use exact::num::Q;
use exact::policy_certificate::{
    InputScaling, PolicyAction, PolicyCoordinates, PolicyLaw, PolicyModel, PolicyOutcome,
    PolicyPool, PolicyPoolPath, PolicyPosting, PolicyState,
};
use proposer::growth::continuing_recovery::evaluate_recovery;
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

fn action(s: usize, outcomes: Vec<PolicyOutcome>) -> PolicyAction {
    PolicyAction {
        from_state: s,
        decision_id: 1,
        outcomes,
    }
}

// Start in 0, then exit after a geometric number of attempts. The first law
// enters the fast or slow class with equal probability. The second law never
// enters the fast class. Both laws retain the same losing structural paths.
fn split() -> PolicyModel {
    PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(0), state(1), state(2), state(3)],
        actions: vec![
            action(
                0,
                vec![
                    outcome(0, Q::one(), vec![]),
                    outcome(1, Q::one(), vec![]),
                    outcome(2, Q::one(), vec![]),
                ],
            ),
            action(1, vec![outcome(1, Q::one(), vec![Q::one()])]),
            action(2, vec![outcome(2, q(10, 1), vec![Q::one()])]),
            action(3, vec![outcome(3, Q::one(), vec![q(1, 2).neg()])]),
        ],
        laws: vec![
            PolicyLaw {
                law_id: 10,
                probabilities: vec![
                    vec![q(1, 2), q(1, 4), q(1, 4)],
                    vec![Q::one()],
                    vec![Q::one()],
                    vec![Q::one()],
                ],
            },
            PolicyLaw {
                law_id: 20,
                probabilities: vec![
                    vec![Q::zero(), Q::zero(), Q::one()],
                    vec![Q::one()],
                    vec![Q::one()],
                    vec![Q::one()],
                ],
            },
        ],
    }
}
fn flags() -> Vec<Vec<bool>> {
    vec![vec![true; 3], vec![false], vec![false], vec![true]]
}

#[test]
fn initial_distribution_mixes_before_dividing_and_distinguishes_transient_clocks() {
    let model = split();
    let result = evaluate_recovery(&model, 0, &flags(), &vec![Q::one(); 4], 10).unwrap();
    let law = &result.laws[0];
    assert!(law.transient_states == [0] && law.bias[0] == q(2, 1));
    assert_eq!(law.transient_unbounded_paths.len(), 3);
    assert!(law.occupation == [Q::zero(), q(1, 2), q(1, 2), Q::zero()]);
    assert!(law.elapsed_lower == q(11, 2));
    assert!(law.classes.iter().all(|c| c.absorption == q(1, 2)));
    assert!(law.rates.worst.lower.mul(&q(11, 2)) == law.gain.lower);
    assert!(result.laws[1].occupation == [Q::zero(), Q::zero(), Q::one(), Q::zero()]);
    assert!(result.worst.lower.mul(&q(10, 1)) == law.gain.lower);
    assert!(result.worst.lower.is_positive());
}

#[test]
fn recurring_unbounded_clocks_tend_to_zero_from_the_correct_side() {
    let mut mask = flags();
    mask[1][0] = true;
    let policy = vec![Q::one(); 4];
    let result = evaluate_recovery(&split(), 0, &mask, &policy, 10).unwrap();
    assert!(result.worst.lower.is_zero() && result.worst.upper.is_zero());
    assert!(result.laws[0].rates.all.upper.is_positive());
    assert!(result.laws[1].rates.worst.lower.is_positive());
    let loss = evaluate_recovery(&split(), 3, &mask, &policy, 10).unwrap();
    assert!(loss.worst.upper.is_negative() && loss.laws[0].rates.all.upper.is_zero());
    // Completion by a fixed, longer clock makes a negative per-time rate less negative.
    let mut model = split();
    model.actions[3].outcomes[0].elapsed = q(10, 1);
    mask[3][0] = false;
    let fixed = evaluate_recovery(&model, 3, &mask, &policy, 10).unwrap();
    assert!(fixed.worst.upper.mul(&q(10, 1)) == loss.worst.upper);
}

#[test]
fn periodic_class_has_nonstationary_entry_bias() {
    let mut model = split();
    model.actions[1].outcomes[0].next_state = 2;
    model.actions[2].outcomes[0].next_state = 1;
    let result = evaluate_recovery(&model, 1, &flags(), &vec![Q::one(); 4], 10).unwrap();
    let law = &result.laws[0];
    assert!(law.classes.len() == 1 && law.classes[0].states == [1, 2]);
    assert!(law.bias == [Q::zero(), q(1, 4), q(1, 4).neg(), Q::zero()]);
    assert!(law.elapsed_lower == q(11, 2));
}

#[test]
fn unreachable_ruin_bad_clock_and_hidden_menus_are_rejected() {
    let policy = vec![Q::one(); 4];
    let mut model = split();
    assert!(evaluate_recovery(&model, 0, &[], &policy, 8).is_err());
    assert!(evaluate_recovery(&model, 0, &flags(), &policy[..3], 8).is_err());
    assert!(evaluate_recovery(&model, 4, &flags(), &policy, 8).is_err());
    model.actions[3].outcomes[0].elapsed = Q::zero();
    assert!(evaluate_recovery(&model, 0, &flags(), &policy, 8).is_err());
    model = split();
    model.actions[3].outcomes[0] = outcome(3, Q::one(), vec![q(2, 1).neg()]);
    assert!(evaluate_recovery(&model, 0, &flags(), &policy, 8).is_err());
    model = split();
    model.states[2].information_class = 1;
    model.actions[2].decision_id = 2;
    assert!(matches!(
        evaluate_recovery(&model, 0, &flags(), &policy, 8),
        Err(ProposerError::Rejected(
            RejectReason::PolicyInformationMismatch
        ))
    ));
}
