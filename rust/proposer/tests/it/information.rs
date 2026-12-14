//! This is an information relaxation, not an empirical intervention model.
//! Use the two outcomes of a binary and a unit bankroll. One decision is
//! hold, the other pays +100% or -50%. A test signal resolves which state.
use exact::amount::ScalarExpr;
use exact::conservation::{Occurrence, PostingTerm, TermPosting};
use exact::num::Q;
use exact::policy_certificate::{
    InputScaling, PolicyAction, PolicyCoordinates, PolicyLaw, PolicyModel, PolicyOutcome,
    PolicyPool, PolicyPoolPath, PolicyPosting, PolicyState,
};
use proposer::growth::{continuing_recovery::Interval, information::value_signal};
use proposer::{q_ratio_u64, DiscreteLaw};
use std::collections::BTreeMap;

fn half() -> Q {
    q_ratio_u64(1, 2).unwrap()
}
fn law(p: Q) -> DiscreteLaw {
    DiscreteLaw::of(vec![p.clone(), Q::one().sub(&p)]).unwrap()
}
fn experiment() -> PolicyModel {
    let mut states = Vec::new();
    let mut actions = Vec::new();
    for (state, net) in [Q::one(), half().neg()].into_iter().enumerate() {
        states.push(PolicyState {
            information_class: u64::try_from(state).unwrap(),
            pools: vec![PolicyPool {
                pool_id: 0,
                unit_id: 0,
                opening_cash: Q::one(),
                numeraire_rate: Q::one(),
            }],
        });
        for (id, gain) in [(1, net), (2, Q::zero())] {
            actions.push(PolicyAction {
                from_state: state,
                decision_id: id,
                outcomes: vec![PolicyOutcome {
                    next_state: state,
                    elapsed: Q::one(),
                    pool_paths: vec![PolicyPoolPath {
                        maintenance: vec![Q::zero(); 2],
                        postings: vec![PolicyPosting {
                            occurrence: Occurrence {
                                id,
                                inputs: vec![gain.clone()],
                            },
                            term: PostingTerm {
                                id,
                                input_count: 1,
                                expression: ScalarExpr::Input { name: 0 },
                            },
                            posting: TermPosting {
                                occurrence_id: id,
                                term_id: id,
                                amount: gain,
                            },
                            term_input_scaling: vec![InputScaling::Capital],
                        }],
                    }],
                }],
            });
        }
    }
    PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states,
        actions,
        laws: vec![PolicyLaw {
            law_id: 7,
            probabilities: vec![vec![Q::one()]; 4],
        }],
    }
}

#[test]
fn contingent_policy_prices_the_read_and_the_cost_in_nats() {
    let mut m = experiment();
    let mask = vec![vec![false]; 4];
    let prior = BTreeMap::from([(7, law(half()))]);
    let r = value_signal(&m, &prior, &mask, &half(), 12).unwrap();
    assert!(r.policy[&0][&1] == Q::one() && r.policy[&1][&2] == Q::one());
    // Expected log benefit is log(2)/2, not log of expected cash.
    assert!(r
        .improvement
        .lower
        .sub(&q_ratio_u64(346, 1000).unwrap())
        .is_positive());
    assert!(r
        .improvement
        .upper
        .sub(&q_ratio_u64(347, 1000).unwrap())
        .is_negative());
    assert!(r
        .net(&Interval {
            lower: half(),
            upper: Q::one()
        })
        .unwrap()
        .upper
        .is_negative());
    assert!(r
        .net(&Interval {
            lower: half(),
            upper: Q::zero()
        })
        .is_err());
    m.states[1].information_class = 0;
    let none = value_signal(&m, &prior, &mask, &half(), 12).unwrap();
    assert!(none.improvement.lower.is_zero());
    m.actions[3].decision_id = 9;
    assert!(value_signal(&m, &prior, &mask, &half(), 12).is_err());
}

#[test]
fn whole_law_and_censoring_constraints_survive_the_signal_split() {
    let mut m = experiment();
    m.laws.push(PolicyLaw {
        law_id: 8,
        probabilities: vec![vec![Q::one()]; 4],
    });
    let mut mask = vec![vec![false]; 4];
    let mut prior = BTreeMap::from([(7, law(half()))]);
    assert!(value_signal(&m, &prior, &mask, &half(), 8).is_err());
    prior.insert(8, law(Q::zero()));
    let loss = value_signal(&m, &prior, &mask, &half(), 8).unwrap();
    assert!(loss.improvement.upper.is_zero());
    prior.insert(8, law(Q::one()));
    mask[0][0] = true;
    let censored = value_signal(&m, &prior, &mask, &half(), 8).unwrap();
    assert!(censored.improvement.upper.is_zero());
    assert!(censored.policy[&0][&2] == Q::one());
    mask[1][0] = true;
    assert!(value_signal(&m, &prior, &mask, &half(), 8).is_err());
}
