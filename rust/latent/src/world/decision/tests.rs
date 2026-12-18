use super::*;
use crate::world::{Award, Observation};
use exact::policy_certificate::{
    PolicyAction, PolicyLaw, PolicyOutcome, PolicyPool, PolicyPoolPath, PolicyState,
};
use std::sync::Arc;
// Analytical control. Both paths leave cash unchanged. The opportunity
// available at the next decision has relative value +1 or −1. Waiting has
// value zero. These are test values, never forecasts or venue observations.
fn domain() -> Native {
    let o = Observation {
        tape: [0u8; 32],
        cut: 8,
        at: view::Stamp {
            wall_ns: 20,
            monotonic_ns: 15,
        },
        listing: (b"test".to_vec(), b"event".to_vec()),
        origin: "test".into(),
        book_seq: Some(7),
        sources: Vec::new(),
        missing_sources: 0,
        one_in: 1,
        bid: None,
        ask: None,
        last_print: None,
        payout_limit: None,
        settlement_scale: None,
        reference_scale: None,
        quotes: [None, None, None],
        realized_vol_ticks: 0.0,
        recent_flow_rate: 0.0,
        recall_max_sim: 0.0,
        latest: Arc::new([0.; super::super::physical::P]),
        neighbors: Arc::new(Vec::new()),
        statements: Vec::new(),
        declaration: Arc::new([0.; super::super::history::F]),
        filtered: Arc::new(vec![[0.; super::super::physical::P]; 3]),
        filtered_std: Arc::new(vec![[0.; super::super::physical::P]; 3]),
        filtered_grad: Arc::new(vec![[0.; super::super::physical::P]; 3]),
        filter_rates: Arc::new(vec![1.0; 3]),
        event_filtered: Arc::new([0.; super::super::physical::P]),
        event_filtered_std: Arc::new([0.; super::super::physical::P]),
        event_filtered_grad: Arc::new([0.; super::super::physical::P]),
        event_rate: 0.5,
        own: Arc::new([0.; super::super::history::F]),
        touch: [0.; super::super::history::TOUCH],
    };
    Native {
        scope: vec![Arc::new(o)],
        outcomes: [Q::zero(), Q::one()]
            .into_iter()
            .map(|q| {
                vec![Award {
                    amount: Some(q),
                    asset_matches_quote: true,
                    due_after_ns: None,
                    terms: vec![],
                    marginal: None,
                }]
            })
            .collect(),
    }
}
fn policy() -> PolicyModel {
    let state = |k| PolicyState {
        information_class: k,
        pools: vec![PolicyPool {
            pool_id: 11,
            unit_id: 12,
            opening_cash: Q::from_u64(10),
            numeraire_rate: Q::one(),
        }],
    };
    let outcome = |next_state, t| PolicyOutcome {
        next_state,
        elapsed: Q::from_u64(t),
        pool_paths: vec![PolicyPoolPath {
            postings: vec![],
            maintenance: vec![Q::zero()],
        }],
    };
    let action = |decision_id, a, b| PolicyAction {
        from_state: 0,
        decision_id,
        outcomes: vec![outcome(a, 1), outcome(b, 9)],
    };
    PolicyModel {
        coordinates: PolicyCoordinates::NativeBalances,
        states: vec![state(0), state(1), state(2)],
        actions: vec![action(10, 0, 0), action(11, 1, 2)],
        laws: vec![PolicyLaw {
            law_id: 1,
            probabilities: vec![vec![Q::one(), Q::zero()]; 2],
        }],
    }
}
fn compare(model: &PolicyModel, mask: Vec<bool>) -> Result<Comparison, String> {
    let policy = PolicyRows {
        model,
        menu: [1; 32],
        cut: 8,
        hold: 0,
        action_id: &[10, 11],
        worlds: &[vec![0, 0], vec![1, 1]],
        terms: 1,
    };
    policy.bind(
        [1; 32],
        domain(),
        10,
        mask,
        Continuation::Relative {
            through: 8,
            values: &[Q::zero(), Q::one(), Q::one().neg()],
        },
    )
}
#[test]
fn score_elicits_ratio_of_expectations_and_is_not_an_oracle_winner() {
    let m = policy();
    let a = compare(&m, vec![true, false]).unwrap();
    let b = compare(&m, vec![false, true]).unwrap();
    // p=(.75,.25): gain=.5, time=3. Averaging path rates gives .7222, not 1/6.
    let truth = [3f32.ln(), 0.];
    let loss =
        |x: &[f32]| 0.75 * a.loss_at(x).unwrap().unwrap() + 0.25 * b.loss_at(x).unwrap().unwrap();
    assert!((a.loss_at(&truth).unwrap().unwrap() - (1f32 - 1. / 6.).powi(2)).abs() < 1e-5);
    assert!(loss(&truth) < loss(&[0., 0.]));
    assert!(loss(&truth) < loss(&[9., 0.]));
    assert!(compare(&m, vec![true, true])
        .unwrap()
        .loss_at(&truth)
        .unwrap()
        .is_none());
    assert!(compare(&m, vec![false, false]).is_err());
}
#[test]
fn losing_world_still_needs_funding_and_clock() {
    let mut m = policy();
    m.actions[1].outcomes[1].pool_paths[0].maintenance[0] = Q::from_u64(11);
    assert!(compare(&m, vec![true, false]).is_err());
    let mut m = policy();
    m.actions[1].outcomes[1].elapsed = Q::one();
    assert!(compare(&m, vec![true, false]).is_err());
    let mut m = policy();
    m.actions.swap(0, 1);
    assert!(compare(&m, vec![true, false]).is_err());
}
