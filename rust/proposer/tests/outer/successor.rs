//! Same recorded fill/debit/balance as the outer test. A hypothetical
//! perfect settlement read for $0.10, not an observed signal or usable law.
use super::{model, qu, PolicyLaw, PolicyModel, Q};
use proposer::growth::information::successor::{
    compare, funded_net, stress, Charge, Prior, Schedule,
};
use proposer::growth::outer::frontier::Test;
use proposer::DiscreteLaw;

fn schedule(paid: bool) -> PolicyModel {
    let (raw, _, _) = model();
    let mut m = raw.clone();
    m.states = vec![raw.states[0].clone(); 2];
    if paid {
        m.states[1].information_class = 1;
    }
    m.actions.clear();
    let mut probabilities = vec![];
    for s in 0..2 {
        for (i, act) in raw.actions.iter().enumerate() {
            let mut action = act.clone();
            action.from_state = s;
            let range = if i == 0 { s..s + 1 } else { 2 * s..2 * s + 2 };
            action.outcomes = act.outcomes[range].to_vec();
            for path in &mut action.outcomes {
                let mut next = raw.states[path.next_state].clone();
                path.elapsed = Q::from_u64(5);
                path.next_state = m.states.len();
                if paid {
                    let mut fee = raw.actions[1].outcomes[1].pool_paths[0].postings[0].clone();
                    fee.occurrence.id = 77;
                    fee.occurrence.inputs[0] = qu(1, 10).neg();
                    fee.posting.occurrence_id = 77;
                    fee.posting.amount = qu(1, 10).neg();
                    path.pool_paths[0].postings.insert(0, fee);
                    path.pool_paths[0].maintenance.insert(0, Q::zero());
                    next.pools[0].opening_cash = next.pools[0].opening_cash.sub(&qu(1, 10));
                }
                m.states.push(next);
            }
            probabilities.push(if i == 0 {
                vec![Q::one()]
            } else {
                vec![Q::zero(), Q::one()]
            });
            m.actions.push(action);
        }
    }
    m.laws = [17, 31]
        .into_iter()
        .map(|law_id| PolicyLaw {
            law_id,
            probabilities: probabilities.clone(),
        })
        .collect();
    m
}

fn prior() -> Prior {
    Prior::from([
        (17, DiscreteLaw::of(vec![qu(1, 2), qu(1, 2)]).unwrap()),
        (31, DiscreteLaw::of(vec![qu(3, 5), qu(2, 5)]).unwrap()),
    ])
}
fn side<'a>(model: &'a PolicyModel, mask: &'a [Vec<bool>]) -> Schedule<'a> {
    Schedule {
        model,
        unbounded: mask,
        states: &[0, 1],
    }
}
fn fee() -> Charge {
    Charge {
        pool: 1,
        term: 0,
        occurrence: 77,
        amount: qu(1, 10),
        headroom: Q::one(),
    }
}

#[test]
fn charge_is_paid_once_and_the_informed_policy_survives_outer_stress_only_above_its_cut() {
    let b = schedule(false);
    let mut a = schedule(true);
    a.laws.reverse();
    let mask = vec![vec![false], vec![false; 2], vec![false], vec![false; 2]];
    let x = side(&b, &mask);
    let y = side(&a, &mask);
    let prior = prior();
    let hurdle = qu(1, 1000);
    let mut event = mask.clone();
    event[1][1] = true;
    let r = stress(&x, &y, &prior, &hurdle, 12, &event).unwrap();
    let v = &r.comparison;
    assert!(v.committed.policy[&0][&19] == Q::one());
    assert!(v.informed.policy[&0][&20] == Q::one() && v.informed.policy[&1][&19] == Q::one());
    let flat = compare(&x, &y, &prior, &Q::zero(), 12).unwrap();
    assert!(flat.improvement == v.improvement && flat.informed.policy == v.informed.policy);
    assert!(compare(&x, &y, &prior, &hurdle.neg(), 12).is_err());
    assert!(v.improvement.lower.is_positive());
    let cash = v.cash.as_ref().unwrap();
    assert!(cash.best_committed.is_zero() && cash.selected == qu(23888, 10000));
    assert!(
        v.informed.laws[&31].prior == prior[&31] && v.informed.laws[&17].seconds == Q::from_u64(5)
    );
    assert!(v.informed.laws[&31].cash_change == Some(qu(288656, 100000)));
    assert!(funded_net(&x, &y, &prior, &hurdle, 12, &fee()).unwrap() == cash.selected);
    assert!(funded_net(
        &x,
        &y,
        &prior,
        &hurdle,
        12,
        &Charge {
            headroom: qu(1, 100),
            ..fee()
        }
    )
    .is_err());
    assert!(funded_net(
        &x,
        &y,
        &prior,
        &hurdle,
        12,
        &Charge {
            occurrence: 3,
            ..fee()
        }
    )
    .is_err());
    let p = &r.laws[0].adverse.as_ref().unwrap().0;
    assert!(p.sub(&qu(2, 100)).is_positive() && p.sub(&qu(3, 100)).is_negative());
    assert!(matches!(r.test(p).unwrap(), Test::Adverse { .. }));
    assert!(r.test(&qu(3, 100)).unwrap() == Test::Strict);
    assert!(matches!(
        r.test(&qu(3, 5)).unwrap(),
        Test::Incompatible { law: 17 }
    ));
    // Even a zero-probability no-fill can carry censored exposure in the lift.
    let mut pending = mask.clone();
    pending[1][0] = true;
    let y = side(&a, &pending);
    assert!(compare(&x, &y, &prior, &Q::zero(), 12).is_err());
    let r = stress(&x, &y, &prior, &hurdle, 12, &event).unwrap();
    assert!(r.comparison.cash.is_none());
    assert!(matches!(
        r.test(&qu(3, 100)).unwrap(),
        Test::UnboundedClock { .. }
    ));
}

#[test]
fn worse_paid_read_hidden_policy_and_foreign_inventory_do_not_become_value() {
    let b = schedule(false);
    let mut a = schedule(true);
    let mask = vec![vec![false], vec![false; 2], vec![false], vec![false; 2]];
    let x = side(&b, &mask);
    let prior = prior();
    let hurdle = qu(1, 1000);
    a.states[1].information_class = 0;
    assert!(compare(&x, &side(&a, &mask), &prior, &hurdle, 12)
        .unwrap()
        .improvement
        .upper
        .is_negative());
    a.actions[3].decision_id = 88;
    assert!(compare(&x, &side(&a, &mask), &prior, &hurdle, 12).is_err());
    let mut a = schedule(true);
    let y = side(&a, &mask);
    assert!(compare(
        &x,
        &Schedule {
            states: &[0, 0],
            ..y
        },
        &prior,
        &hurdle,
        12
    )
    .is_err());
    assert!(compare(&y, &x, &prior, &hurdle, 12).is_err());
    for s in &mut a.states {
        s.pools[0].opening_cash = s.pools[0].opening_cash.add(&Q::one());
    }
    assert!(compare(&x, &side(&a, &mask), &prior, &hurdle, 12).is_err());
    let mut a = schedule(true);
    a.actions[1].outcomes[0].pool_paths[0].maintenance[0] = Q::from_u64(1000);
    assert!(compare(&x, &side(&a, &mask), &prior, &hurdle, 12).is_err());
    let mut a = schedule(true);
    a.actions[1].outcomes[1].elapsed = Q::from_u64(1000);
    let delayed = compare(&x, &side(&a, &mask), &prior, &hurdle, 12).unwrap();
    assert!(delayed.improvement.upper.is_negative() && delayed.cash.is_none());
    assert!(compare(&x, &side(&a, &mask), &prior, &Q::zero(), 12).is_err());
}
