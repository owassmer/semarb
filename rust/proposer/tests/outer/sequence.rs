//! The original partial's posted debit, size, fee and keeper balance.
//! Controlled exogenous information and successor laws; no inference from
//! a quoted market to a fill. This deliberately includes unreachable losses.
use super::{model, qu, PolicyAction, PolicyLaw, PolicyModel, Q};
use proposer::growth::sequence::{solve, verify, Horizon};

fn case() -> (PolicyModel, Horizon) {
    let (mut m, _, _) = model();
    let mut hold = m.actions[0].clone();
    hold.outcomes.truncate(1);
    let mut paid = m.actions[1].outcomes[3].clone();
    paid.pool_paths[0].postings.truncate(1);
    paid.pool_paths[0].maintenance.truncate(2);
    let charge = qu(1, 100);
    let item = &mut paid.pool_paths[0].postings[0];
    item.occurrence.inputs[0] = charge.neg();
    item.posting.amount = charge.neg();
    paid.elapsed = Q::one();
    paid.next_state = 2;
    let mut other = paid.clone();
    other.next_state = 3;
    let read = PolicyAction {
        from_state: 0,
        decision_id: 21,
        outcomes: vec![paid, other],
    };
    let mut win = m.actions[1].outcomes[1].clone();
    let mut lose = m.actions[1].outcomes[3].clone();
    let mut rich = m.states[win.next_state].clone();
    let mut poor = m.states[lose.next_state].clone();
    let mut a = m.states[0].clone();
    let mut b = a.clone();
    for (i, s) in [&mut a, &mut b, &mut rich, &mut poor]
        .into_iter()
        .enumerate()
    {
        s.information_class = u64::try_from(i + 2).unwrap();
        s.pools[0].opening_cash = s.pools[0].opening_cash.sub(&charge);
    }
    win.next_state = 4;
    lose.next_state = 5;
    win.elapsed = Q::from_u64(4);
    lose.elapsed = Q::from_u64(4);
    m.states.truncate(2);
    m.states.extend([a, b, rich, poor]);
    m.actions = vec![hold, read];
    for from_state in [2, 3] {
        for decision_id in [11, 12] {
            m.actions.push(PolicyAction {
                from_state,
                decision_id,
                outcomes: vec![win.clone(), lose.clone()],
            });
        }
    }
    let left = vec![Q::one(), Q::zero()];
    let right = vec![Q::zero(), Q::one()];
    let law = |law_id, x: &Vec<Q>, y: &Vec<Q>| PolicyLaw {
        law_id,
        probabilities: vec![
            vec![Q::one()],
            x.clone(),
            x.clone(),
            y.clone(),
            x.clone(),
            y.clone(),
        ],
    };
    m.laws = vec![law(1, &left, &right), law(2, &right, &left)];
    (
        m,
        Horizon {
            seconds: Q::from_u64(5),
            terminal: [1, 4, 5].into_iter().collect(),
        },
    )
}

#[test]
fn successor_value_changes_the_first_action_without_reselecting_the_law() {
    let (mut m, h) = case();
    let gap = qu(1, 1_000_000);
    let p = solve(&m, 0, 12, &gap, &h).unwrap();
    assert!(p.lower_rate.is_positive());
    assert!(
        p.action_probability
            == [
                Q::zero(),
                Q::one(),
                Q::one(),
                Q::zero(),
                Q::zero(),
                Q::one()
            ]
    );
    let mut forged = p.clone();
    forged.upper_rate = Q::zero();
    assert!(verify(&m, 0, 12, &gap, &h, &forged).is_err());
    // With the signal suppressed the same first decision would require
    // seeing the hidden law. Neither the fee nor any loss disappears.
    m.states[3].information_class = 2;
    assert!(verify(&m, 0, 12, &gap, &h, &p).is_err());
    let hidden = solve(&m, 0, 12, &gap, &h).unwrap();
    assert!(hidden.action_probability[0] == Q::one() && hidden.lower_rate.is_zero());
    m.actions[5].decision_id = 13;
    assert!(solve(&m, 0, 12, &gap, &h).is_err());
}

#[test]
fn no_truncation_no_lookahead_no_zero_mass_waiver() {
    let (m, h) = case();
    let gap = qu(1, 1_000_000);
    let mut end = h.clone();
    end.terminal.remove(&4);
    assert!(solve(&m, 0, 12, &gap, &end).is_err());
    end.terminal.insert(4);
    end.terminal.insert(2);
    assert!(solve(&m, 0, 12, &gap, &end).is_err());
    let mut late = m.clone();
    late.actions[2].outcomes[1].elapsed = Q::from_u64(6);
    assert!(solve(&late, 0, 12, &gap, &h).is_err());
    let mut broke = m.clone();
    broke.actions[2].outcomes[1].pool_paths[0].maintenance[0] = Q::from_u64(1000);
    assert!(solve(&broke, 0, 12, &gap, &h).is_err());
    let mut forgotten = m.clone();
    let mut extra = forgotten.actions[1].clone();
    extra.decision_id = 999;
    forgotten.actions.push(extra);
    for law in &mut forgotten.laws {
        law.probabilities.push(law.probabilities[1].clone());
    }
    assert!(solve(&forgotten, 0, 12, &gap, &h).is_err());
}
