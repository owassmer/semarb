//! The original partial's posted debit, size, fee and keeper balance.
//! Controlled exogenous information and successor laws; no inference from
//! a quoted market to a fill. This deliberately includes unreachable losses.
use super::{model, qu, PolicyAction, PolicyLaw, PolicyModel, Q};
use proposer::growth::sequence::{
    conditional_changes, solve, solve_causal, verify, verify_causal, DomainProof, Horizon, Intervention, Reference,
};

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
fn an_ex_ante_gain_cannot_spend_a_command_declined_after_the_signal() {
    let (mut model, horizon) = case();
    // Both persistent laws reach the same report. Under the first, a
    // change wins. Under the second it loses, even though that law has
    // ample slack in the opening contrast. A maximin solve at time zero
    // alone would consume the slack and choose the change.
    model.laws[1].probabilities[1] = vec![Q::one(), Q::zero()];
    let fixed = [Q::zero(), Q::one(), Q::zero(), Q::one(), Q::one(), Q::zero()];
    let tempting = [Q::zero(), Q::one(), Q::one(), Q::zero(), Q::one(), Q::zero()];
    let floors = [Q::zero(), Q::one()];
    let gap = qu(1, 1_000_000);
    let query = Intervention {
        model: &model,
        start: 0,
        horizon: &horizon,
        first: 1,
        reference: Reference::Continue { fixed: &fixed, paired_nats: &floors, admissible:&[true;6] },
    };
    let change = conditional_changes(&model, 0, &horizon, 12, &tempting, &fixed).unwrap();
    assert_eq!(change[&2].reaching_laws, 2);
    assert!(change[&2].upper_nats.is_negative());
    let plan = solve_causal(&query, 12, &gap).unwrap();
    assert!(plan.action_probability == fixed);
    assert!(plan.lower_rate.is_zero() && plan.upper_rate.is_zero());
    let mut incomplete = plan.clone();
    let blocked = incomplete.proof.iter_mut().find_map(|p| match p {
        DomainProof::NoImprovement(i) => Some(i),
        DomainProof::Split(_) | DomainProof::Bound(_) | DomainProof::Ineligible(_) => None,
    }).expect("a forced, conditionally losing change");
    *blocked = 0;
    assert!(verify_causal(&query, 12, &gap, &incomplete).is_err());
    let mut forged = plan;
    forged.action_probability = tempting.into();
    assert!(verify_causal(&query, 12, &gap, &forged).is_err());
}

#[test]
fn deterministic_first_command_is_priced_against_hold_with_every_successor_covered() {
    let (mut m, horizon) = case();
    let gap = qu(1, 1_000_000);
    let hold = [Q::one(), Q::zero(), Q::one(), Q::zero(), Q::one(), Q::zero()];
    let open = Intervention { model: &m, start: 0, horizon: &horizon, first: 1, reference: Reference::Hold(&hold) };
    let plan = solve_causal(&open, 12, &gap).unwrap();
    let mut refined = solve_causal(&open, 1, &gap).unwrap();
    assert!(refined.log_terms > 1 && refined.action_probability == plan.action_probability);
    refined.log_terms = 1;
    assert!(verify_causal(&open, 1, &gap, &refined).is_err());
    assert!(plan.lower_rate.is_positive() && plan.action_probability[1] == Q::one());
    assert!(plan.action_probability[2] == Q::one() && plan.action_probability[5] == Q::one());
    let mut wrong = plan.clone();
    wrong.first = 0;
    assert!(verify_causal(&open, 12, &gap, &wrong).is_err());
    let stay = Intervention { first: 0, ..open };
    let flat = solve_causal(&stay, 12, &gap).unwrap();
    assert!(flat.lower_rate.is_zero() && flat.upper_rate.is_zero());

    // A less profitable first decision dominates once its observable
    // successor is priced. No first-step price rise is allowed merely
    // because the conditional law forecasts a good execution.
    let fixed = [Q::zero(),Q::one(),Q::zero(),Q::one(),Q::one(),Q::zero()];
    let floors = [qu(1,1_000_000_000),qu(1,1_000_000_000)];
    let rival = [qu(1,1_000_000),qu(1,1_000_000)];
    let funded = Intervention { reference: Reference::Continue {
        fixed: &fixed, paired_nats: &floors, admissible: &[true; 6],
    }, ..open };
    let idle = Intervention { reference: Reference::Continue {
        fixed: &hold, paired_nats: &rival, admissible: &[true; 6],
    }, ..stay };
    let active = solve_causal(&funded,12,&gap).unwrap();
    let initial = solve_causal(&idle,12,&gap).unwrap();
    // The better response requires both timed changes. Close their
    // windows and solve again, keeping all worlds and the original root.
    let closed = Intervention { reference: Reference::Continue {
        fixed: &fixed, paired_nats: &floors,
        admissible: &[true, true, false, true, true, false],
    }, ..funded };
    let mut limited = solve_causal(&closed,12,&gap).unwrap();
    assert!(limited.action_probability == fixed);
    assert!(limited.lower_rate.mul(&horizon.seconds) == floors[0]);
    assert!(verify_causal(&closed,12,&gap,&active).is_err());
    let denied = limited.proof.iter_mut().find_map(|d| {
        if let DomainProof::Ineligible(index) = d { Some(index) } else { None }
    }).expect("physical exclusion");
    *denied = 0;
    assert!(verify_causal(&closed,12,&gap,&limited).is_err());
    let absent = Intervention { reference: Reference::Continue {
        fixed: &fixed, paired_nats: &floors, admissible: &[true; 5],
    }, ..funded };
    assert!(solve_causal(&absent,12,&gap).is_err());
    let invalid = Intervention { reference: Reference::Continue {
        fixed: &fixed, paired_nats: &floors, admissible: &[false; 6],
    }, ..funded };
    assert!(solve_causal(&invalid,12,&gap).is_err());
    assert!(floors[0].sub(&rival[0]).is_negative());
    assert!(active.lower_rate.sub(&initial.upper_rate).is_positive());
    let change=conditional_changes(&m,0,&horizon,active.log_terms,&active.action_probability,&fixed).unwrap();
    for label in [2,3] {
        assert_eq!(change[&label].reaching_laws,1);
        assert!(change[&label].lower_nats.is_positive());
        assert!(change[&label].lower_nats.add(&floors[0])==active.lower_rate.mul(&horizon.seconds));
    }
    let same=conditional_changes(&m,0,&horizon,1,&fixed,&fixed).unwrap();
    assert!(same.values().all(|x|x.lower_nats.is_zero() && x.upper_nats.is_zero()));
    let unchanged = Intervention { reference: Reference::Continue {
        fixed: &active.action_probability, paired_nats: &floors, admissible: &[true; 6],
    }, ..open };
    let repeat = solve_causal(&unchanged,12,&gap).unwrap();
    assert!(repeat.lower_rate.mul(&horizon.seconds)==floors[0]);
    assert!(verify_causal(&unchanged,12,&gap,&active).is_err());
    let foreign = Intervention { reference: Reference::Continue {
        fixed: &hold, paired_nats: &floors, admissible: &[true; 6],
    }, ..open };
    assert!(solve_causal(&foreign,12,&gap).is_err());

    // Suppress the report. A half/half hedge in the LP exceeds either
    // deterministic policy. Neither command may condition on the law.
    m.states[3].information_class = 2;
    assert!(conditional_changes(&m,0,&horizon,12,&active.action_probability,&fixed).is_err());
    let blind = Intervention { model: &m, start: 0, horizon: &horizon, first: 1, reference: Reference::Hold(&hold) };
    assert!(verify_causal(&blind, 12, &gap, &plan).is_err());
    let worst = solve_causal(&blind, 12, &gap).unwrap();
    assert!(worst.upper_rate.is_negative());
    assert!(matches!(worst.proof.first(), Some(DomainProof::Split(_))));
    assert!(worst.action_probability[2] == worst.action_probability[4]);
    let mut missing = worst.clone();
    missing.proof.pop();
    assert!(verify_causal(&blind, 12, &gap, &missing).is_err());
    let mut lottery = worst.clone();
    lottery.action_probability[2..].fill(qu(1,2));
    assert!(verify_causal(&blind, 12, &gap, &lottery).is_err());
    let mut repeated = worst.clone();
    repeated.proof.push(worst.proof[1].clone());
    assert!(verify_causal(&blind, 12, &gap, &repeated).is_err());
    let mut corrupt = worst;
    corrupt.proof[1] = DomainProof::Bound(vec![Q::zero(), Q::zero()]);
    assert!(verify_causal(&blind, 12, &gap, &corrupt).is_err());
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
