//! Invert the recorded Kalshi stress and independently solve again with
//! the proposed restrictions. The horizon and joint laws remain scenarios.
use super::{model, qu, solve, Restriction, Q};
use exact::policy_certificate::derive_path_gains;
use proposer::growth::outer::frontier::{Query, Test};
use proposer::qmath::verdict_to_result;
use proposer::qmath::{q_div, q_gt, q_lt};

#[test]
fn adverse_joint_execution_reaches_the_sharp_boundary() {
    let (m, s, no) = model();
    let outer = solve(&m, &no, &no, 0, 12, &s).unwrap();
    let mut event = no.clone();
    event[1][1] = true;
    let q = Query {
        model: &m,
        support: &s,
        censored: &no,
        open: &no,
        hold: 0,
        terms: 12,
        policy: &[Q::zero(), Q::one()],
        event: &event,
    };
    let f = q.solve(&outer).unwrap();
    assert!(q.paired(&outer).is_err()); // unequal clocks
    q.verify(&outer, &f).unwrap();
    let row = &f.laws[0];
    let (p, w) = row.adverse.as_ref().unwrap();
    let gains = verdict_to_result(derive_path_gains(&m, 12)).unwrap();
    // At most 1/5 can lose, all other non-executions break even.
    let analytic = q_div(&gains[1][3].lower.neg().mul(&qu(1, 5)), &gains[1][1].lower).unwrap();
    assert!(*p == analytic && w.primal[3] == *p && w.primal[5] == qu(1, 5));
    assert!(q_gt(p, &qu(27, 100)) && q_lt(p, &qu(28, 100)));
    assert!(matches!(f.test(p).unwrap(), Test::Adverse { law: 0 }));
    assert!(matches!(
        f.test(&qu(81, 100)).unwrap(),
        Test::Incompatible { law: 0 }
    ));
    assert!(f.test(&Q::one().neg()).is_err());
    for (mass, wins) in [
        (p.clone(), false),
        (p.add(&qu(1, 10000)), true),
        (qu(4, 5), true),
    ] {
        let mut fixed = s.clone();
        fixed.restrictions.push(Restriction {
            law: 0,
            terms: vec![(1, 1, Q::one())],
            lower: mass.clone(),
            upper: qu(4, 5),
        });
        let independent = solve(&m, &no, &no, 0, 12, &fixed).unwrap();
        assert_eq!(independent.comparison.dominant == Some(1), wins);
        assert_eq!(f.test(&mass).unwrap() == Test::Strict, wins);
        let conditional = Query {
            support: &fixed,
            ..q
        }
        .solve(&independent)
        .unwrap();
        assert_eq!(conditional.laws[0].adverse.is_none(), wins);
    }
    let mut forged = f.clone();
    forged.laws[0].adverse.as_mut().unwrap().0 = Q::zero();
    assert!(q.verify(&outer, &forged).is_err());
    let mut forged = f.clone();
    *forged.laws[0]
        .adverse
        .as_mut()
        .unwrap()
        .1
        .dual
        .last_mut()
        .unwrap() = Q::zero();
    assert!(q.verify(&outer, &forged).is_err());
    let mut any = event.clone();
    any[1][3] = true;
    let other = Query { event: &any, ..q };
    assert!(other.verify(&outer, &f).is_err());
    let any_fill = other.solve(&outer).unwrap();
    assert!(any_fill.laws[0].adverse.as_ref().unwrap().0 == p.add(&qu(1, 5)));
    let mixed = Query {
        policy: &[qu(1, 2), qu(1, 2)],
        ..q
    }
    .solve(&outer)
    .unwrap();
    assert!(mixed.laws[0].adverse.as_ref().unwrap().0 == p.mul(&qu(1, 2)));
}

#[test]
fn interior_intervention_is_worse_than_every_settlement_vertex() {
    // Recorded balance and favorable execution. Controlled second fill
    // earns 25 cents, hold earns one dollar only in the first grade.
    // With a half-mass completion guarantee either pure settlement law
    // wins. The shared mixture can put every fill in the cheaper grade.
    let (mut m, mut s, no) = model();
    let mut bonus = m.actions[1].outcomes[1].pool_paths[0].postings[0].clone();
    let mut pay = |i: usize, j: usize, q: Q| {
        bonus.posting.amount = q.clone();
        bonus.occurrence.inputs[0] = q.clone();
        let path = &mut m.actions[i].outcomes[j];
        path.pool_paths[0].postings = vec![bonus.clone()];
        path.pool_paths[0].maintenance = vec![Q::zero(); 2];
        m.states[path.next_state].pools[0].opening_cash = m.states[0].pools[0].opening_cash.add(&q);
    };
    pay(0, 0, Q::one());
    pay(1, 3, qu(1, 4));
    for p in &mut m.actions[1].outcomes {
        p.elapsed = Q::from_u64(5);
    }
    let mut event = no.clone();
    event[1][1] = true;
    event[1][3] = true;
    let mut result = Vec::new();
    for (i, joint) in [(0, false), (1, false), (0, true)] {
        let mut v = vec![Q::zero(); 2];
        v[i] = Q::one();
        s.marginals[0] = v.clone();
        m.laws[0].probabilities = vec![
            v.clone(),
            vec![v[0].clone(), Q::zero(), v[1].clone(), Q::zero()],
        ];
        if joint {
            s.mixtures.insert(0, vec![vec![Q::zero(), Q::one()]]);
        }
        let outer = solve(&m, &no, &no, 0, 12, &s).unwrap();
        let q = Query {
            model: &m,
            support: &s,
            censored: &no,
            open: &no,
            hold: 0,
            terms: 12,
            policy: &[Q::zero(), Q::one()],
            event: &event,
        };
        let at = q.paired_at(&outer, &qu(1, 2)).unwrap();
        let (_, upper) = q.ceilings_at(&outer, &at).unwrap();
        assert!(at.positive_lower.is_positive());
        if joint {
            assert!(upper.is_negative());
            assert!(at.relative[0].primal[6..8] == [qu(1, 2), qu(1, 2)]);
            let mut forged = at.clone();
            forged.relative[0].primal[6] = Q::one();
            assert!(q.verify_at(&outer, &qu(1, 2), &forged).is_err());
            let cuts = q.paired(&outer).unwrap();
            q.verify_paired(&outer, &cuts).unwrap();
            assert!(matches!(
                cuts.test(&qu(1, 2)).unwrap(),
                Test::Adverse { .. }
            ));
        }
        result.push(at.relative_lower.is_positive());
    }
    assert_eq!(result, [true, true, false]);
}

#[test]
fn shared_law_contrast_can_win_when_uniform_extremes_cross() {
    let (mut m, mut s, no) = model();
    // Controlled hold earns $3 on grade zero, unchanged otherwise. The
    // candidate receives the recorded net win on that grade. Force no
    // adverse fill via one scenario restriction per law, not an observation.
    let mut bonus = m.actions[1].outcomes[1].pool_paths[0].postings[0].clone();
    bonus.posting.amount = Q::from_u64(3);
    bonus.occurrence.inputs[0] = Q::from_u64(3);
    let path = &mut m.actions[0].outcomes[0];
    path.pool_paths[0].postings.push(bonus);
    path.pool_paths[0].maintenance.push(Q::zero());
    m.states[path.next_state].pools[0].opening_cash =
        m.states[0].pools[0].opening_cash.add(&Q::from_u64(3));
    for path in &mut m.actions[1].outcomes {
        path.elapsed = Q::from_u64(5);
    }
    let mut second = m.laws[0].clone();
    second.law_id = 1;
    second.probabilities[0].reverse();
    second.probabilities[1].swap(1, 2);
    s.marginals.push(second.probabilities[0].clone());
    m.laws.push(second);
    for law in 0..2 {
        s.restrictions.push(Restriction {
            law,
            terms: vec![(1, 0, Q::one()), (1, 3, Q::one())],
            lower: Q::zero(),
            upper: Q::zero(),
        });
    }
    let outer = solve(&m, &no, &no, 0, 12, &s).unwrap();
    assert!(outer.comparison.dominant.is_none());
    let mut event = no.clone();
    event[1][1] = true;
    let q = Query {
        model: &m,
        support: &s,
        censored: &no,
        open: &no,
        hold: 0,
        terms: 12,
        policy: &[Q::zero(), Q::one()],
        event: &event,
    };
    let both = q.paired(&outer).unwrap();
    q.verify_paired(&outer, &both).unwrap();
    assert!(both.test(&Q::zero()).unwrap() == Test::Strict);
    let mass = qu(1, 5);
    let at = q.paired_at(&outer, &mass).unwrap();
    q.verify_at(&outer, &mass, &at).unwrap();
    let gains = verdict_to_result(derive_path_gains(&m, 12)).unwrap();
    let (top, paired_top) = q.ceilings_at(&outer, &at).unwrap();
    assert!(top == gains[1][1].upper.mul(&qu(1, 25)));
    assert!(paired_top == gains[1][1].upper.sub(&gains[0][0].lower).mul(&qu(1, 25)));
    let mut forged_upper = at.clone();
    forged_upper.positive[0].primal[0] = Q::zero();
    assert!(q.ceilings_at(&outer, &forged_upper).is_err());
    let g = &gains[1][1].lower;
    let h = &gains[0][0].upper;
    assert!(
        at.positive_lower == g.mul(&qu(1, 25)) && at.relative_lower == g.sub(h).mul(&qu(1, 25))
    );
    assert!(q.paired_at(&outer, &qu(21, 100)).is_err());
    assert!(q.verify_at(&outer, &Q::zero(), &at).is_err());
    let mut forged = at.clone();
    forged.relative = at.positive.clone();
    assert!(q.verify_at(&outer, &mass, &forged).is_err());
    forged = at.clone();
    forged.relative.pop();
    assert!(q.verify_at(&outer, &mass, &forged).is_err());
    let draw = Query {
        policy: &[qu(1, 2), qu(1, 2)],
        ..q
    };
    assert!(
        draw.paired_at(&outer, &Q::zero()).unwrap().relative_lower
            == at.relative_lower.mul(&qu(1, 2))
    );
    let mut delayed = no.clone();
    delayed[0][0] = true;
    let marked = solve(&m, &delayed, &no, 0, 12, &s).unwrap();
    assert!(Query {
        censored: &delayed,
        ..q
    }
    .paired_at(&marked, &mass)
    .is_err());
}

#[test]
fn only_the_maximum_face_can_remove_a_possible_unbounded_delay() {
    let (m, s, no) = model();
    let mut censored = no.clone();
    censored[1][0] = true;
    let mut event = no.clone();
    event[1][1] = true;
    let q = Query {
        model: &m,
        support: &s,
        censored: &censored,
        open: &no,
        hold: 0,
        terms: 10,
        policy: &[Q::zero(), Q::one()],
        event: &event,
    };
    let outer = solve(&m, &censored, &no, 0, 10, &s).unwrap();
    let f = q.solve(&outer).unwrap();
    assert!(matches!(
        f.test(&qu(79999, 100000)).unwrap(),
        Test::UnboundedClock { law: 0 }
    ));
    assert!(f.test(&qu(4, 5)).unwrap() == Test::Strict);
    let stale = Query { censored: &no, ..q };
    assert!(stale.verify(&outer, &f).is_err());
    let opened = solve(&m, &no, &censored, 0, 10, &s).unwrap();
    assert!(Query {
        open: &censored,
        ..stale
    }
    .solve(&opened)
    .is_err());
    let empty = Query { event: &no, ..q }.solve(&outer).unwrap();
    assert!(matches!(
        empty.test(&qu(1, 100)).unwrap(),
        Test::Incompatible { law: 0 }
    ));
    let mut losing = event.clone();
    losing[1][1] = false;
    losing[1][3] = true;
    let only_bad = Query {
        event: &losing,
        ..q
    }
    .solve(&outer)
    .unwrap();
    assert!(only_bad.laws[0].adverse.as_ref().unwrap().0 == qu(1, 5));
}
