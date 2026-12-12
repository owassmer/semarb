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
fn native_release_separates_clock_uncertainty_from_compounding() {
    use proposer::growth::{solve_release, verify_release};
    let mut high = state(2);
    high.pools[0].opening_cash = q(2, 1);
    let mut low = state(3);
    low.pools[0].opening_cash = q(3, 4);
    let choices = |id, win, lose| PolicyAction {
        from_state: 0,
        decision_id: id,
        outcomes: vec![
            outcome(1, q(win, 1), vec![Q::one()]),
            outcome(2, q(lose, 1), vec![q(1, 4).neg()]),
            outcome(0, Q::one(), vec![]),
        ],
    };
    let up = vec![Q::one(), Q::zero(), Q::zero()];
    let down = vec![Q::zero(), Q::one(), Q::zero()];
    let mut model = PolicyModel {
        coordinates: PolicyCoordinates::NativeBalances,
        states: vec![state(1), high, low],
        actions: vec![
            choices(1, 1, 3),
            choices(2, 4, 2),
            PolicyAction {
                from_state: 0,
                decision_id: 3,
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
    let gap = q(1, 10000);
    // A deterministic modest winner still exists even though neither
    // member of the best mixture is profitable on its own.
    let mut choices = model.clone();
    choices.actions.push(PolicyAction {
        from_state: 0,
        decision_id: 4,
        outcomes: vec![outcome(1, q(100, 1), vec![Q::one()])],
    });
    for law in &mut choices.laws {
        law.probabilities.push(vec![Q::one()]);
    }
    let mut censored = vec![vec![false; 3], vec![false; 3], vec![false], vec![false]];
    let closed = censored.clone();
    let pure = proposer::growth::compare_pure(&choices, &censored, &closed, 2, 6).unwrap();
    assert_eq!(pure.best, Some(3));
    assert_eq!(pure.dominant, Some(3));
    let mixed = solve_release(&choices, 6, &gap).unwrap();
    assert!(mixed.action_probability[3].is_zero());
    assert!(mixed
        .lower
        .sub(&pure.rates[3].as_ref().unwrap().1)
        .is_positive());
    censored[3][0] = true;
    assert_eq!(
        proposer::growth::compare_pure(&choices, &censored, &closed, 2, 6)
            .unwrap()
            .best,
        None
    );
    assert!(
        proposer::growth::compare_pure(&choices, &closed, &censored, 2, 6)
            .unwrap()
            .rates[3]
            .is_none()
    );
    assert!(proposer::growth::compare_pure(&choices, &closed, &censored, 3, 6).is_err());
    let mut solution = solve_release(&model, 6, &gap).unwrap();
    verify_release(&model, &solution, &gap).unwrap();
    assert!(solution.lower.sub(&q(57, 1000)).is_positive());
    assert!(solution.upper.sub(&q(14, 100)).is_negative());
    assert!(solution.action_probability[0].sub(&q(1, 2)).is_negative());
    assert!(solution.action_probability[2].is_zero());
    use proposer::growth::{solve_recovery, verify_recovery};
    let mut mask = vec![
        vec![false, false, true],
        vec![false, false, true],
        vec![true],
    ];
    let mut r = solve_recovery(&model, &mask, 6, &gap).unwrap();
    assert!(r.lower == solution.lower && r.upper == solution.upper);
    assert_eq!(r.bounded_actions, vec![0, 1]);
    verify_recovery(&model, &mask, &r, &gap).unwrap();
    r.lower = Q::one();
    assert!(verify_recovery(&model, &mask, &r, &gap).is_err());
    mask[0][0] = true;
    let r = solve_recovery(&model, &mask, 6, &gap).unwrap();
    assert!(r.lower.is_zero() && r.upper.is_zero());
    assert_eq!(r.bounded_actions, vec![1]);
    mask[1][1] = true;
    assert!(verify_recovery(&model, &mask, &r, &gap).is_err());
    let r = solve_recovery(&model, &mask, 6, &gap).unwrap();
    assert!(r.bounded.is_none() && r.lower.is_zero() && r.upper.is_zero());
    assert!(r.pure[0].1.is_negative());
    solution.upper_weights.swap(0, 1);
    assert!(verify_release(&model, &solution, &gap).is_err());
    solution.upper_weights.swap(0, 1);
    solution.action_probability = vec![Q::one(), Q::zero(), Q::zero()];
    assert!(verify_release(&model, &solution, &gap).is_err());
    model.actions[1].outcomes[2] = outcome(0, Q::one(), vec![q(2, 1).neg(), q(2, 1)]);
    assert!(matches!(
        solve_recovery(&model, &mask, 6, &gap),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PoolShortfall,
            ..
        })
    ));
    assert!(matches!(
        solve_release(&model, 6, &gap),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PoolShortfall,
            ..
        })
    ));
}

#[test]
fn comparing_only_vertex_rates_misses_an_interior_reversal() {
    use proposer::growth::compare_pure;
    // r_A > r_H at each vertex: (2,1) and (10,9) in units of log 2.
    // But A is slow in the low-rate world, H slow in the high-rate
    // world: even 50/50 has r_A=30/11 < 91/11=r_H.
    let mut states = vec![state(0)];
    let mut path = |units: u32, elapsed: u64| {
        let mut s = state(u64::try_from(states.len()).unwrap());
        let mut cash = Q::one();
        for _ in 0..units {
            cash = cash.add(&cash);
        }
        s.pools[0].opening_cash = cash.clone();
        states.push(s);
        outcome(states.len() - 1, q(elapsed, 1), vec![cash.sub(&Q::one())])
    };
    let hold = PolicyAction {
        from_state: 0,
        decision_id: 0,
        outcomes: vec![path(1, 1), path(90, 10)],
    };
    let action = PolicyAction {
        from_state: 0,
        decision_id: 1,
        outcomes: vec![path(20, 10), path(10, 1)],
    };
    let mut model = PolicyModel {
        coordinates: PolicyCoordinates::NativeBalances,
        states,
        actions: vec![hold, action],
        laws: vec![
            PolicyLaw {
                law_id: 1,
                probabilities: vec![vec![Q::one(), Q::zero()]; 2],
            },
            PolicyLaw {
                law_id: 2,
                probabilities: vec![vec![Q::zero(), Q::one()]; 2],
            },
        ],
    };
    let m = vec![vec![false; 2]; 2];
    let r = compare_pure(&model, &m, &m, 0, 6).unwrap();
    assert_eq!(r.best, Some(1));
    assert_eq!(r.dominant, None);
    assert!(r.hold_upper.sub(&r.hold_uniform_upper).is_negative());
    model.actions[1].outcomes[0].elapsed = Q::one();
    assert_eq!(
        compare_pure(&model, &m, &m, 0, 6).unwrap().dominant,
        Some(1)
    );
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
