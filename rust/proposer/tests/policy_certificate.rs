use exact::amount::ScalarExpr;
use exact::certificate::{Verdict, WitnessKind};
use exact::conservation::{Occurrence, PostingTerm, TermPosting};
use exact::num::Q;
use exact::policy_certificate::{
    check_policy_certificate, InputScaling, PolicyAction, PolicyClock, PolicyCoordinates,
    PolicyLaw, PolicyModel, PolicyOutcome, PolicyPool, PolicyPoolPath, PolicyPosting, PolicyState,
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
        clock: PolicyClock {
            earliest: elapsed.clone(),
            latest: exact::opt::Opt::Some { value: elapsed },
        },
        pool_paths: vec![PolicyPoolPath {
            postings,
            maintenance,
        }],
    }
}

fn point_law(law_id: u64, probability: Vec<Q>, occupation: Vec<Q>) -> PolicyLaw {
    PolicyLaw {
        law_id,
        domain: match exact::policy_domain::point_domain(&probability, &occupation) {
            exact::opt::Opt::Some { value } => value,
            exact::opt::Opt::None => panic!("aligned control moments"),
        },
    }
}

fn deterministic_law(durations: Vec<Q>) -> PolicyLaw {
    point_law(1, vec![Q::one(); durations.len()], durations)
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
        laws: vec![deterministic_law(vec![q(2, 1)])],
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
        laws: vec![deterministic_law(vec![Q::one(), q(2, 1)])],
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
        laws: vec![deterministic_law(vec![Q::one(), Q::one()])],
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
fn proposer_optimizes_one_common_policy_under_opposing_whole_laws() {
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
            point_law(
                1,
                vec![Q::one(), Q::zero(), Q::zero(), Q::one()],
                vec![Q::one(), Q::zero(), Q::zero(), Q::one()],
            ),
            point_law(
                2,
                vec![Q::zero(), Q::one(), Q::one(), Q::zero()],
                vec![Q::zero(), Q::one(), Q::one(), Q::zero()],
            ),
        ],
    };
    let solution = solve_certified_policy(&model, 8, &q(2, 1))
        .expect("a valid common policy can have a wide robust bracket");
    assert!(solution.checked.lower_rate.is_negative());
    assert!(solution
        .checked
        .lower_rate
        .sub(&q(1, 1_000_000).neg())
        .is_positive());
    assert!(solution.witness.action_probability == vec![q(1, 2), q(1, 2)]);
    assert!(solution.witness.occupancy[0] == solution.witness.occupancy[1]);
    let mut reordered = model.clone();
    reordered.laws.reverse();
    let reordered_solution = solve_certified_policy(&reordered, 8, &q(2, 1))
        .expect("law order cannot select an economically worse policy");
    assert!(reordered_solution.witness.action_probability == solution.witness.action_probability);
    assert!(reordered_solution.checked.lower_rate == solution.checked.lower_rate);
    assert!(matches!(
        solve_certified_policy(&model, 8, &q(1, 1_000_000)),
        Err(ProposerError::Refuted {
            kind: WitnessKind::PolicyGrowthGap,
            ..
        })
    ));
}

#[test]
fn source_bounded_clock_and_joint_occupation_have_their_full_robust_rate() {
    let mut path = outcome(0, Q::one(), vec![Q::one()]);
    path.clock.latest = exact::opt::Opt::Some { value: q(3, 1) };
    let domain = match exact::policy_domain::unrestricted_domain(&[path.clock.clone()], &[1]) {
        exact::opt::Opt::Some { value } => value,
        exact::opt::Opt::None => panic!("complete structural clock row"),
    };
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1)],
        actions: vec![PolicyAction {
            from_state: 0,
            decision_id: 1,
            outcomes: vec![path],
        }],
        laws: vec![PolicyLaw { law_id: 1, domain }],
    };
    let solution =
        solve_certified_policy(&model, 8, &q(1, 100_000)).expect("all means from one to three");
    assert!(solution.checked.lower_rate.sub(&q(23, 100)).is_positive());
    assert!(q(24, 100).sub(&solution.checked.upper_rate).is_positive());
    assert!(matches!(
        check_policy_certificate(&model, &solution.witness, 8),
        Verdict::Established { .. }
    ));
    let mut forged = solution.witness;
    forged.lower_rate = q(1, 2);
    forged.maximum_gap = Q::one();
    assert!(
        !matches!(
            check_policy_certificate(&model, &forged, 8),
            Verdict::Established { .. }
        ),
        "one favorable timing member cannot replace the full joint moment region"
    );
}

#[test]
fn an_unbounded_clock_never_acquires_a_positive_guaranteed_growth_rate() {
    let mut path = outcome(0, Q::one(), vec![Q::one()]);
    path.clock.latest = exact::opt::Opt::None;
    let domain = match exact::policy_domain::unrestricted_domain(&[path.clock.clone()], &[1]) {
        exact::opt::Opt::Some { value } => value,
        exact::opt::Opt::None => panic!("complete unbounded structural clock"),
    };
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1)],
        actions: vec![PolicyAction {
            from_state: 0,
            decision_id: 1,
            outcomes: vec![path],
        }],
        laws: vec![PolicyLaw { law_id: 1, domain }],
    };
    let gap = q(1, 100_000);
    let solution = solve_certified_policy(&model, 8, &gap)
        .expect("finite adverse witnesses approach the zero infimum");
    assert!(solution.checked.lower_rate.is_zero());
    assert!(!solution.checked.upper_rate.sub(&gap).is_positive());
    assert!(matches!(
        model.actions[0].outcomes[0].clock.latest,
        exact::opt::Opt::None
    ));
}
