use exact::amount::ScalarExpr;
use exact::certificate::{RejectReason, Verdict, WitnessKind, WitnessLoc};
use exact::conservation::{Occurrence, PostingTerm, TermPosting};
use exact::logarithm::{log_interval, LogInterval};
use exact::num::{PosMag, Sign, Q};
use exact::opt::Opt;
use exact::policy_certificate::{
    check_policy_certificate, derive_policy_gains, derive_policy_moments, InputScaling,
    PolicyAction, PolicyClock, PolicyCoordinates, PolicyLaw, PolicyModel, PolicyOutcome,
    PolicyPool, PolicyPoolPath, PolicyPosting, PolicyState, PolicyWitness,
};

fn q(n: u64, d: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        n,
        PosMag::from_u64(d).expect("positive denominator"),
    )
}

fn interval(value: &Q) -> LogInterval {
    match log_interval(value, 12) {
        Opt::Some { value } => value,
        Opt::None => panic!("positive wealth"),
    }
}

fn posting(id: u64, amount: Q) -> PolicyPosting {
    PolicyPosting {
        term_input_scaling: vec![InputScaling::Capital],
        occurrence: Occurrence {
            id,
            inputs: vec![amount.clone()],
        },
        term: PostingTerm {
            id: 100 + id,
            input_count: 1,
            expression: ScalarExpr::Input { name: 0 },
        },
        posting: TermPosting {
            occurrence_id: id,
            term_id: 100 + id,
            amount,
        },
    }
}

fn state(information_class: u64) -> PolicyState {
    PolicyState {
        information_class,
        pools: vec![PolicyPool {
            pool_id: 11,
            unit_id: 7,
            opening_cash: Q::one(),
            numeraire_rate: Q::one(),
        }],
    }
}

fn outcome(next_state: usize, duration: Q, amounts: Vec<Q>) -> PolicyOutcome {
    let mut postings = Vec::new();
    let mut maintenance = vec![Q::zero()];
    for (i, amount) in amounts.into_iter().enumerate() {
        postings.push(posting(u64::try_from(i).expect("small control"), amount));
        maintenance.push(Q::zero());
    }
    PolicyOutcome {
        next_state,
        clock: PolicyClock {
            earliest: duration.clone(),
            latest: Opt::Some { value: duration },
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
            Opt::Some { value } => value,
            Opt::None => panic!("aligned control moments"),
        },
    }
}

fn region_witness(model: &PolicyModel, witness: &mut PolicyWitness) {
    witness.law_lifts = model
        .laws
        .iter()
        .map(|law| law.domain.rhs.clone())
        .collect();
    let gains = match derive_policy_gains(model, 12) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted { .. } | Verdict::Rejected { .. } => {
            panic!("valid economic paths before adversarial perturbation")
        }
    };
    witness.lower_domain_duals = model
        .laws
        .iter()
        .enumerate()
        .map(|(law, _)| {
            (0..model.states.len())
                .map(|state| {
                    match exact::policy_domain::lower_objective(
                        model,
                        &gains,
                        &witness.action_probability,
                        &witness.lower_bias[law],
                        &witness.lower_rate,
                        law,
                        state,
                    ) {
                        Verdict::Established { checked } => checked,
                        Verdict::Refuted { .. } | Verdict::Rejected { .. } => {
                            panic!("point region objective")
                        }
                    }
                })
                .collect()
        })
        .collect();
}

fn one_state() -> (PolicyModel, PolicyWitness) {
    // One dollar, a one-dollar gross payoff, a 10-cent fee, and two units of elapsed time.
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1)],
        actions: vec![PolicyAction {
            from_state: 0,
            decision_id: 1,
            outcomes: vec![outcome(0, q(2, 1), vec![q(1, 1), q(1, 10).neg()])],
        }],
        laws: vec![point_law(1, vec![Q::one()], vec![q(2, 1)])],
    };
    let log = interval(&q(19, 10));
    let lower = log.lower.mul(&q(1, 2));
    let upper = log.upper.mul(&q(1, 2));
    let mut witness = PolicyWitness {
        action_probability: vec![Q::one()],
        law_lifts: Vec::new(),
        lower_domain_duals: Vec::new(),
        occupancy: vec![vec![q(1, 2)]],
        lower_bias: vec![vec![Q::zero()]],
        upper_law: 0,
        upper_bias: vec![Q::zero()],
        maximum_gap: upper.sub(&lower),
        lower_rate: lower,
        upper_rate: upper,
    };
    region_witness(&model, &mut witness);
    (model, witness)
}

#[test]
fn after_cost_gain_is_derived_and_time_normalized() {
    let (model, witness) = one_state();
    let checked = match check_policy_certificate(&model, &witness, 12) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted { .. } | Verdict::Rejected { .. } => panic!("feasible economic control"),
    };
    assert!(checked.lower_rate == witness.lower_rate);
    assert!(checked.stationary_gain_lower == vec![witness.lower_rate]);
    let moments = match derive_policy_moments(&model, &witness.law_lifts, 12) {
        Verdict::Established { checked } => checked,
        Verdict::Refuted { .. } | Verdict::Rejected { .. } => panic!("derived moments"),
    };
    assert!(moments[0][0].gain_lower == interval(&q(19, 10)).lower);
    assert!(moments[0][0].duration == q(2, 1));
    assert!(moments[0][0].gain_upper != interval(&q(2, 1)).upper);
}

#[test]
fn the_same_term_cannot_apply_to_the_same_occurrence_twice_in_one_pool() {
    let (mut model, mut witness) = one_state();
    let path = &mut model.actions[0].outcomes[0].pool_paths[0];
    path.postings.push(path.postings[0].clone());
    path.maintenance.push(Q::zero());

    // A witness computed from the inflated cash is internally consistent. Identity
    // admission must reject it before the extra receipt becomes an economic gain.
    let inflated = interval(&q(29, 10));
    witness.lower_rate = inflated.lower.mul(&q(1, 2));
    witness.upper_rate = inflated.upper.mul(&q(1, 2));
    witness.maximum_gap = witness.upper_rate.sub(&witness.lower_rate);
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Rejected {
            reason: RejectReason::DuplicatePosting
        }
    ));
}

#[test]
fn distinct_terms_may_apply_to_one_occurrence() {
    let (mut model, witness) = one_state();
    let path = &mut model.actions[0].outcomes[0].pool_paths[0];
    let occurrence = Occurrence {
        id: 7,
        inputs: vec![Q::one(), q(1, 10).neg()],
    };
    for (index, entry) in path.postings.iter_mut().enumerate() {
        entry.occurrence = occurrence.clone();
        entry.posting.occurrence_id = occurrence.id;
        entry.term.input_count = 2;
        entry.term.expression = ScalarExpr::Input { name: index };
        entry.term_input_scaling = vec![InputScaling::Capital; 2];
    }
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Established { .. }
    ));
}

#[test]
fn one_term_identifier_cannot_change_expression_between_alternative_outcomes() {
    let (mut model, _) = one_state();
    let mut alternative = model.actions[0].outcomes[0].clone();
    let receipt = &mut alternative.pool_paths[0].postings[0];
    receipt.term.expression = ScalarExpr::Mul {
        a: Box::new(ScalarExpr::Const { value: q(2, 1) }),
        b: Box::new(ScalarExpr::Input { name: 0 }),
    };
    receipt.posting.amount = q(2, 1);
    model.actions[0].outcomes.push(alternative);
    model.laws[0] = point_law(1, vec![Q::one(), Q::zero()], vec![q(2, 1), Q::zero()]);
    assert!(matches!(
        derive_policy_gains(&model, 12),
        Verdict::Rejected {
            reason: RejectReason::PolicyTermConflict
        }
    ));
}

#[test]
fn one_occurrence_has_one_input_vector_across_its_joint_outcome_pools() {
    let (mut model, _) = one_state();
    model.states[0].pools.push(PolicyPool {
        pool_id: 12,
        unit_id: 7,
        opening_cash: Q::one(),
        numeraire_rate: Q::one(),
    });
    let mut other_receipt = posting(0, q(9, 10));
    other_receipt.term.id = 777;
    other_receipt.posting.term_id = 777;
    model.actions[0].outcomes[0]
        .pool_paths
        .push(PolicyPoolPath {
            postings: vec![other_receipt],
            maintenance: vec![Q::zero(), Q::zero()],
        });
    // Both pools finish at 1.9, so allocation and aggregate value are consistent.
    // Their embedded occurrences nevertheless give cause 0 two different inputs.
    assert!(matches!(
        derive_policy_gains(&model, 12),
        Verdict::Rejected {
            reason: RejectReason::PolicyOccurrenceConflict
        }
    ));
}

#[test]
fn mutually_exclusive_outcomes_may_instantiate_the_same_occurrence_differently() {
    let (mut model, mut witness) = one_state();
    let mut alternative = model.actions[0].outcomes[0].clone();
    let receipt = &mut alternative.pool_paths[0].postings[0];
    receipt.occurrence.inputs[0] = q(2, 1);
    receipt.posting.amount = q(2, 1);
    model.actions[0].outcomes.push(alternative);
    model.laws[0] = point_law(1, vec![q(1, 2), q(1, 2)], vec![Q::one(), Q::one()]);
    let first = interval(&q(19, 10));
    let second = interval(&q(29, 10));
    witness.lower_rate = first.lower.add(&second.lower).mul(&q(1, 4));
    witness.upper_rate = first.upper.add(&second.upper).mul(&q(1, 4));
    witness.maximum_gap = witness.upper_rate.sub(&witness.lower_rate);
    region_witness(&model, &mut witness);
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Established { .. }
    ));
}

#[test]
fn a_fixed_native_fee_cannot_be_compounded_as_a_proportional_fee() {
    let (mut model, witness) = one_state();
    let fee = &mut model.actions[0].outcomes[0].pool_paths[0].postings[1];
    // The governing term says ten cents per occurrence, independent of traded capital.
    fee.occurrence.inputs.clear();
    fee.term.input_count = 0;
    fee.term.expression = ScalarExpr::Const {
        value: q(1, 10).neg(),
    };
    fee.term_input_scaling.clear();
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Rejected {
            reason: RejectReason::PolicyScalingUnestablished
        }
    ));

    // A 10% charge on a capital-proportional quantity really does scale with capital.
    let fee = &mut model.actions[0].outcomes[0].pool_paths[0].postings[1];
    fee.occurrence.inputs.push(Q::one());
    fee.term.input_count = 1;
    fee.term_input_scaling.push(InputScaling::Capital);
    fee.term.expression = ScalarExpr::Mul {
        a: Box::new(ScalarExpr::Const {
            value: q(1, 10).neg(),
        }),
        b: Box::new(ScalarExpr::Input { name: 0 }),
    };
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Established { .. }
    ));
}

#[test]
fn native_balance_states_preserve_fixed_fees_without_inventing_repeated_growth() {
    let mut next = state(2);
    next.pools[0].opening_cash = q(9, 10);
    let mut debit = posting(1, q(1, 10).neg());
    debit.occurrence.inputs.clear();
    debit.term.input_count = 0;
    debit.term.expression = ScalarExpr::Const {
        value: q(1, 10).neg(),
    };
    debit.term_input_scaling.clear();
    let mut model = PolicyModel {
        coordinates: PolicyCoordinates::NativeBalances,
        states: vec![state(1), next],
        actions: vec![
            PolicyAction {
                from_state: 0,
                decision_id: 1,
                outcomes: vec![PolicyOutcome {
                    next_state: 1,
                    clock: PolicyClock {
                        earliest: Q::one(),
                        latest: Opt::Some { value: Q::one() },
                    },
                    pool_paths: vec![PolicyPoolPath {
                        postings: vec![debit],
                        maintenance: vec![Q::zero(), Q::zero()],
                    }],
                }],
            },
            PolicyAction {
                from_state: 1,
                decision_id: 2,
                outcomes: vec![outcome(1, Q::one(), vec![])],
            },
        ],
        laws: vec![point_law(
            1,
            vec![Q::one(), Q::one()],
            vec![Q::one(), Q::one()],
        )],
    };
    let debit_log = interval(&q(9, 10));
    let mut witness = PolicyWitness {
        action_probability: vec![Q::one(), Q::one()],
        law_lifts: Vec::new(),
        lower_domain_duals: Vec::new(),
        occupancy: vec![vec![Q::zero(), Q::one()]],
        lower_bias: vec![vec![debit_log.lower, Q::zero()]],
        upper_law: 0,
        upper_bias: vec![debit_log.upper, Q::zero()],
        lower_rate: Q::zero(),
        upper_rate: Q::zero(),
        maximum_gap: Q::zero(),
    };
    region_witness(&model, &mut witness);
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Established { .. }
    ));
    model.states[1].pools[0].opening_cash = Q::one();
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicySuccessorAllocation,
            ..
        }
    ));
}

#[test]
fn fixed_cash_rounding_is_not_an_exact_normalized_template() {
    use exact::amount::Rounding;
    use exact::num::PosQ;
    use exact::policy_certificate::expression_scaling;
    let rounded = ScalarExpr::Round {
        mode: Rounding::Up,
        quantum: PosQ::of(
            PosMag::one(),
            PosMag::from_u64(100).expect("positive quantum"),
        ),
        a: Box::new(ScalarExpr::Input { name: 0 }),
    };
    assert!(matches!(
        expression_scaling(&rounded, &[InputScaling::Capital]),
        Opt::None
    ));
}

#[test]
fn reported_cash_cannot_replace_published_term_evaluation() {
    let (mut model, witness) = one_state();
    model.actions[0].outcomes[0].pool_paths[0].postings[1]
        .posting
        .amount = Q::zero();
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PostingTermMismatch,
            loc: WitnessLoc::PolicyPath {
                action: 0,
                outcome: 0,
                pool: 0,
                prefix: 1
            },
            ..
        }
    ));
}

#[test]
fn probabilities_and_durations_are_checked_before_admission() {
    let (mut model, mut witness) = one_state();
    model.laws[0] = point_law(1, vec![q(2, 1)], vec![q(4, 1)]);
    witness.law_lifts[0] = model.laws[0].domain.rhs.clone();
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicyProbabilityMass,
            ..
        }
    ));
    model.laws[0] = point_law(1, vec![Q::one()], vec![q(2, 1)]);
    model.laws[0].domain.probability.coefficients[0].value = Q::one().neg();
    witness.law_lifts[0] = model.laws[0].domain.rhs.clone();
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicyProbabilityNegative,
            ..
        }
    ));
    model.laws[0] = point_law(1, vec![Q::one()], vec![Q::zero()]);
    witness.law_lifts[0] = model.laws[0].domain.rhs.clone();
    model.actions[0].outcomes[0].clock = PolicyClock {
        earliest: Q::zero(),
        latest: Opt::Some { value: Q::zero() },
    };
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Rejected {
            reason: RejectReason::PolicyDurationNonPositive
        }
    ));
}

#[test]
fn zero_probability_does_not_remove_an_intermediate_margin_call() {
    let (mut model, witness) = one_state();
    model.actions[0]
        .outcomes
        .push(outcome(0, Q::one(), vec![q(2, 1).neg(), q(3, 1)]));
    model.laws[0] = point_law(1, vec![Q::one(), Q::zero()], vec![q(2, 1), Q::zero()]);
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PoolShortfall,
            loc: WitnessLoc::PolicyPath {
                action: 0,
                outcome: 1,
                pool: 0,
                prefix: 1
            },
            ..
        }
    ));
}

#[test]
fn a_successor_must_have_the_actual_normalized_pool_allocation() {
    let (mut model, witness) = one_state();
    model.states[0].pools[0].opening_cash = q(1, 2);
    model.states[0].pools.push(PolicyPool {
        pool_id: 12,
        unit_id: 7,
        opening_cash: q(1, 2),
        numeraire_rate: Q::one(),
    });
    model.actions[0].outcomes[0].pool_paths = vec![
        PolicyPoolPath {
            postings: vec![posting(1, q(1, 4))],
            maintenance: vec![Q::zero(), Q::zero()],
        },
        PolicyPoolPath {
            postings: vec![posting(2, q(1, 4).neg())],
            maintenance: vec![Q::zero(), Q::zero()],
        },
    ];
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicySuccessorAllocation,
            ..
        }
    ));
}

#[test]
fn two_state_flow_and_elapsed_time_give_a_policy_bracket() {
    let log = interval(&q(2, 1));
    let lower = log.lower.mul(&q(1, 3));
    let upper = log.upper.mul(&q(1, 3));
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
        laws: vec![point_law(
            1,
            vec![Q::one(), Q::one()],
            vec![Q::one(), q(2, 1)],
        )],
    };
    let mut witness = PolicyWitness {
        action_probability: vec![Q::one(), Q::one()],
        law_lifts: Vec::new(),
        lower_domain_duals: Vec::new(),
        occupancy: vec![vec![q(1, 3), q(1, 3)]],
        lower_bias: vec![vec![Q::zero(), lower.mul(&q(2, 1)).neg()]],
        upper_law: 0,
        upper_bias: vec![Q::zero(), upper.mul(&q(2, 1)).neg()],
        maximum_gap: upper.sub(&lower),
        lower_rate: lower,
        upper_rate: upper,
    };
    region_witness(&model, &mut witness);
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Established { .. }
    ));
    let mut wrong_time = witness.clone();
    wrong_time.occupancy[0][0] = Q::one();
    assert!(matches!(
        check_policy_certificate(&model, &wrong_time, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicyTimeNormalization,
            ..
        }
    ));
    let mut wrong_flow = witness.clone();
    wrong_flow.occupancy[0] = vec![Q::one(), Q::zero()];
    assert!(matches!(
        check_policy_certificate(&model, &wrong_flow, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicyStationarity,
            ..
        }
    ));
}

#[test]
fn a_profitable_unreachable_recurrent_class_cannot_supply_the_lower_rate() {
    let good = interval(&q(3, 2));
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1), state(2)],
        actions: vec![
            PolicyAction {
                from_state: 0,
                decision_id: 1,
                outcomes: vec![outcome(0, Q::one(), vec![q(1, 2)])],
            },
            PolicyAction {
                from_state: 1,
                decision_id: 1,
                outcomes: vec![outcome(1, Q::one(), vec![q(1, 2).neg()])],
            },
        ],
        laws: vec![point_law(
            1,
            vec![Q::one(), Q::one()],
            vec![Q::one(), Q::one()],
        )],
    };
    let mut witness = PolicyWitness {
        action_probability: vec![Q::one(), Q::one()],
        law_lifts: Vec::new(),
        lower_domain_duals: Vec::new(),
        occupancy: vec![vec![Q::one(), Q::zero()]],
        lower_bias: vec![vec![Q::zero(), Q::zero()]],
        upper_law: 0,
        upper_bias: vec![Q::zero(), Q::zero()],
        maximum_gap: good.upper.sub(&good.lower),
        lower_rate: good.lower,
        upper_rate: good.upper,
    };
    region_witness(&model, &mut witness);
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicyBellmanLower,
            loc: WitnessLoc::Pair {
                primary: 0,
                secondary: 1
            },
            ..
        }
    ));
}

#[test]
fn a_single_policy_cannot_switch_to_the_best_act_in_each_hidden_law() {
    let log_good = interval(&q(2, 1));
    let log_bad = interval(&q(1, 2));
    let action = |decision_id| PolicyAction {
        from_state: 0,
        decision_id,
        outcomes: vec![
            outcome(0, Q::one(), vec![Q::one()]),
            outcome(0, Q::one(), vec![q(1, 2).neg()]),
        ],
    };
    let model = PolicyModel {
        coordinates: PolicyCoordinates::CapitalNormalized,
        states: vec![state(1)],
        actions: vec![action(1), action(2)],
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
    let mut witness = PolicyWitness {
        action_probability: vec![q(1, 2), q(1, 2)],
        law_lifts: Vec::new(),
        lower_domain_duals: Vec::new(),
        occupancy: vec![vec![Q::one(), Q::zero()], vec![Q::zero(), Q::one()]],
        lower_bias: vec![vec![Q::zero()], vec![Q::zero()]],
        upper_law: 0,
        upper_bias: vec![Q::zero()],
        maximum_gap: log_good.upper.sub(&log_bad.lower),
        lower_rate: log_bad.lower,
        upper_rate: log_good.upper,
    };
    region_witness(&model, &mut witness);
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicyActionWeight,
            ..
        }
    ));
    witness.occupancy = vec![vec![q(1, 2), q(1, 2)], vec![q(1, 2), q(1, 2)]];
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Established { .. }
    ));
}

#[test]
fn unobserved_state_information_cannot_change_decision_weights() {
    let (mut model, mut witness) = one_state();
    model.states.push(state(1));
    model.actions.push(PolicyAction {
        from_state: 1,
        decision_id: 2,
        outcomes: vec![outcome(1, q(2, 1), vec![q(9, 10)])],
    });
    model.laws[0] = point_law(1, vec![Q::one(), Q::one()], vec![q(2, 1), q(2, 1)]);
    witness.law_lifts[0] = model.laws[0].domain.rhs.clone();
    witness.action_probability.push(Q::one());
    witness.occupancy[0].push(Q::zero());
    witness.lower_bias[0].push(Q::zero());
    witness.upper_bias.push(Q::zero());
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Rejected {
            reason: RejectReason::PolicyInformationMismatch
        }
    ));
}

#[test]
fn upper_witness_and_declared_gap_are_checked() {
    let (model, mut witness) = one_state();
    witness.maximum_gap = Q::zero();
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicyGrowthGap,
            ..
        }
    ));
    witness.upper_rate = Q::zero();
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Refuted {
            kind: WitnessKind::PolicyBellmanUpper,
            ..
        }
    ));
    witness.upper_law = 1;
    assert!(matches!(
        check_policy_certificate(&model, &witness, 12),
        Verdict::Rejected {
            reason: RejectReason::PolicyLawUncovered
        }
    ));
}
