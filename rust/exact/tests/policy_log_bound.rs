//! Algebraic controls for logarithmic support on unbounded state. Original native source
//! correspondence is exercised by the continuing-policy replay, independently of these laws.

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::num::{PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::policy_invariant::{ImplicationProof, StateConstraint};
use exact::policy_log_bound::{
    check_residual_certificate, LogBoundWitness, LogComparisonWitness, LogRatioWitness,
    ResidualCertificate,
};
use exact::policy_operator::{constant_expression, subtract_expression};
use exact::policy_residual::{LogTerm, PolicyResidual};

fn region(multipliers: Vec<Q>) -> ImplicationProof {
    ImplicationProof::Region { multipliers }
}
fn positive(value: Verdict<()>) -> bool {
    matches!(value, Verdict::Established { checked: () })
}
fn input(index: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name: index }
}
fn floor() -> StateConstraint {
    StateConstraint {
        coefficients: vec![Q::one()],
        remainder: constant_expression(&Q::one().neg()),
    }
}
fn logarithm(coefficient: Q, argument: ScalarExpr<usize>) -> PolicyResidual {
    PolicyResidual {
        scalar: constant_expression(&Q::zero()),
        logarithms: vec![LogTerm {
            coefficient,
            argument,
        }],
    }
}
fn monotone(bound: Q) -> LogBoundWitness {
    LogBoundWitness::Monotone {
        floor: bound,
        proof: region(vec![Q::one()]),
    }
}
fn certificate(witness: LogBoundWitness) -> ResidualCertificate {
    ResidualCertificate::LogBounds {
        logarithms: vec![witness],
        scalar: region(vec![Q::zero()]),
    }
}

fn whole(value: u64) -> PosQ {
    match PosMag::from_u64(value) {
        Some(value) => PosQ::whole(value),
        None => panic!("positive control integer"),
    }
}

fn comparison(coefficient: PosQ) -> LogComparisonWitness {
    LogComparisonWitness {
        numerator: 0,
        denominator: 1,
        coefficient,
        ratio: whole(2),
        denominator_floor: Q::one(),
        floor_proof: region(vec![Q::one()]),
        comparison_proof: region(vec![Q::zero()]),
    }
}

fn ratio_target(rate: Q) -> PolicyResidual {
    PolicyResidual {
        scalar: constant_expression(&rate.neg()),
        logarithms: vec![
            LogTerm {
                coefficient: Q::one(),
                argument: exact::fee_expression::multiply_expression(
                    &constant_expression(&Q::from_u64(2)),
                    &input(0),
                ),
            },
            LogTerm {
                coefficient: Q::one().neg(),
                argument: input(0),
            },
        ],
    }
}

fn ratio_certificate(
    comparisons: Vec<LogComparisonWitness>,
    logarithms: Vec<LogBoundWitness>,
) -> ResidualCertificate {
    ResidualCertificate::LogComparisons {
        comparisons,
        logarithms,
        scalar: region(vec![Q::zero()]),
    }
}

fn check_ratio(target: &PolicyResidual, witness: &ResidualCertificate) -> bool {
    positive(check_residual_certificate(
        &[0],
        target,
        &[floor()],
        &[Opt::None, Opt::None],
        witness,
        8,
    ))
}

#[test]
fn secant_retains_the_original_source_argument_and_requires_both_endpoint_proofs() {
    // On the actual source support 1 <= x <= 2, log(x) >= (x-1)/2. A monotone
    // floor loses the x dependence; the chord keeps it for the later moment inequality.
    let half = whole(2).reciprocal().to_q();
    let argument = input(0);
    let target = PolicyResidual {
        scalar: exact::fee_expression::multiply_expression(
            &constant_expression(&half.neg()),
            &subtract_expression(&argument, &constant_expression(&Q::one())),
        ),
        logarithms: vec![LogTerm {
            coefficient: Q::one(),
            argument,
        }],
    };
    let premises = vec![
        floor(),
        StateConstraint {
            coefficients: vec![Q::one().neg()],
            remainder: constant_expression(&Q::from_u64(2)),
        },
    ];
    let chord = LogBoundWitness::Secant {
        floor: Q::one(),
        proof: region(vec![Q::one(), Q::zero()]),
        ceiling: Q::from_u64(2),
        ceiling_proof: region(vec![Q::zero(), Q::one()]),
    };
    let log_two = match exact::logarithm::log_interval(&Q::from_u64(2), 8) {
        Opt::Some { value } => value.lower,
        Opt::None => panic!("positive endpoint"),
    };
    let certificate = |bound| ResidualCertificate::LogBounds {
        logarithms: vec![bound],
        scalar: region(vec![log_two.sub(&half), Q::zero()]),
    };
    let check = |residual: &PolicyResidual, bound| {
        positive(check_residual_certificate(
            &[0],
            residual,
            &premises,
            &[Opt::None, Opt::None],
            &certificate(bound),
            8,
        ))
    };
    assert!(check(&target, chord.clone()));
    let mut changed = target.clone();
    changed.logarithms[0].argument = input(1);
    assert!(
        !check(&changed, chord.clone()),
        "unrelated source coordinate"
    );
    changed = target.clone();
    changed.logarithms[0].coefficient = Q::one().neg();
    assert!(
        !check(&changed, chord.clone()),
        "wrong coefficient direction"
    );
    let mut unsupported = chord.clone();
    if let LogBoundWitness::Secant { ceiling, .. } = &mut unsupported {
        *ceiling = Q::one().add(&half);
    }
    assert!(!check(&target, unsupported), "invented smaller ceiling");
    let mut false_proof = chord.clone();
    if let LogBoundWitness::Secant { ceiling_proof, .. } = &mut false_proof {
        *ceiling_proof = region(vec![Q::one(), Q::zero()]);
    }
    assert!(
        !check(&target, false_proof),
        "lower proof cannot prove upper bound"
    );
    let mut degenerate = chord;
    if let LogBoundWitness::Secant { ceiling, .. } = &mut degenerate {
        *ceiling = Q::one();
    }
    assert!(!check(&target, degenerate), "zero width is not a secant");
}

#[test]
fn source_ratio_secant_keeps_wealth_unbounded_and_consumes_both_original_logs() {
    let wealth = input(0);
    let ratio = input(1);
    let half = whole(2).reciprocal().to_q();
    let target = PolicyResidual {
        scalar: exact::fee_expression::multiply_expression(
            &constant_expression(&half.neg()),
            &subtract_expression(&ratio, &constant_expression(&Q::one())),
        ),
        logarithms: vec![
            LogTerm {
                coefficient: Q::one(),
                argument: exact::fee_expression::multiply_expression(&wealth, &ratio),
            },
            LogTerm {
                coefficient: Q::one().neg(),
                argument: wealth,
            },
        ],
    };
    let premises = vec![
        StateConstraint {
            coefficients: vec![Q::one(), Q::zero()],
            remainder: constant_expression(&Q::one().neg()),
        },
        StateConstraint {
            coefficients: vec![Q::zero(), Q::one()],
            remainder: constant_expression(&Q::one().neg()),
        },
        StateConstraint {
            coefficients: vec![Q::zero(), Q::one().neg()],
            remainder: constant_expression(&Q::from_u64(2)),
        },
    ];
    let normalization = LogRatioWitness {
        numerator: 0,
        denominator: 1,
        coefficient: PosQ::one(),
        ratio,
        denominator_floor: Q::one(),
        floor_proof: region(vec![Q::one(), Q::zero(), Q::zero()]),
        ratio_floor: Q::one(),
        ratio_floor_proof: region(vec![Q::zero(), Q::one(), Q::zero()]),
        product_lower_proof: region(vec![Q::zero(), Q::zero(), Q::zero()]),
        product_upper_proof: region(vec![Q::zero(), Q::zero(), Q::zero()]),
    };
    let log_two = match exact::logarithm::log_interval(&Q::from_u64(2), 8) {
        Opt::Some { value } => value.lower,
        Opt::None => panic!("positive endpoint"),
    };
    let certificate = |ratios| ResidualCertificate::LogRatios {
        ratios,
        comparisons: vec![],
        logarithms: vec![LogBoundWitness::Secant {
            floor: Q::one(),
            proof: region(vec![Q::zero(), Q::one(), Q::zero()]),
            ceiling: Q::from_u64(2),
            ceiling_proof: region(vec![Q::zero(), Q::zero(), Q::one()]),
        }],
        scalar: region(vec![Q::zero(), log_two.sub(&half), Q::zero()]),
    };
    let check = |residual: &PolicyResidual, ratios| {
        positive(check_residual_certificate(
            &[0, 1],
            residual,
            &premises,
            &[Opt::None, Opt::None, Opt::None],
            &certificate(ratios),
            8,
        ))
    };
    assert!(check(&target, vec![normalization.clone()]));
    let mut changed = target.clone();
    changed.logarithms[0].argument = exact::fee_expression::multiply_expression(
        &input(0),
        &constant_expression(&Q::from_u64(3)),
    );
    assert!(
        !check(&changed, vec![normalization.clone()]),
        "unproved product identity"
    );
    let mut forged = normalization.clone();
    forged.ratio = input(2);
    assert!(!check(&target, vec![forged]), "unrelated ratio coordinate");
    let mut oversubscribed = normalization.clone();
    oversubscribed.coefficient = whole(2);
    assert!(
        !check(&target, vec![oversubscribed]),
        "excess coefficient mass"
    );
    assert!(
        !check(&target, vec![normalization.clone(), normalization.clone()]),
        "the same coefficient mass cannot be consumed twice"
    );
    let mut partial = normalization;
    partial.coefficient = whole(2).reciprocal();
    assert!(
        !check(&target, vec![partial]),
        "all unconsumed original terms remain"
    );
}

#[test]
fn a_source_proved_log_ratio_establishes_positive_growth_on_unbounded_wealth() {
    // The original relation is W'=2W at elapsed1 with W>=1 and no wealth ceiling.
    // Its exact logarithmic gain exceeds the strictly positive proposed rate1/2.
    let target = ratio_target(whole(2).reciprocal().to_q());
    let witness = ratio_certificate(vec![comparison(PosQ::one())], vec![]);
    assert!(check_ratio(&target, &witness));

    let mut changed = target.clone();
    changed.logarithms[0].argument = input(0);
    assert!(
        !check_ratio(&changed, &witness),
        "changed original numerator"
    );
    changed = target.clone();
    changed.logarithms[1].argument = input(1);
    assert!(
        !check_ratio(&changed, &witness),
        "changed original denominator"
    );
    changed = ratio_target(Q::one());
    assert!(
        !check_ratio(&changed, &witness),
        "rate exceeds the original log gain"
    );

    let mut false_ratio = comparison(PosQ::one());
    false_ratio.ratio = whole(3);
    assert!(!check_ratio(
        &target,
        &ratio_certificate(vec![false_ratio], vec![])
    ));
}

#[test]
fn comparisons_consume_exact_partial_coefficients_without_reuse() {
    let target = ratio_target(whole(2).reciprocal().to_q());
    let half = whole(2).reciprocal();
    assert!(check_ratio(
        &target,
        &ratio_certificate(
            vec![comparison(half.clone()), comparison(half.clone())],
            vec![]
        )
    ));
    assert!(!check_ratio(
        &target,
        &ratio_certificate(vec![comparison(whole(2))], vec![])
    ));
    assert!(!check_ratio(
        &target,
        &ratio_certificate(
            vec![
                comparison(half.clone()),
                comparison(half.clone()),
                comparison(half)
            ],
            vec![],
        )
    ));
    assert!(
        !check_ratio(
            &target,
            &ratio_certificate(vec![comparison(PosQ::one())], vec![monotone(Q::one())])
        ),
        "unused ordinary logarithm witness"
    );
}

#[test]
fn every_unconsumed_original_logarithm_stays_in_the_residual() {
    let mut target = ratio_target(Q::one());
    target.logarithms[0].coefficient = Q::from_u64(2);
    let remaining = LogBoundWitness::Monotone {
        floor: Q::from_u64(2),
        proof: region(vec![Q::from_u64(2)]),
    };
    assert!(check_ratio(
        &target,
        &ratio_certificate(vec![comparison(PosQ::one())], vec![remaining])
    ));
    assert!(
        !check_ratio(
            &target,
            &ratio_certificate(vec![comparison(PosQ::one())], vec![])
        ),
        "unmatched positive coefficient cannot silently disappear"
    );
    target.logarithms.push(LogTerm {
        coefficient: Q::one().neg(),
        argument: input(1),
    });
    assert!(
        !check_ratio(
            &target,
            &ratio_certificate(vec![comparison(PosQ::one())], vec![monotone(Q::one())])
        ),
        "unrelated original argument is still required"
    );
}

#[test]
fn comparisons_require_original_group_representatives_and_positive_denominators() {
    let mut target = ratio_target(whole(2).reciprocal().to_q());
    target.logarithms.push(LogTerm {
        coefficient: Q::one(),
        argument: target.logarithms[0].argument.clone(),
    });
    target.logarithms.push(LogTerm {
        coefficient: Q::one().neg(),
        argument: target.logarithms[0].argument.clone(),
    });
    assert!(check_ratio(
        &target,
        &ratio_certificate(vec![comparison(PosQ::one())], vec![])
    ));
    let mut repeated = comparison(PosQ::one());
    repeated.numerator = 2;
    assert!(!check_ratio(
        &target,
        &ratio_certificate(vec![repeated], vec![])
    ));
    let mut swapped = comparison(PosQ::one());
    swapped.numerator = 1;
    swapped.denominator = 0;
    assert!(!check_ratio(
        &target,
        &ratio_certificate(vec![swapped], vec![])
    ));
    for changed in [Q::zero(), Q::from_u64(2)] {
        let mut unsupported = comparison(PosQ::one());
        unsupported.denominator_floor = changed;
        assert!(!check_ratio(
            &target,
            &ratio_certificate(vec![unsupported], vec![])
        ));
    }
}

#[test]
fn logarithm_has_a_proved_floor_without_a_wealth_ceiling() {
    let target = logarithm(Q::one(), input(0));
    assert!(positive(check_residual_certificate(
        &[0],
        &target,
        &[floor()],
        &[Opt::None],
        &certificate(monotone(Q::one())),
        8,
    )));
    for changed in [Q::zero(), Q::from_u64(2)] {
        assert!(!positive(check_residual_certificate(
            &[0],
            &target,
            &[floor()],
            &[Opt::None],
            &certificate(monotone(changed)),
            8,
        )));
    }
    let unrelated = logarithm(Q::one(), input(1));
    assert!(!positive(check_residual_certificate(
        &[0],
        &unrelated,
        &[floor()],
        &[Opt::None, Opt::None],
        &certificate(monotone(Q::one())),
        8,
    )));
}

#[test]
fn negative_logarithm_uses_its_global_concavity_tangent() {
    let mut target = logarithm(Q::one().neg(), input(0));
    target.scalar = subtract_expression(&input(0), &constant_expression(&Q::one()));
    let tangent = certificate(LogBoundWitness::Tangent {
        floor: Q::one(),
        proof: region(vec![Q::one()]),
        anchor: PosQ::one(),
    });
    assert!(positive(check_residual_certificate(
        &[0],
        &target,
        &[floor()],
        &[Opt::None],
        &tangent,
        8,
    )));
    assert!(!positive(check_residual_certificate(
        &[0],
        &target,
        &[floor()],
        &[Opt::None],
        &certificate(monotone(Q::one())),
        8,
    )));
    target.logarithms[0].coefficient = Q::from_u64(2).neg();
    assert!(!positive(check_residual_certificate(
        &[0],
        &target,
        &[floor()],
        &[Opt::None],
        &tangent,
        8,
    )));
}

#[test]
fn original_shared_arguments_are_combined_and_every_bound_is_consumed_once() {
    let mut target = logarithm(Q::one(), input(0));
    target.logarithms.push(LogTerm {
        coefficient: Q::one().neg(),
        argument: input(0),
    });
    let empty = ResidualCertificate::LogBounds {
        logarithms: vec![],
        scalar: region(vec![Q::zero()]),
    };
    assert!(positive(check_residual_certificate(
        &[0],
        &target,
        &[floor()],
        &[Opt::None],
        &empty,
        8,
    )));
    assert!(!positive(check_residual_certificate(
        &[0],
        &target,
        &[floor()],
        &[Opt::None],
        &certificate(monotone(Q::one())),
        8,
    )));
    target.logarithms[1].argument = input(1);
    assert!(!positive(check_residual_certificate(
        &[0],
        &target,
        &[floor()],
        &[Opt::None, Opt::None],
        &empty,
        8,
    )));
}
