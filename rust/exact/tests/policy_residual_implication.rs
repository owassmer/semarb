//! Known mathematical answers and discriminatory controls for the source residual checker.
//! Original native correspondence is exercised by the production continuation capture.

use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::num::{PosMag, Sign, Q};
use exact::opt::Opt;
use exact::policy_interval::ScalarInterval;
use exact::policy_invariant::{ImplicationProof, StateConstraint};
use exact::policy_operator::{add_expression, constant_expression};
use exact::policy_residual::{LogTerm, PolicyResidual};
use exact::policy_residual_implication::{check_residual_implication, residual_implication};

fn q(n: u64, d: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        n,
        PosMag::from_u64(d).expect("positive denominator"),
    )
}
fn region(multipliers: Vec<Q>) -> ImplicationProof {
    ImplicationProof::Region { multipliers }
}
fn established(verdict: Verdict<()>) -> bool {
    matches!(verdict, Verdict::Established { checked: () })
}
fn log(argument: ScalarExpr<usize>, coefficient: Q) -> LogTerm {
    LogTerm {
        argument,
        coefficient,
    }
}

#[test]
fn support_duals_cancel_unbounded_state_without_dropping_logarithms() {
    let premise = StateConstraint {
        coefficients: vec![Q::one()],
        remainder: constant_expression(&Q::zero()),
    };
    let mut target = PolicyResidual {
        scalar: ScalarExpr::Input { name: 0 },
        logarithms: vec![log(constant_expression(&q(2, 1)), Q::one())],
    };
    let premises = [premise];
    let proof = region(vec![Q::one()]);
    assert!(established(check_residual_implication(
        &[0],
        &target,
        &premises,
        &[Opt::None],
        &proof,
        12
    )));
    let Opt::Some { value: adjusted } = residual_implication(&[0], &target, &premises, &[Q::one()])
    else {
        panic!("the nonnegative source dual has matching dimensions")
    };
    assert!(adjusted.logarithms == target.logarithms);
    target.logarithms[0].coefficient = Q::one().neg();
    assert!(!established(check_residual_implication(
        &[0],
        &target,
        &premises,
        &[Opt::None],
        &proof,
        12
    )));
    assert!(!established(check_residual_implication(
        &[0],
        &target,
        &premises,
        &[Opt::None],
        &region(vec![Q::one().neg()]),
        12,
    )));
}

#[test]
fn a_logarithm_uses_only_bounds_proved_under_the_original_parent() {
    let target = PolicyResidual {
        scalar: constant_expression(&Q::zero()),
        logarithms: vec![log(ScalarExpr::Input { name: 0 }, Q::one())],
    };
    let premises = [
        StateConstraint {
            coefficients: vec![Q::one()],
            remainder: constant_expression(&Q::one().neg()),
        },
        StateConstraint {
            coefficients: vec![Q::one().neg()],
            remainder: constant_expression(&Q::one()),
        },
    ];
    let child = region(vec![Q::zero(), Q::zero()]);
    assert!(!established(check_residual_implication(
        &[0],
        &target,
        &premises,
        &[Opt::None],
        &child,
        12
    )));
    let proof = ImplicationProof::Bounds {
        coordinate: 0,
        interval: ScalarInterval {
            lower: Q::one(),
            upper: Q::one(),
        },
        lower: Box::new(region(vec![Q::one(), Q::zero()])),
        upper: Box::new(region(vec![Q::zero(), Q::one()])),
        child: Box::new(child),
    };
    assert!(established(check_residual_implication(
        &[0],
        &target,
        &premises,
        &[Opt::None],
        &proof,
        12
    )));
    let mut without_upper_source = premises.clone();
    without_upper_source[1].coefficients[0] = Q::zero();
    assert!(!established(check_residual_implication(
        &[0],
        &target,
        &without_upper_source,
        &[Opt::None],
        &proof,
        12
    )));
}

#[test]
fn split_checks_the_losing_half_of_the_original_log_region() {
    let bounds = [Opt::Some {
        value: ScalarInterval {
            lower: q(1, 2),
            upper: q(2, 1),
        },
    }];
    let proof = ImplicationProof::Split {
        coordinate: 0,
        at: Q::one(),
        lower: Box::new(region(vec![])),
        upper: Box::new(region(vec![])),
    };
    let mut target = PolicyResidual {
        scalar: constant_expression(&Q::one()),
        logarithms: vec![log(ScalarExpr::Input { name: 0 }, Q::one())],
    };
    assert!(established(check_residual_implication(
        &[],
        &target,
        &[],
        &bounds,
        &proof,
        12
    )));
    target.scalar = constant_expression(&Q::zero());
    assert!(!established(check_residual_implication(
        &[],
        &target,
        &[],
        &bounds,
        &proof,
        12
    )));
}

#[test]
fn complete_joint_scalar_and_log_arguments_survive_dual_construction() {
    let shared = ScalarExpr::Input { name: 1 };
    let target = PolicyResidual {
        scalar: add_expression(
            &ScalarExpr::Input { name: 0 },
            &constant_expression(&Q::one()),
        ),
        logarithms: vec![log(shared.clone(), Q::one()), log(shared, Q::one().neg())],
    };
    let premises = [StateConstraint {
        coefficients: vec![Q::one()],
        remainder: constant_expression(&Q::zero()),
    }];
    let proof = region(vec![Q::one()]);
    assert!(established(check_residual_implication(
        &[0],
        &target,
        &premises,
        &[Opt::None, Opt::None],
        &proof,
        12
    )));
    let mut separated = target;
    separated.logarithms[1].argument = ScalarExpr::Input { name: 2 };
    assert!(!established(check_residual_implication(
        &[0],
        &separated,
        &premises,
        &[Opt::None, Opt::None, Opt::None],
        &proof,
        12,
    )));
}
