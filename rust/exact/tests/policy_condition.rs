//! Exact implication covers for source feedback on an unbounded continuing state.
//! Both original branches are checked; no initial cash range is used as future support.

use exact::amount::{Rounding, ScalarExpr};
use exact::certificate::Verdict;
use exact::num::{PosMag, PosQ, Q};
use exact::opt::Opt;
use exact::policy_invariant::{check_implication, ImplicationProof, StateConstraint};
use exact::policy_operator::{constant_expression, subtract_expression};
use exact::policy_state::state_form;

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}

fn constant(value: u64) -> ScalarExpr<usize> {
    constant_expression(&Q::from_u64(value))
}

fn region(multipliers: Vec<Q>) -> ImplicationProof {
    ImplicationProof::Region { multipliers }
}

fn established(value: Verdict<()>) -> bool {
    matches!(value, Verdict::Established { .. })
}

fn quantity(amount: ScalarExpr<usize>) -> ScalarExpr<usize> {
    ScalarExpr::IfLe {
        a: Box::new(constant(1)),
        b: Box::new(subtract_expression(&input(0), &constant(5))),
        when_le: Box::new(amount),
        otherwise: Box::new(constant(0)),
    }
}

fn buffer_proof() -> ImplicationProof {
    ImplicationProof::Condition {
        left: constant(1),
        right: subtract_expression(&input(0), &constant(5)),
        when_le: Box::new(region(vec![Q::zero(), Q::one()])),
        otherwise: Box::new(region(vec![Q::one(), Q::zero()])),
    }
}

#[test]
fn cash_buffer_uses_the_actual_feedback_condition_on_unbounded_cash() {
    let target = state_form(
        &[0],
        &subtract_expression(
            &subtract_expression(&input(0), &quantity(constant(1))),
            &constant(5),
        ),
    );
    let premise = state_form(&[0], &subtract_expression(&input(0), &constant(5)));
    assert!(established(check_implication(
        &[0],
        &target,
        std::slice::from_ref(&premise),
        &[Opt::None],
        &buffer_proof()
    )));

    let mut changed = target.clone();
    changed.remainder = subtract_expression(&changed.remainder, &constant(1));
    assert!(!established(check_implication(
        &[0],
        &changed,
        std::slice::from_ref(&premise),
        &[Opt::None],
        &buffer_proof()
    )));

    let wrong_condition = ImplicationProof::Condition {
        left: constant(2),
        right: subtract_expression(&input(0), &constant(5)),
        when_le: Box::new(region(vec![Q::zero(), Q::one()])),
        otherwise: Box::new(region(vec![Q::one(), Q::zero()])),
    };
    assert!(!established(check_implication(
        &[0],
        &target,
        &[premise],
        &[Opt::None],
        &wrong_condition
    )));
}

#[test]
fn neither_branch_can_be_skipped_and_equality_still_uses_when_le() {
    let check = |negative_true| {
        let target = StateConstraint {
            coefficients: Vec::new(),
            remainder: ScalarExpr::IfLe {
                a: Box::new(input(0)),
                b: Box::new(constant(0)),
                when_le: Box::new(constant_expression(&if negative_true {
                    Q::one().neg()
                } else {
                    Q::one()
                })),
                otherwise: Box::new(constant_expression(&if negative_true {
                    Q::one()
                } else {
                    Q::one().neg()
                })),
            },
        };
        let proof = ImplicationProof::Condition {
            left: input(0),
            right: constant(0),
            when_le: Box::new(region(vec![Q::zero()])),
            otherwise: Box::new(region(vec![Q::zero()])),
        };
        check_implication(&[], &target, &[], &[Opt::None], &proof)
    };
    assert!(!established(check(true)));
    assert!(!established(check(false)));

    let at_equality = StateConstraint {
        coefficients: Vec::new(),
        remainder: ScalarExpr::IfLe {
            a: Box::new(input(0)),
            b: Box::new(constant(0)),
            when_le: Box::new(constant_expression(&Q::one().neg())),
            otherwise: Box::new(constant(0)),
        },
    };
    let equality = [
        state_form(&[], &input(0)),
        state_form(
            &[],
            &ScalarExpr::Neg {
                a: Box::new(input(0)),
            },
        ),
    ];
    let proof = ImplicationProof::Condition {
        left: input(0),
        right: constant(0),
        when_le: Box::new(region(vec![Q::zero(); 3])),
        otherwise: Box::new(region(vec![Q::zero(); 3])),
    };
    assert!(!established(check_implication(
        &[],
        &at_equality,
        &equality,
        &[Opt::None],
        &proof
    )));
}

#[test]
fn future_comparison_can_partition_a_proof_without_entering_the_control_state() {
    let target = StateConstraint {
        coefficients: Vec::new(),
        remainder: ScalarExpr::IfLe {
            a: Box::new(input(0)),
            b: Box::new(constant(0)),
            when_le: Box::new(ScalarExpr::Neg {
                a: Box::new(input(0)),
            }),
            otherwise: Box::new(input(0)),
        },
    };
    let proof = ImplicationProof::Condition {
        left: input(0),
        right: constant(0),
        when_le: Box::new(region(vec![Q::one()])),
        otherwise: Box::new(region(vec![Q::one()])),
    };
    assert!(established(check_implication(
        &[],
        &target,
        &[],
        &[Opt::None],
        &proof
    )));
    assert!(!established(check_implication(
        &[],
        &target,
        &[],
        &[],
        &proof
    )));
}

#[test]
fn conditional_source_premises_keep_the_same_joint_branch_as_the_target() {
    let signed = ScalarExpr::IfLe {
        a: Box::new(input(0)),
        b: Box::new(constant(0)),
        when_le: Box::new(input(1)),
        otherwise: Box::new(ScalarExpr::Neg {
            a: Box::new(input(1)),
        }),
    };
    let premise = state_form(&[1], &signed);
    let target = state_form(
        &[1],
        &exact::policy_operator::add_expression(&signed, &constant(1)),
    );
    let proof = ImplicationProof::Condition {
        left: input(0),
        right: constant(0),
        when_le: Box::new(region(vec![Q::one(), Q::zero()])),
        otherwise: Box::new(region(vec![Q::one(), Q::zero()])),
    };
    assert!(established(check_implication(
        &[1],
        &target,
        &[premise],
        &[Opt::None, Opt::None],
        &proof,
    )));
    let unrelated = state_form(
        &[1],
        &ScalarExpr::Neg {
            a: Box::new(signed),
        },
    );
    assert!(!established(check_implication(
        &[1],
        &target,
        &[unrelated],
        &[Opt::None, Opt::None],
        &proof,
    )));
}

#[test]
fn original_native_rounding_is_checked_in_each_feedback_branch() {
    let proof = ImplicationProof::Condition {
        left: constant(1),
        right: subtract_expression(&input(0), &constant(5)),
        when_le: Box::new(region(vec![Q::zero()])),
        otherwise: Box::new(region(vec![Q::zero()])),
    };
    let target = |amount| {
        let expression = quantity(amount);
        state_form(
            &[0],
            &subtract_expression(
                &ScalarExpr::Round {
                    mode: Rounding::Down,
                    quantum: PosQ::one(),
                    a: Box::new(expression.clone()),
                },
                &expression,
            ),
        )
    };
    assert!(established(check_implication(
        &[0],
        &target(constant(1)),
        &[],
        &[Opt::None],
        &proof
    )));
    let half = PosQ::unit_fraction(PosMag::from_u64(2).expect("positive denominator")).to_q();
    assert!(!established(check_implication(
        &[0],
        &target(constant_expression(&half)),
        &[],
        &[Opt::None],
        &proof
    )));
}
