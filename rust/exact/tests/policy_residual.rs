use exact::amount::ScalarExpr;
use exact::num::{Cmp, PosMag, Sign, Q};
use exact::opt::Opt;
use exact::policy_interval::ScalarInterval;
use exact::policy_residual::{residual_interval, LogTerm, PolicyResidual};

fn q(n: u64, d: u64) -> Q {
    Q::from_u64_ratio(
        Sign::Pos,
        n,
        PosMag::from_u64(d).expect("positive denominator"),
    )
}

fn enclosure(residual: &PolicyResidual, lower: Q, upper: Q) -> ScalarInterval {
    match residual_interval(
        residual,
        &[Opt::Some {
            value: ScalarInterval { lower, upper },
        }],
        12,
    ) {
        Opt::Some { value } => value,
        Opt::None => panic!("the positive argument is bounded on the complete control region"),
    }
}

fn residual(coefficient: Q, constant: Q) -> PolicyResidual {
    PolicyResidual {
        scalar: ScalarExpr::Const { value: constant },
        logarithms: vec![LogTerm {
            coefficient,
            argument: ScalarExpr::Input { name: 0 },
        }],
    }
}

#[test]
fn logarithm_separates_known_positive_negative_and_straddling_regions() {
    // ln(2) is strictly between .693 and .694; no floating-point oracle is used.
    let expression = residual(Q::one(), q(69, 100).neg());
    let at_two = enclosure(&expression, q(2, 1), q(2, 1));
    assert!(matches!(at_two.lower.compare(&q(3, 1000)), Cmp::Greater));
    assert!(matches!(at_two.upper.compare(&q(4, 1000)), Cmp::Less));
    let at_one = enclosure(&expression, Q::one(), Q::one());
    assert!(at_one.lower == q(69, 100).neg());
    assert!(at_one.upper == q(69, 100).neg());
    let whole = enclosure(&expression, Q::one(), q(2, 1));
    assert!(whole.lower.is_negative());
    assert!(whole.upper.is_positive());
}

#[test]
fn negative_log_coefficient_reverses_endpoints() {
    let range = enclosure(&residual(Q::one().neg(), Q::one()), Q::one(), q(2, 1));
    assert!(matches!(range.lower.compare(&q(3, 10)), Cmp::Greater));
    assert!(range.upper == Q::one());
}

#[test]
fn shared_arguments_cancel_before_unbounded_inputs_are_enclosed() {
    let argument = ScalarExpr::Input { name: 0 };
    let mut expression = PolicyResidual {
        scalar: ScalarExpr::Const { value: q(42, 1) },
        logarithms: vec![
            LogTerm {
                coefficient: q(2, 1),
                argument: argument.clone(),
            },
            LogTerm {
                coefficient: Q::one().neg(),
                argument: argument.clone(),
            },
            LogTerm {
                coefficient: Q::one().neg(),
                argument,
            },
        ],
    };
    match residual_interval(&expression, &[Opt::None], 12) {
        Opt::Some { value } => assert!(value.lower == q(42, 1) && value.upper == q(42, 1)),
        Opt::None => panic!("equal potential terms cancel identically throughout the domain"),
    }
    expression.logarithms[2].argument = ScalarExpr::Input { name: 1 };
    assert!(matches!(
        residual_interval(&expression, &[Opt::None, Opt::None], 12),
        Opt::None
    ));
}

#[test]
fn zero_or_negative_wealth_is_not_assigned_a_log_growth_value() {
    let expression = residual(Q::one(), Q::zero());
    for (lower, upper) in [(Q::zero(), Q::one()), (Q::one().neg(), Q::zero())] {
        assert!(matches!(
            residual_interval(
                &expression,
                &[Opt::Some {
                    value: ScalarInterval { lower, upper }
                }],
                12
            ),
            Opt::None
        ));
    }
}
