use exact::amount::ScalarExpr;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_expression::expression_is_affine;
use exact::policy_interval::{expression_interval, ScalarInterval};

fn constant(value: Q) -> Box<ScalarExpr<usize>> {
    Box::new(ScalarExpr::Const { value })
}

fn coordinate(index: usize) -> Box<ScalarExpr<usize>> {
    Box::new(ScalarExpr::Input { name: index })
}

fn interval(lower: Q, upper: Q) -> Opt<ScalarInterval> {
    Opt::Some {
        value: ScalarInterval { lower, upper },
    }
}

fn contains(range: &ScalarInterval, value: &Q) -> bool {
    !range.lower.sub(value).is_positive() && !value.sub(&range.upper).is_positive()
}

#[test]
fn continuous_expression_retains_an_interior_loss_missed_by_endpoint_samples() {
    // -p(1-p) is zero at both endpoints and loses one quarter at p=1/2.
    let expression = ScalarExpr::Neg {
        a: Box::new(ScalarExpr::Mul {
            a: coordinate(0),
            b: Box::new(ScalarExpr::Add {
                a: constant(Q::one()),
                b: Box::new(ScalarExpr::Neg { a: coordinate(0) }),
            }),
        }),
    };
    assert!(!expression_is_affine(&expression, 0));
    let Opt::Some { value } = expression_interval(&expression, &[interval(Q::zero(), Q::one())])
    else {
        panic!("the continuous polynomial has a finite enclosure");
    };
    let quarter =
        exact::decimal::read(b"-0.25", exact::decimal::Exponents::None).expect("exact quarter");
    assert!(contains(&value, &quarter));
    assert!(value.lower.is_negative());
}

#[test]
fn unbounded_release_time_does_not_create_carry_when_the_source_coefficient_is_zero() {
    let expression = ScalarExpr::Mul {
        a: constant(Q::zero()),
        b: coordinate(0),
    };
    let Opt::Some { value } = expression_interval(&expression, &[Opt::None]) else {
        panic!("zero carry is independent of unbounded release time");
    };
    assert!(value.lower.is_zero() && value.upper.is_zero());
    let financed = ScalarExpr::Mul {
        a: constant(Q::one().neg()),
        b: coordinate(0),
    };
    assert!(matches!(
        expression_interval(&financed, &[Opt::None]),
        Opt::None
    ));
}

#[test]
fn unknown_condition_preserves_both_branches_and_zero_division_is_explicit() {
    let expression = ScalarExpr::IfLe {
        a: coordinate(0),
        b: constant(Q::zero()),
        when_le: constant(Q::from_u64(2)),
        otherwise: constant(Q::from_u64(3).neg()),
    };
    let Opt::Some { value } = expression_interval(&expression, &[Opt::None]) else {
        panic!("both feasible branch amounts are bounded");
    };
    assert!(value.lower == Q::from_u64(3).neg());
    assert!(value.upper == Q::from_u64(2));
    let quotient = ScalarExpr::DivOr {
        a: constant(Q::one()),
        b: coordinate(0),
        otherwise: constant(Q::from_u64(7)),
    };
    assert!(matches!(
        expression_interval(&quotient, &[interval(Q::one().neg(), Q::one())]),
        Opt::None
    ));
    let Opt::Some { value } = expression_interval(&quotient, &[interval(Q::zero(), Q::zero())])
    else {
        panic!("the stated zero-denominator branch is exact");
    };
    assert!(value.lower == Q::from_u64(7) && value.upper == Q::from_u64(7));
}

#[test]
fn invalid_bound_order_and_unbound_indices_cannot_supply_a_finite_certificate() {
    let expression = ScalarExpr::Input { name: 0 };
    assert!(matches!(
        expression_interval(&expression, &[interval(Q::one(), Q::zero())]),
        Opt::None
    ));
    assert!(matches!(expression_interval(&expression, &[]), Opt::None));
}
