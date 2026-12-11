use exact::amount::ScalarExpr;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_interval::ScalarInterval;
use exact::policy_normalization::{collect_coordinates, normalize_expression, normalized_interval};
use exact::policy_operator::{add_expression, constant_expression, subtract_expression};

fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}

fn lower(expression: &ScalarExpr<usize>, bounds: &[Opt<ScalarInterval>]) -> Opt<Q> {
    match normalized_interval(expression, bounds) {
        Opt::None => Opt::None,
        Opt::Some { value } => Opt::Some { value: value.lower },
    }
}

#[test]
fn shared_unbounded_future_coordinates_cancel_without_becoming_control_state() {
    let future = input(1_000_000);
    let expression = add_expression(
        &subtract_expression(&future, &future),
        &constant_expression(&Q::one()),
    );
    assert!(matches!(lower(&expression, &[]), Opt::Some { value } if value == Q::one()));
    let mut coordinates = Vec::new();
    collect_coordinates(&expression, &mut coordinates);
    assert_eq!(coordinates, vec![1_000_000]);
    let independent = subtract_expression(&future, &input(1_000_001));
    assert!(matches!(lower(&independent, &[]), Opt::None));
}

#[test]
fn only_original_box_proved_occurrence_branches_are_selected() {
    let conditional = ScalarExpr::IfLe {
        a: Box::new(input(0)),
        b: Box::new(constant_expression(&Q::zero())),
        when_le: Box::new(constant_expression(&Q::zero())),
        otherwise: Box::new(input(1)),
    };
    let expression = subtract_expression(&conditional, &input(1));
    let original = vec![
        Opt::Some {
            value: ScalarInterval {
                lower: Q::one(),
                upper: Q::one(),
            },
        },
        Opt::None,
    ];
    assert!(matches!(lower(&expression, &original), Opt::Some { value } if value.is_zero()));
    assert!(matches!(
        lower(&expression, &[Opt::None, Opt::None]),
        Opt::None
    ));
    let absent = vec![
        Opt::Some {
            value: ScalarInterval {
                lower: Q::zero(),
                upper: Q::zero(),
            },
        },
        Opt::None,
    ];
    assert!(matches!(lower(&expression, &absent), Opt::None));
}

#[test]
fn products_are_not_replaced_by_affine_assumptions() {
    let product = ScalarExpr::Mul {
        a: Box::new(input(0)),
        b: Box::new(input(1)),
    };
    let expression = subtract_expression(&product, &input(0));
    assert!(matches!(
        lower(&expression, &[Opt::None, Opt::None]),
        Opt::None
    ));
    let bounded = vec![
        Opt::Some {
            value: ScalarInterval {
                lower: Q::one(),
                upper: Q::one(),
            },
        },
        Opt::Some {
            value: ScalarInterval {
                lower: Q::zero(),
                upper: Q::zero(),
            },
        },
    ];
    assert!(matches!(lower(&expression, &bounded), Opt::Some { value } if value == Q::one().neg()));
    let mut coordinates = Vec::new();
    collect_coordinates(&product, &mut coordinates);
    assert!(coordinates.is_empty());
    assert!(normalize_expression(&product) == product);
}

mod product_identities {
    //! Exact absorbing and unit identities on original expressions with unbounded inputs.

    use exact::amount::ScalarExpr;
    use exact::certificate::Verdict;
    use exact::num::Q;
    use exact::opt::Opt;
    use exact::policy_invariant::{check_implication, ImplicationProof, StateConstraint};
    use exact::policy_operator::{constant_expression, subtract_expression};

    fn input(name: usize) -> ScalarExpr<usize> {
        ScalarExpr::Input { name }
    }
    fn constant(value: u64) -> ScalarExpr<usize> {
        constant_expression(&Q::from_u64(value))
    }
    fn multiply(a: ScalarExpr<usize>, b: ScalarExpr<usize>) -> ScalarExpr<usize> {
        ScalarExpr::Mul {
            a: Box::new(a),
            b: Box::new(b),
        }
    }
    fn constraint(remainder: ScalarExpr<usize>) -> StateConstraint {
        StateConstraint {
            coefficients: Vec::new(),
            remainder,
        }
    }
    fn established(value: Verdict<()>) -> bool {
        matches!(value, Verdict::Established { .. })
    }

    #[test]
    fn zero_support_weight_does_not_need_an_enclosure_of_an_unused_nonlinear_premise() {
        let original = constraint(multiply(input(0), input(1)));
        let target = constraint(constant(1));
        assert!(established(check_implication(
            &[],
            &target,
            std::slice::from_ref(&original),
            &[Opt::None, Opt::None],
            &ImplicationProof::Region {
                multipliers: vec![Q::zero()]
            }
        )));
        assert!(!established(check_implication(
            &[],
            &target,
            &[original],
            &[Opt::None, Opt::None],
            &ImplicationProof::Region {
                multipliers: vec![Q::one()]
            }
        )));
    }

    #[test]
    fn absorbing_zero_and_unit_identities_work_on_both_sides_without_capping_inputs() {
        let expression = multiply(input(0), input(1));
        let bounds = [Opt::None, Opt::None];
        let proof = ImplicationProof::Region {
            multipliers: Vec::new(),
        };
        for zero in [
            multiply(constant(0), expression.clone()),
            multiply(expression.clone(), constant(0)),
        ] {
            assert!(established(check_implication(
                &[],
                &constraint(zero),
                &[],
                &bounds,
                &proof
            )));
        }
        for unit in [
            multiply(constant(1), input(0)),
            multiply(input(0), constant(1)),
            multiply(multiply(constant(1), constant(1)), input(0)),
        ] {
            assert!(established(check_implication(
                &[],
                &constraint(subtract_expression(&unit, &input(0))),
                &[],
                &bounds,
                &proof
            )));
            assert!(
                !established(check_implication(
                    &[],
                    &constraint(unit),
                    &[],
                    &bounds,
                    &proof
                )),
                "an unbounded source input does not become nonnegative when its factor is one"
            );
        }
        let negative = constraint(multiply(constant_expression(&Q::one().neg()), expression));
        assert!(!established(check_implication(
            &[],
            &negative,
            &[],
            &bounds,
            &proof
        )));
    }
}
