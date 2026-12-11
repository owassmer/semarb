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
