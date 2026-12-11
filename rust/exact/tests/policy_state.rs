use exact::amount::ScalarExpr;
use exact::certificate::Verdict;
use exact::conservation::Occurrence;
use exact::num::Q;
use exact::opt::Opt;
use exact::policy_invariant::{check_implication, implication_residual, ImplicationProof};
use exact::policy_operator::{add_expression, constant_expression, subtract_expression};
use exact::policy_state::state_form;

fn q(text: &str) -> Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None)
        .expect("exact control amount")
}
fn input(name: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name }
}
fn product(a: ScalarExpr<usize>, b: ScalarExpr<usize>) -> ScalarExpr<usize> {
    ScalarExpr::Mul {
        a: Box::new(a),
        b: Box::new(b),
    }
}

#[test]
fn original_cash_and_liability_coordinates_cancel_without_a_wealth_ceiling() {
    let expression = subtract_expression(&input(0), &input(1));
    let state = [0, 1];
    let form = state_form(&state, &expression);
    assert!(form.coefficients == vec![Q::one(), Q::one().neg()]);
    assert!(matches!(
        check_implication(
            &state,
            &form,
            std::slice::from_ref(&form),
            &[Opt::None, Opt::None],
            &ImplicationProof::Region {
                multipliers: vec![Q::one()]
            },
        ),
        Verdict::Established { .. }
    ));
    assert!(!matches!(
        check_implication(
            &state,
            &form,
            &[],
            &[Opt::None, Opt::None],
            &ImplicationProof::Region {
                multipliers: vec![]
            },
        ),
        Verdict::Established { .. }
    ));
}

#[test]
fn state_form_preserves_shared_nonlinear_fill_and_price_inputs() {
    let expression = add_expression(
        &product(constant_expression(&q("-0.57")), input(0)),
        &product(input(1), input(2)),
    );
    let state = [0, 1];
    let form = state_form(&state, &expression);
    assert!(form.coefficients == vec![q("-0.57"), Q::zero()]);
    let Opt::Some { value: restored } = implication_residual(&state, &form, &[], &[]) else {
        panic!("the exact state form has the original dimension");
    };
    for values in [
        vec![q("2.5"), q("-2.5"), q("0.57")],
        vec![q("1000000000000"), q("0.000001"), q("0.999999")],
    ] {
        let env = Occurrence {
            id: 1,
            inputs: values,
        };
        assert!(expression.eval(&env) == restored.eval(&env));
    }
    assert!(!matches!(
        check_implication(
            &state,
            &state_form(&state, &product(input(1), input(2))),
            &[],
            &[Opt::None, Opt::None, Opt::None],
            &ImplicationProof::Region {
                multipliers: vec![]
            },
        ),
        Verdict::Established { .. }
    ));
}

#[test]
fn conditional_source_value_remains_the_original_conditional_expression() {
    let expression = ScalarExpr::IfLe {
        a: Box::new(input(1)),
        b: Box::new(constant_expression(&Q::zero())),
        when_le: Box::new(input(0)),
        otherwise: Box::new(product(input(0), input(1))),
    };
    let form = state_form(&[0], &expression);
    assert!(form.coefficients == vec![Q::zero()]);
    assert!(form.remainder == expression);
}
