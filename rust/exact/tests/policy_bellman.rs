use exact::amount::{Rounding, ScalarExpr};
use exact::conservation::{Occurrence, PostingTerm};
use exact::fee_expression::{
    CumulativeFeeTotalsExpressions, FeeFillExpressions, compile_cumulative_fee_cap,
    multiply_expression,
};
use exact::num::{PosQ, Q};
use exact::opt::Opt;
use exact::policy_bellman::{BellmanDirection, build_bellman_residual, event_substitution};
use exact::policy_interval::interval_singleton;
use exact::policy_invariant::{
    InvariantEvent, InvariantProgram, StateConstraint, event_update, transition_constraint,
};
use exact::policy_operator::{
    SymbolicPath, SymbolicPosting, SymbolicTransition, constant_expression, subtract_expression,
};
use exact::policy_residual::{LogTerm, PolicyResidual, residual_interval};

fn q(text: &str) -> Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None).expect("exact decimal")
}
fn positive(text: &str) -> PosQ {
    match q(text) {
        Q::Of {
            sign: exact::num::Sign::Pos,
            size,
        } => size,
        Q::Zero
        | Q::Of {
            sign: exact::num::Sign::Neg,
            ..
        } => panic!("positive quantum"),
    }
}
fn some<T>(value: Opt<T>) -> T {
    match value {
        Opt::Some { value } => value,
        Opt::None => panic!("well-formed original source event"),
    }
}
fn input(index: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name: index }
}
fn zero_bias() -> PolicyResidual {
    PolicyResidual {
        scalar: constant_expression(&Q::zero()),
        logarithms: Vec::new(),
    }
}
fn exact_initial(values: &[Q]) -> Vec<StateConstraint> {
    let mut constraints = Vec::new();
    for (index, value) in values.iter().enumerate() {
        let mut coefficients = vec![Q::zero(); values.len()];
        coefficients[index] = Q::one();
        constraints.push(StateConstraint {
            coefficients: coefficients.clone(),
            remainder: constant_expression(&value.neg()),
        });
        coefficients[index] = Q::one().neg();
        constraints.push(StateConstraint {
            coefficients,
            remainder: constant_expression(value),
        });
    }
    constraints
}
fn eval(expression: &ScalarExpr<usize>, values: &[Q]) -> Q {
    expression.eval(&Occurrence {
        id: 0,
        inputs: values.to_vec(),
    })
}
fn posting(id: u64, amount: ScalarExpr<usize>) -> SymbolicPosting {
    SymbolicPosting {
        occurrence_id: id,
        occurs: constant_expression(&Q::one()),
        term: PostingTerm {
            id,
            input_count: 1,
            expression: input(0),
        },
        inputs: vec![amount],
    }
}

/// The retained execution supplies quantity, price and its original issuer-assessed fee.
/// The published cumulative cap is checked separately and does not allocate that fee.
/// Capital and elapsed time are algebraic control inputs, not a funded live-policy claim.
fn retained_execution() -> (InvariantProgram, Vec<Q>, Q) {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/rest_portfolio_activities.json"
    ))
    .expect("original native activity");
    let execution = &fixture["payload"]["activities"]
        .as_array()
        .expect("activities")
        .iter()
        .find(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
        .expect("retained execution")["trade"]["aggressorExecution"];
    let quantity = q(execution["lastShares"].as_str().expect("native quantity"));
    let price = q(execution["lastPx"]["value"].as_str().expect("native price"));
    let charged = q(execution["commissionNotionalCollected"]["value"]
        .as_str()
        .expect("native fee"));
    let source: serde_json::Value =
        serde_json::from_slice(include_bytes!("../../../rows/sources/polymarket-us.json"))
            .expect("original source declaration");
    let terms = source["terms"].as_array().expect("declared terms");
    let fee = terms
        .iter()
        .find(|term| term["id"] == "pmus.taker_fee_api_straight")
        .expect("source API coefficient");
    let fold = terms
        .iter()
        .find(|term| term["id"] == "pmus.order_fee_fold")
        .expect("source rounding");
    assert_eq!(fold["rule"]["rounding"].as_str(), Some("half_even"));
    assert_eq!(
        fold["rule"]["empirical_buy_per_price_level"].as_bool(),
        Some(false)
    );
    let assessment = terms
        .iter()
        .find(|term| term["id"] == "pmus.execution_fee_assessment")
        .expect("original execution assessment authority");
    assert_eq!(
        assessment["rule"]["inputs"],
        serde_json::json!(["assessed_fee"])
    );
    assert_eq!(
        assessment["rule"]["expression"],
        serde_json::json!({"neg":{"input":"assessed_fee"}})
    );
    let fee = some(compile_cumulative_fee_cap(
        &q(fee["rule"]["rate"]["value"]
            .as_str()
            .expect("declared rate")),
        Rounding::HalfEven,
        &positive(fold["rule"]["quantum"].as_str().expect("declared quantum")),
        &Q::one(),
        &FeeFillExpressions {
            quantity: input(4),
            yes_price: input(5),
            outlay_price: input(5),
        },
        &CumulativeFeeTotalsExpressions {
            raw: input(2),
            collected: input(3),
        },
        &input(7),
    ));
    let principal = ScalarExpr::Neg {
        a: Box::new(multiply_expression(&input(4), &input(5))),
    };
    let fee_debit = SymbolicPosting {
        occurrence_id: 2,
        occurs: constant_expression(&Q::one()),
        term: PostingTerm {
            id: 2,
            input_count: 1,
            expression: ScalarExpr::Neg {
                a: Box::new(input(0)),
            },
        },
        inputs: vec![fee.fee.charge],
    };
    let program = InvariantProgram {
        dimension: 8,
        state: vec![0, 1, 2, 3],
        initial: exact_initial(&[q("100"), Q::zero(), Q::zero(), Q::zero()]),
        bounds: vec![Opt::None; 8],
        premises: Vec::new(),
        events: vec![InvariantEvent {
            updated: vec![0, 1, 2, 3],
            transition: SymbolicTransition {
                constraints: fee.fee.domain,
                elapsed: input(6),
                coordinates: vec![
                    SymbolicPath {
                        opening: input(0),
                        postings: vec![posting(1, principal), fee_debit],
                    },
                    SymbolicPath {
                        opening: input(1),
                        postings: vec![posting(3, input(4))],
                    },
                    SymbolicPath {
                        opening: input(2),
                        postings: vec![posting(4, subtract_expression(&fee.next_raw, &input(2)))],
                    },
                    SymbolicPath {
                        opening: input(3),
                        postings: vec![posting(
                            5,
                            subtract_expression(&fee.next_collected, &input(3)),
                        )],
                    },
                ],
            },
            cash: Vec::new(),
        }],
        // This explicit functional includes inventory; the constructor may not replace it
        // with cash. Production source valuation is bound separately by the native operator.
        wealth: StateConstraint {
            coefficients: vec![Q::one(), price.clone(), Q::zero(), Q::zero()],
            remainder: constant_expression(&Q::zero()),
        },
    };
    let values = vec![
        q("100"),
        Q::zero(),
        Q::zero(),
        Q::zero(),
        quantity,
        price,
        q("17"),
        charged.clone(),
    ];
    assert!(
        program.events[0]
            .transition
            .constraints
            .iter()
            .all(|condition| !eval(condition, &values).is_negative()),
        "the original assessed fee also satisfies the separately declared support cap"
    );
    (program, values, charged)
}

#[test]
fn original_fill_fee_and_inventory_enter_one_source_wealth_successor() {
    let (program, values, charged) = retained_execution();
    let successor = some(event_substitution(&program, 0));
    assert!(eval(&successor[1], &values) == values[4]);
    assert!(eval(&successor[3], &values) == charged);
    let expected_cash = values[0].sub(&values[4].mul(&values[5])).sub(&charged);
    assert!(eval(&successor[0], &values) == expected_cash);
    for (index, expression) in successor.iter().enumerate().skip(4) {
        assert!(
            *expression == input(index),
            "world coordinates keep the same joint identity"
        );
    }
    let lower = some(build_bellman_residual(
        &program,
        0,
        &zero_bias(),
        &Q::zero(),
        BellmanDirection::Lower,
        &[],
        &[],
    ));
    assert!(eval(&lower.logarithms[0].argument, &values) == values[0].sub(&charged));
    assert!(eval(&lower.logarithms[1].argument, &values) == values[0]);
    let bounds: Vec<_> = values
        .iter()
        .map(|value| Opt::Some {
            value: interval_singleton(value),
        })
        .collect();
    let lower_interval = some(residual_interval(&lower, &bounds, 12));
    assert!(
        lower_interval.upper.is_negative(),
        "the actual positive fee cannot become profitable growth"
    );
    let upper = some(build_bellman_residual(
        &program,
        0,
        &zero_bias(),
        &Q::zero(),
        BellmanDirection::Upper,
        &[],
        &[],
    ));
    assert!(
        some(residual_interval(&upper, &bounds, 12))
            .lower
            .is_positive()
    );
}

#[test]
fn bias_time_and_moments_use_the_same_native_successor_and_prescribed_signs() {
    let (program, values, charged) = retained_execution();
    let bias = PolicyResidual {
        scalar: input(1),
        logarithms: vec![LogTerm {
            coefficient: q("2"),
            argument: input(0),
        }],
    };
    let features = [subtract_expression(
        &input(4),
        &constant_expression(&q("2")),
    )];
    let lower = some(build_bellman_residual(
        &program,
        0,
        &bias,
        &q("0.01"),
        BellmanDirection::Lower,
        &features,
        &[q("3")],
    ));
    let expected = values[4]
        .sub(&q("0.01").mul(&values[6]))
        .sub(&q("3").mul(&values[4].sub(&q("2"))));
    assert!(eval(&lower.scalar, &values) == expected);
    assert_eq!(lower.logarithms.len(), 4);
    assert!(lower.logarithms[2].coefficient == q("2"));
    assert!(lower.logarithms[3].coefficient == q("-2"));
    let cash = values[0].sub(&values[4].mul(&values[5])).sub(&charged);
    assert!(eval(&lower.logarithms[2].argument, &values) == cash);
    assert!(eval(&lower.logarithms[3].argument, &values) == values[0]);
    let upper = some(build_bellman_residual(
        &program,
        0,
        &bias,
        &q("0.01"),
        BellmanDirection::Upper,
        &features,
        &[q("3")],
    ));
    assert!(
        eval(&upper.scalar, &values).sub(&eval(&lower.scalar, &values))
            == q("0.02").mul(&values[6])
    );
    assert!(upper.logarithms[0].coefficient == Q::one().neg());
    assert!(upper.logarithms[1].coefficient == Q::one());
}

#[test]
fn future_information_negative_duals_and_undeclared_world_inputs_are_refused() {
    let (mut program, _, _) = retained_execution();
    let build = |program: &InvariantProgram,
                 bias: &PolicyResidual,
                 features: &[ScalarExpr<usize>],
                 multipliers: &[Q]| {
        build_bellman_residual(
            program,
            0,
            bias,
            &Q::zero(),
            BellmanDirection::Lower,
            features,
            multipliers,
        )
    };
    assert!(matches!(
        build(
            &program,
            &PolicyResidual {
                scalar: input(4),
                logarithms: Vec::new()
            },
            &[],
            &[]
        ),
        Opt::None
    ));
    assert!(matches!(
        build(
            &program,
            &PolicyResidual {
                scalar: input(0),
                logarithms: vec![LogTerm {
                    coefficient: Q::zero(),
                    argument: input(4)
                }]
            },
            &[],
            &[]
        ),
        Opt::None
    ));
    assert!(matches!(
        build(&program, &zero_bias(), &[input(4)], &[]),
        Opt::None
    ));
    assert!(matches!(
        build(&program, &zero_bias(), &[input(4)], &[Q::one().neg()]),
        Opt::None
    ));
    assert!(matches!(
        build(
            &program,
            &zero_bias(),
            &[input(program.dimension)],
            &[Q::one()]
        ),
        Opt::None
    ));
    program.events[0].transition.elapsed = input(program.dimension);
    assert!(matches!(build(&program, &zero_bias(), &[], &[]), Opt::None));
    program.events[0].transition.elapsed = input(6);
    program.events[0].transition.coordinates[0].postings[0].inputs[0] = input(program.dimension);
    assert!(matches!(event_substitution(&program, 0), Opt::None));
}

#[test]
fn the_shared_event_map_checks_identity_without_promoting_lookups_into_control_state() {
    let transition = SymbolicTransition {
        constraints: Vec::new(),
        elapsed: input(2),
        coordinates: vec![SymbolicPath {
            opening: input(1),
            postings: vec![posting(1, input(2))],
        }],
    };
    let update = some(event_update(3, &[1], &transition));
    assert_eq!(update.increments[0].coordinate, 1);
    assert!(eval(&update.increments[0].delta, &[q("4"), q("5"), q("6")]) == q("6"));
    let constraint = StateConstraint {
        coefficients: vec![Q::one()],
        remainder: constant_expression(&Q::zero()),
    };
    assert!(
        matches!(
            transition_constraint(3, &[0], &[1], &transition, &constraint),
            Opt::None
        ),
        "a future lookup coordinate is not an observable global-state coordinate"
    );
    let mut bad = transition.clone();
    bad.coordinates[0].opening = input(0);
    assert!(matches!(event_update(3, &[1], &bad), Opt::None));
    bad = transition.clone();
    bad.coordinates.push(bad.coordinates[0].clone());
    assert!(matches!(event_update(3, &[1, 1], &bad), Opt::None));
    assert!(matches!(event_update(1, &[1], &transition), Opt::None));
}
