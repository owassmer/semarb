use exact::amount::{Rounding, ScalarExpr};
use exact::certificate::Verdict;
use exact::conservation::{Occurrence, sum_postings};
use exact::fee_expression::{
    CumulativeFeeStateExpressions, CumulativeFeeTotalsExpressions, FeeFillExpressions,
    compile_accumulator_fee, compile_cumulative_fee, compile_cumulative_fee_cap,
    compile_execution_fee, compile_rebate, compile_ticket_assessment,
};
use exact::fee_group::{accumulator_group_total, check_accumulator_group_fee_postings};
use exact::fees::{
    AccumulatorFillTerm, FeeSchedule, FeeTier, FillTerm, accumulator_fill_step,
    eval_accumulator_fill_fees, eval_cumulative_cap_order_fees,
};
use exact::num::{PosQ, Q};
use exact::opt::Opt;
use exact::policy_operator::constant_expression;

fn q(text: &str) -> Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None).expect("exact decimal")
}

fn quantum(text: &str) -> PosQ {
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
        Opt::None => panic!("valid source law"),
    }
}

fn input(index: usize) -> ScalarExpr<usize> {
    ScalarExpr::Input { name: index }
}

fn eval(expression: &ScalarExpr<usize>, values: &[Q]) -> Q {
    expression.eval(&Occurrence {
        id: 0,
        inputs: values.to_vec(),
    })
}

fn fill_expressions() -> FeeFillExpressions {
    FeeFillExpressions {
        quantity: input(0),
        yes_price: input(1),
        outlay_price: input(2),
    }
}

fn fill(quantity: &str, price: &str, outlay: &str, rate: &str) -> AccumulatorFillTerm {
    AccumulatorFillTerm {
        fill: FillTerm {
            qty: q(quantity),
            yes_price: q(price),
            outlay_price: q(outlay),
        },
        rate: q(rate),
        trade_rounding: Rounding::Up,
        trade_quantum: quantum("0.0001"),
    }
}

#[test]
fn retained_native_maker_fills_use_the_same_symbolic_quantity_and_accumulator() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_fills.json"
    ))
    .expect("original retained response");
    let mut native: Vec<_> = fixture["payload"]["fills"]
        .as_array()
        .expect("native fills")
        .iter()
        .collect();
    native.sort_by_key(|row| row["created_time"].as_str().expect("native full timestamp"));
    let balance = quantum("0.0001");
    let trade = quantum("0.000001");
    let expression = some(compile_accumulator_fee(
        &Q::zero(),
        Rounding::Up,
        &trade,
        &balance,
        &Q::one(),
        &fill_expressions(),
        &input(3),
    ));
    let mut carry = Q::zero();
    let mut terms = Vec::new();
    let mut recorded = Vec::new();
    for row in native {
        assert_eq!(row["is_taker"], false);
        let term = AccumulatorFillTerm {
            fill: FillTerm {
                qty: q(row["count_fp"].as_str().expect("native quantity")),
                yes_price: q(row["yes_price_dollars"].as_str().expect("native yes price")),
                outlay_price: q(row["yes_price_dollars"].as_str().expect("native outlay")),
            },
            rate: Q::zero(),
            trade_rounding: Rounding::Up,
            trade_quantum: trade.clone(),
        };
        let values = [
            term.fill.qty.clone(),
            term.fill.yes_price.clone(),
            term.fill.outlay_price.clone(),
            carry.clone(),
        ];
        let (next, charged) = some(accumulator_fill_step(&term, &balance, &Q::one(), &carry));
        assert!(eval(&expression.fee.charge, &values) == charged);
        assert!(eval(&expression.next_accumulated, &values) == next);
        assert!(
            expression
                .fee
                .domain
                .iter()
                .all(|condition| !eval(condition, &values).is_negative())
        );
        let actual = q(row["fee_cost"].as_str().expect("recorded native fee"));
        assert!(charged == actual);
        recorded.push(actual);
        terms.push(term);
        carry = next;
    }
    assert!(matches!(
        check_accumulator_group_fee_postings(&terms, &balance, &Q::one(), &recorded),
        Verdict::Established { .. }
    ));
    recorded[0] = recorded[0].add(&q("0.0001"));
    assert!(matches!(
        check_accumulator_group_fee_postings(&terms, &balance, &Q::one(), &recorded),
        Verdict::Refuted { .. }
    ));
}

#[test]
fn retained_native_cumulative_fee_matches_the_expression_at_its_actual_price() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/rest_portfolio_activities.json"
    ))
    .expect("retained native activity");
    let trade = &fixture["payload"]["activities"]
        .as_array()
        .expect("activities")
        .iter()
        .find(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
        .expect("native execution")["trade"];
    let execution = &trade["aggressorExecution"];
    let quantity = q(execution["lastShares"].as_str().expect("native quantity"));
    let price = q(execution["lastPx"]["value"].as_str().expect("native price"));
    let charged = q(execution["commissionNotionalCollected"]["value"]
        .as_str()
        .expect("native fee"));
    // The declared API coefficient is a different context from market.feeCoefficient.
    let source: serde_json::Value =
        serde_json::from_slice(include_bytes!("../../../rows/sources/polymarket-us.json"))
            .expect("retained source declaration");
    let law = source["terms"]
        .as_array()
        .expect("terms")
        .iter()
        .find(|term| term["id"] == "pmus.taker_fee_api_straight")
        .expect("API straight fee law");
    let rate = q(law["rule"]["rate"]["value"]
        .as_str()
        .expect("declared coefficient"));
    let fold = source["terms"]
        .as_array()
        .expect("terms")
        .iter()
        .find(|term| term["id"] == "pmus.order_fee_fold")
        .expect("published rounding rule");
    assert_eq!(fold["rule"]["rounding"].as_str(), Some("half_even"));
    let unit = quantum(
        fold["rule"]["quantum"]
            .as_str()
            .expect("source fee quantum"),
    );
    let state = CumulativeFeeStateExpressions {
        raw: input(3),
        collected: input(4),
        price_raw: input(5),
        price_rounded: input(6),
    };
    let expression = some(compile_cumulative_fee(
        &rate,
        Rounding::HalfEven,
        &unit,
        false,
        &Q::one(),
        &fill_expressions(),
        &state,
    ));
    let values = [
        quantity.clone(),
        price.clone(),
        price.clone(),
        Q::zero(),
        Q::zero(),
        Q::zero(),
        Q::zero(),
    ];
    let expected = some(eval_cumulative_cap_order_fees(
        &rate,
        Rounding::HalfEven,
        &unit,
        false,
        &[FillTerm {
            qty: quantity,
            yes_price: price.clone(),
            outlay_price: price,
        }],
        &Q::one(),
    ));
    assert!(expected[0] == charged);
    assert!(eval(&expression.fee.charge, &values) == charged);
    assert!(eval(&expression.next_collected, &values) == charged);

    let cap = some(compile_cumulative_fee_cap(
        &rate,
        Rounding::HalfEven,
        &unit,
        &Q::one(),
        &fill_expressions(),
        &CumulativeFeeTotalsExpressions {
            raw: input(3),
            collected: input(4),
        },
        &input(7),
    ));
    let mut cap_values = values.to_vec();
    cap_values.push(charged.clone());
    assert!(
        cap.fee
            .domain
            .iter()
            .all(|condition| !eval(condition, &cap_values).is_negative())
    );
    assert!(eval(&cap.fee.charge, &cap_values) == charged);
    assert!(eval(&cap.next_collected, &cap_values) == charged);
    assert!(eval(&cap.next_raw, &cap_values) == eval(&expression.next_raw, &values));
    cap_values[7] = eval(&cap.rounded_cap, &cap_values).add(&q("0.01"));
    assert!(
        cap.fee
            .domain
            .iter()
            .any(|condition| eval(condition, &cap_values).is_negative())
    );
    cap_values[7] = q("-0.01");
    assert!(
        cap.fee
            .domain
            .iter()
            .any(|condition| eval(condition, &cap_values).is_negative())
    );

    // A remaining cap is not permission to assess cash when no execution occurs.
    cap_values[0] = Q::zero();
    cap_values[3] = Q::one();
    cap_values[4] = Q::zero();
    cap_values[7] = q("0.01");
    assert!(
        cap.fee.domain[..cap.fee.domain.len() - 1]
            .iter()
            .all(|condition| !eval(condition, &cap_values).is_negative())
    );
    assert!(
        eval(
            cap.fee.domain.last().expect("native occurrence condition"),
            &cap_values
        )
        .is_negative()
    );
}

#[test]
fn a_role_change_preserves_carry_and_a_fractional_execution_uses_its_shared_expression() {
    let balance = quantum("0.01");
    let terms = [
        fill("1", "0.48", "0.48", "0.07"),
        fill("0.37", "0.5", "0.5", "0"),
        fill("1", "0.48", "0.48", "0.07"),
    ];
    let mut carry = Q::zero();
    let mut actual = Vec::new();
    for term in &terms {
        let expression = some(compile_accumulator_fee(
            &term.rate,
            term.trade_rounding,
            &term.trade_quantum,
            &balance,
            &Q::one(),
            &fill_expressions(),
            &input(3),
        ));
        let values = [
            term.fill.qty.clone(),
            term.fill.yes_price.clone(),
            term.fill.outlay_price.clone(),
            carry.clone(),
        ];
        let step = some(accumulator_fill_step(term, &balance, &Q::one(), &carry));
        assert!(eval(&expression.fee.charge, &values) == step.1);
        assert!(eval(&expression.next_accumulated, &values) == step.0);
        actual.push(step.1);
        carry = step.0;
    }
    let reset: Vec<_> = terms
        .iter()
        .map(|term| some(accumulator_fill_step(term, &balance, &Q::one(), &Q::zero())).1)
        .collect();
    assert!(
        actual != reset,
        "a role change must not restart order carry"
    );

    let mut shared = fill_expressions();
    shared.quantity = ScalarExpr::Mul {
        a: Box::new(input(0)),
        b: Box::new(input(4)),
    };
    let expression = some(compile_accumulator_fee(
        &q("0.07"),
        Rounding::Up,
        &quantum("0.0001"),
        &balance,
        &Q::one(),
        &shared,
        &input(3),
    ));
    let values = [q("0.25"), q("0.48"), q("0.48"), Q::zero(), q("1.48")];
    let term = fill("0.37", "0.48", "0.48", "0.07");
    assert!(
        eval(&expression.fee.charge, &values)
            == some(accumulator_fill_step(
                &term,
                &balance,
                &Q::one(),
                &Q::zero()
            ))
            .1
    );
}

#[test]
fn ticket_assessments_retain_one_obligation_across_arbitrary_interleavings() {
    let expression = some(compile_ticket_assessment(
        &q("2"),
        &input(0),
        &input(1),
        &input(2),
    ));
    let valid = |values: &[Q]| {
        expression
            .fee
            .domain
            .iter()
            .all(|condition| !eval(condition, values).is_negative())
    };
    let first = [q("0.4"), Q::zero(), q("0.75")];
    assert!(valid(&first));
    assert!(eval(&expression.next_paid, &first) == q("0.75"));
    assert!(eval(&expression.remaining, &first) == q("1.25"));
    let later = [q("8"), q("0.75"), q("1.25")];
    assert!(valid(&later));
    assert!(eval(&expression.remaining, &later).is_zero());
    assert!(!valid(&[q("8"), q("2"), q("0.01")]));
    assert!(!valid(&[Q::zero(), Q::zero(), q("0.01")]));
    assert!(matches!(
        compile_execution_fee(
            &FeeSchedule::FlatTicket { fee: q("2") },
            &input(0),
            &input(1),
            &input(2),
            &Q::one()
        ),
        Opt::None
    ));
}

#[test]
fn ordinary_compilation_rejects_invalid_later_tiers_and_retains_the_coverage_domain() {
    let schedule = |second| FeeSchedule::TieredNotional {
        tiers: vec![
            FeeTier {
                upper_notional: Opt::Some { value: q("10") },
                rate: q("0.01"),
            },
            FeeTier {
                upper_notional: Opt::Some { value: q("20") },
                rate: second,
            },
        ],
        rounding: Rounding::Up,
        quantum: quantum("0.01"),
    };
    assert!(matches!(
        compile_execution_fee(
            &schedule(q("-0.01")),
            &input(0),
            &input(1),
            &input(2),
            &Q::one()
        ),
        Opt::None
    ));
    let expression = some(compile_execution_fee(
        &schedule(q("0.02")),
        &input(0),
        &input(1),
        &input(2),
        &Q::one(),
    ));
    assert!(
        expression
            .domain
            .iter()
            .any(|condition| eval(condition, &[q("21"), Q::one(), Q::one()]).is_negative())
    );
    assert!(eval(&expression.charge, &[q("11"), Q::one(), Q::one()]) == q("0.22"));
    let negative = some(compile_execution_fee(
        &FeeSchedule::PerContract {
            rate: q("0.1"),
            rounding: Rounding::Up,
            quantum: quantum("0.01"),
        },
        &constant_expression(&q("-1")),
        &input(1),
        &input(2),
        &Q::one(),
    ));
    assert!(eval(&negative.domain[0], &[]).is_negative());
}

#[test]
fn group_total_is_permutation_invariant_only_when_the_rebate_cap_cannot_bind() {
    let balance = quantum("0.01");
    let terms = [
        fill("1", "0.48", "0.48", "0.07"),
        fill("2", "0.33", "0.33", "0.07"),
        fill("1", "0.62", "0.62", "0.07"),
    ];
    let aggregate = some(accumulator_group_total(&terms, &balance, &Q::one()));
    for order in [
        [0, 1, 2],
        [0, 2, 1],
        [1, 0, 2],
        [1, 2, 0],
        [2, 0, 1],
        [2, 1, 0],
    ] {
        let permuted: Vec<_> = order.iter().map(|index| terms[*index].clone()).collect();
        let charged = some(eval_accumulator_fill_fees(&permuted, &balance, &Q::one()));
        assert!(sum_postings(&charged) == aggregate);
        assert!(some(accumulator_group_total(&permuted, &balance, &Q::one())) == aggregate);
    }
    let mut charged = some(eval_accumulator_fill_fees(&terms, &balance, &Q::one()));
    charged[0] = charged[0].add(&q("0.001"));
    charged[1] = charged[1].sub(&q("0.001"));
    assert!(
        matches!(
            check_accumulator_group_fee_postings(&terms, &balance, &Q::one(), &charged),
            Verdict::Established { .. }
        ),
        "this theorem establishes the group total only"
    );
    assert!(
        matches!(
            exact::fee_posting::check_accumulator_fee_postings(
                &terms,
                &balance,
                &Q::one(),
                &charged
            ),
            Verdict::Refuted { .. }
        ),
        "individual charges remain a separate claim"
    );

    let limited = [fill("1", "0.5", "0.4", "0"), fill("4", "0.5", "0", "0.4")];
    assert!(matches!(
        accumulator_group_total(&limited, &quantum("1"), &Q::one()),
        Opt::None
    ));
    let forward = some(eval_accumulator_fill_fees(
        &limited,
        &quantum("1"),
        &Q::one(),
    ));
    let reverse = some(eval_accumulator_fill_fees(
        &[limited[1].clone(), limited[0].clone()],
        &quantum("1"),
        &Q::one(),
    ));
    assert!(
        sum_postings(&forward) != sum_postings(&reverse),
        "unqualified group summation would erase a real source-order dependence"
    );
}

#[test]
fn native_price_cells_survive_interleaved_prices_and_the_global_cap() {
    let rate = q("0.0695");
    let unit = quantum("0.01");
    let terms = [
        fill("0.5", "0.85", "0.85", "0.0695"),
        fill("0.25", "0.84", "0.84", "0.0695"),
        fill("0.75", "0.85", "0.85", "0.0695"),
    ];
    let state = CumulativeFeeStateExpressions {
        raw: input(3),
        collected: input(4),
        price_raw: input(5),
        price_rounded: input(6),
    };
    let expression = some(compile_cumulative_fee(
        &rate,
        Rounding::Up,
        &unit,
        true,
        &Q::one(),
        &fill_expressions(),
        &state,
    ));
    let mut levels = Vec::new();
    let mut raw = Q::zero();
    let mut collected = Q::zero();
    let fills: Vec<_> = terms.iter().map(|term| term.fill.clone()).collect();
    let expected = some(eval_cumulative_cap_order_fees(
        &rate,
        Rounding::Up,
        &unit,
        true,
        &fills,
        &Q::one(),
    ));
    for (index, fill) in fills.iter().enumerate() {
        let (price_raw, price_rounded) =
            match exact::fees::find_price_accum(&levels, &fill.yes_price) {
                Opt::Some { value } => (
                    levels[value].cum_raw.clone(),
                    levels[value].prev_rounded.clone(),
                ),
                Opt::None => (Q::zero(), Q::zero()),
            };
        let values = [
            fill.qty.clone(),
            fill.yes_price.clone(),
            fill.outlay_price.clone(),
            raw.clone(),
            collected.clone(),
            price_raw,
            price_rounded,
        ];
        assert!(eval(&expression.fee.charge, &values) == expected[index]);
        let increment = some(exact::fees::raw_quadratic_fee(
            &rate,
            &fill.qty,
            &fill.yes_price,
            &Q::one(),
        ));
        exact::fees::step_price_accum(
            &mut levels,
            &fill.yes_price,
            increment.clone(),
            Rounding::Up,
            &unit,
        );
        raw = raw.add(&increment);
        collected = collected.add(&expected[index]);
        let selected = some(exact::fees::find_price_accum(&levels, &fill.yes_price));
        assert!(eval(&expression.next_raw, &values) == raw);
        assert!(eval(&expression.next_collected, &values) == collected);
        assert!(eval(&expression.next_price_raw, &values) == levels[selected].cum_raw);
        assert!(eval(&expression.next_price_rounded, &values) == levels[selected].prev_rounded);
    }
    assert_eq!(
        levels.len(),
        2,
        "the native price key survives an intervening price"
    );
}

#[test]
fn rebate_compilation_preserves_the_source_assessment_group() {
    let unit = quantum("0.01");
    let expression = some(compile_rebate(
        &q("0.7"),
        Rounding::HalfEven,
        &unit,
        &input(0),
    ));
    let aggregate = eval(&expression.charge, &[q("0.02")]);
    assert!(
        aggregate
            == some(exact::fees::eval_rebate(
                &q("0.02"),
                &q("0.7"),
                Rounding::HalfEven,
                &unit
            ))
    );
    let wrongly_separated =
        eval(&expression.charge, &[q("0.01")]).add(&eval(&expression.charge, &[q("0.01")]));
    assert!(
        aggregate != wrongly_separated,
        "a daily aggregate rebate cannot silently become a separately rounded rebate per fill"
    );
    assert!(eval(&expression.domain[0], &[q("-0.01")]).is_negative());
    assert!(matches!(
        compile_rebate(&q("1.01"), Rounding::HalfEven, &unit, &input(0)),
        Opt::None
    ));
}
