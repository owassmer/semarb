//! Actual reduced exchange captures supply the quantities, prices, cash, and positions below.
//! Counterfactual changes are explicitly negative controls, not additional exchange evidence.

use std::fs::File;
use std::path::Path;

use exact::amount::ScalarExpr;
use exact::certificate::{RejectReason, Verdict, WitnessKind};
use exact::conservation::{
    binary_execution_claim, check_cash_path, check_continuation_transition, check_explained,
    explained_from, explained_posting, explained_statement,
    check_posting_term, check_principal_claim, claim_after, claim_value, compare_amounts,
    releasable_after_reconciliation, remaining_commitment, sum_postings, unsettled_cash,
    ClaimPosition, Coordinate, Occurrence, PostingTerm, TermPosting,
};
use exact::decimal::{read, Exponents};
use exact::num::Q;
use flate2::read::GzDecoder;
use serde_json::Value;

fn q(s: &str) -> Q {
    read(s.as_bytes(), Exponents::None).expect("recorded exact decimal")
}
fn value(v: &Value) -> Q {
    if let Some(s) = v.as_str() {
        q(s)
    } else {
        q(&v.to_string())
    }
}
fn records() -> Vec<Value> {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/exchange_truth/pmus_activities.json.gz");
    serde_json::from_reader(GzDecoder::new(File::open(p).expect("retained capture")))
        .expect("retained capture JSON")
}
fn input(n: usize) -> Box<ScalarExpr<usize>> {
    Box::new(ScalarExpr::Input { name: n })
}
fn principal_term(id: u64, intent: &str) -> PostingTerm {
    let (buy, short) = match intent {
        "ORDER_INTENT_BUY_LONG" => (true, false),
        "ORDER_INTENT_BUY_SHORT" => (true, true),
        "ORDER_INTENT_SELL_LONG" => (false, false),
        "ORDER_INTENT_SELL_SHORT" => (false, true),
        _ => panic!("undeclared intent"),
    };
    let price = if short {
        Box::new(ScalarExpr::Add {
            a: Box::new(ScalarExpr::Const { value: Q::one() }),
            b: Box::new(ScalarExpr::Neg { a: input(1) }),
        })
    } else {
        input(1)
    };
    let notional = ScalarExpr::Mul {
        a: input(0),
        b: price,
    };
    let expression = if buy {
        ScalarExpr::Neg {
            a: Box::new(notional),
        }
    } else {
        notional
    };
    PostingTerm {
        id,
        input_count: 2,
        expression,
    }
}

#[test]
fn real_pmus_execution_principals_are_reproduced_from_quantity_and_price() {
    let mut count = 0;
    let mut separate_fees = 0;
    for a in records() {
        if a["type"] != "ACTIVITY_TYPE_TRADE" {
            continue;
        }
        let t = &a["trade"];
        let aggressor = t["isAggressor"].as_bool().expect("aggressor");
        let execution = &t[if aggressor {
            "aggressorExecution"
        } else {
            "passiveExecution"
        }];
        let intent = t[if aggressor { "aggressor" } else { "passive" }]["intent"]
            .as_str()
            .expect("intent");
        let cost = value(&t["cost"]["value"]);
        let fee = value(&execution["commissionNotionalCollected"]["value"]);
        let posted = match intent {
            "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT" => cost.sub(&fee).neg(),
            "ORDER_INTENT_SELL_LONG" | "ORDER_INTENT_SELL_SHORT" => cost.add(&fee),
            _ => panic!("undeclared intent"),
        };
        let occurrence = Occurrence {
            id: 7,
            inputs: vec![value(&t["qtyDecimal"]), value(&t["price"]["value"])],
        };
        let term = principal_term(11, intent);
        let posting = TermPosting {
            occurrence_id: 7,
            term_id: 11,
            amount: posted.clone(),
        };
        assert!(
            matches!(check_posting_term(&posting, &occurrence, &term),
            Verdict::Established { checked } if checked == posted),
            "execution {}",
            execution["id"]
        );
        let native_quantity = value(&t["qtyDecimal"]);
        let (cash_direction, position_direction, no_contract, signed_quantity, entitlement) =
            match intent {
                "ORDER_INTENT_BUY_LONG" => (
                    q("-1"),
                    Q::one(),
                    Q::zero(),
                    native_quantity.clone(),
                    Q::zero(),
                ),
                "ORDER_INTENT_SELL_LONG" => (
                    Q::one(),
                    q("-1"),
                    Q::zero(),
                    native_quantity.neg(),
                    Q::zero(),
                ),
                "ORDER_INTENT_BUY_SHORT" => (
                    q("-1"),
                    q("-1"),
                    Q::one(),
                    native_quantity.neg(),
                    native_quantity.clone(),
                ),
                "ORDER_INTENT_SELL_SHORT" => (
                    Q::one(),
                    Q::one(),
                    Q::one(),
                    native_quantity.clone(),
                    native_quantity.neg(),
                ),
                _ => panic!("undeclared intent"),
            };
        let expected = match binary_execution_claim(
            &native_quantity,
            &cash_direction,
            &position_direction,
            &no_contract,
            &Q::one(),
        ) {
            Verdict::Established { checked } => checked,
            Verdict::Refuted { .. } | Verdict::Rejected { .. } => {
                panic!("native execution roles must define their claim")
            }
        };
        assert!(expected.quantity == signed_quantity && expected.cash_entitlement == entitlement);
        assert!(matches!(
            check_principal_claim(&posting, &occurrence, &term, 1, &expected),
            Verdict::Established { checked }
                if checked.quantity == signed_quantity && checked.cash_entitlement == entitlement
        ));
        // The position quantity is a separate native coordinate, not a fitted coefficient.
        let wrong_quantity = ClaimPosition {
            quantity: signed_quantity.add(&q("0.0001")),
            cash_entitlement: entitlement.clone(),
        };
        assert!(matches!(
            check_principal_claim(&posting, &occurrence, &term, 1, &wrong_quantity),
            Verdict::Refuted { kind: WitnessKind::PostingTermMismatch, violation, .. }
                if violation == q("0.0001")
        ));
        for (occurrence_id, term_id) in [(8, term.id), (occurrence.id, 12)] {
            let changed_identity = TermPosting {
                occurrence_id,
                term_id,
                amount: posted.clone(),
            };
            assert!(matches!(
                check_principal_claim(&changed_identity, &occurrence, &term, 1, &expected),
                Verdict::Rejected {
                    reason: RejectReason::PostingTermMissing
                }
            ));
        }
        if !fee.is_zero() {
            assert!(
                !fee.is_negative(),
                "these retained executions have charges, not fee rebates"
            );
            // Deliberately misclassify the actual fee as principal. The corrupted affine law
            // fits the actual total cash debit/credit and its quote slope still fits quantity.
            // It must not turn the fee into a contract entitlement, even with matching cash.
            let total_cost_law = PostingTerm {
                id: term.id,
                input_count: term.input_count,
                expression: ScalarExpr::Add {
                    a: Box::new(term.expression.clone()),
                    b: Box::new(ScalarExpr::Const { value: fee.neg() }),
                },
            };
            let total_cash = TermPosting {
                amount: posted.sub(&fee),
                ..posting.clone()
            };
            assert!(matches!(
                check_posting_term(&total_cash, &occurrence, &total_cost_law),
                Verdict::Established { .. }
            ));
            assert!(
                matches!(check_principal_claim(&total_cash, &occurrence, &total_cost_law, 1, &expected),
                Verdict::Refuted { kind: WitnessKind::PostingTermMismatch, violation, .. }
                    if violation == fee)
            );
            separate_fees += 1;
        }
        // Known no: either sign of a one-ten-thousandth error must fail, even if cash remains positive.
        for delta in [q("0.0001"), q("-0.0001")] {
            let changed = TermPosting {
                amount: posted.add(&delta),
                ..posting.clone()
            };
            assert!(matches!(check_posting_term(&changed, &occurrence, &term),
                Verdict::Refuted { kind: WitnessKind::PostingTermMismatch, violation, .. }
                    if violation == q("0.0001")));
        }
        let wrong_cause = TermPosting {
            occurrence_id: 8,
            ..posting
        };
        assert!(matches!(
            check_posting_term(&wrong_cause, &occurrence, &term),
            Verdict::Rejected {
                reason: RejectReason::PostingTermMissing
            }
        ));
        count += 1;
    }
    assert_eq!(count, 1258);
    assert_eq!(separate_fees, 239);
}

#[test]
fn nonlinear_principal_cannot_be_established_by_two_endpoint_prices() {
    let a = records()
        .into_iter()
        .find(|a| {
            if a["type"] != "ACTIVITY_TYPE_TRADE" {
                return false;
            }
            let t = &a["trade"];
            let side = if t["isAggressor"].as_bool().expect("aggressor") {
                "aggressor"
            } else {
                "passive"
            };
            t[side]["intent"] == "ORDER_INTENT_BUY_LONG"
        })
        .expect("retained long execution");
    let t = &a["trade"];
    let quantity = value(&t["qtyDecimal"]);
    let price = value(&t["price"]["value"]);
    let expected = ClaimPosition {
        quantity: quantity.clone(),
        cash_entitlement: Q::zero(),
    };
    let linear = principal_term(11, "ORDER_INTENT_BUY_LONG");
    // Deliberately corrupt the governing principal by p(p-1). It agrees at both endpoints,
    // including the fitted quantity, but is not the price of that linear contract claim.
    let nonlinear = PostingTerm {
        id: linear.id,
        input_count: 2,
        expression: ScalarExpr::Add {
            a: Box::new(linear.expression.clone()),
            b: Box::new(ScalarExpr::Mul {
                a: input(1),
                b: Box::new(ScalarExpr::Add {
                    a: input(1),
                    b: Box::new(ScalarExpr::Const { value: q("-1") }),
                }),
            }),
        },
    };
    for endpoint in [Q::zero(), Q::one()] {
        let occurrence = Occurrence {
            id: 7,
            inputs: vec![quantity.clone(), endpoint.clone()],
        };
        let posting = TermPosting {
            occurrence_id: occurrence.id,
            term_id: linear.id,
            amount: quantity.mul(&endpoint).neg(),
        };
        assert!(matches!(
            check_posting_term(&posting, &occurrence, &linear),
            Verdict::Established { .. }
        ));
        assert!(matches!(
            check_posting_term(&posting, &occurrence, &nonlinear),
            Verdict::Established { .. }
        ));
        assert!(matches!(
            check_principal_claim(&posting, &occurrence, &nonlinear, 1, &expected),
            Verdict::Rejected {
                reason: RejectReason::InvalidBasis
            }
        ));
    }
    let curvature = price.mul(&price.sub(&Q::one()));
    assert!(
        !curvature.is_zero(),
        "the retained quote must distinguish the two laws"
    );
    let occurrence = Occurrence {
        id: 7,
        inputs: vec![quantity.clone(), price.clone()],
    };
    let changed = TermPosting {
        occurrence_id: occurrence.id,
        term_id: nonlinear.id,
        amount: quantity.mul(&price).neg().add(&curvature),
    };
    assert!(matches!(
        check_posting_term(&changed, &occurrence, &nonlinear),
        Verdict::Established { .. }
    ));
    assert!(matches!(
        check_principal_claim(&changed, &occurrence, &nonlinear, 1, &expected),
        Verdict::Rejected {
            reason: RejectReason::InvalidBasis
        }
    ));
}

#[test]
fn binary_claim_roles_reject_undeclared_domains_and_inconsistent_directions() {
    let a = records()
        .into_iter()
        .find(|a| a["type"] == "ACTIVITY_TYPE_TRADE")
        .expect("retained native quantity");
    let quantity = value(&a["trade"]["qtyDecimal"]);
    assert!(!quantity.is_zero() && !quantity.is_negative());
    // These are invalid interpretations of a retained quantity, not new exchange observations.
    // A flag is an exhaustive native role, not an arbitrary multiplier or a sign heuristic.
    for (native_quantity, cash_direction, position_direction, no_contract, payout) in [
        (quantity.neg(), q("-1"), Q::one(), Q::zero(), Q::one()),
        (quantity.clone(), Q::zero(), Q::one(), Q::zero(), Q::one()),
        (quantity.clone(), q("-2"), Q::one(), Q::zero(), Q::one()),
        (quantity.clone(), q("-1"), Q::zero(), Q::zero(), Q::one()),
        (quantity.clone(), q("-1"), q("2"), Q::zero(), Q::one()),
        (quantity.clone(), q("-1"), Q::one(), q("-1"), Q::one()),
        (quantity.clone(), q("-1"), Q::one(), q("2"), Q::one()),
        (quantity.clone(), q("-1"), q("-1"), Q::zero(), Q::one()),
        (quantity.clone(), q("-1"), Q::one(), Q::one(), Q::one()),
        (quantity.clone(), q("-1"), Q::one(), Q::zero(), Q::zero()),
        (quantity, q("-1"), Q::one(), Q::zero(), q("-1")),
    ] {
        assert!(matches!(
            binary_execution_claim(
                &native_quantity,
                &cash_direction,
                &position_direction,
                &no_contract,
                &payout
            ),
            Verdict::Rejected { .. }
        ));
    }
}

#[test]
fn native_claim_payoffs_and_recorded_principal_cash_agree() {
    let mut counts = [0; 4];
    for a in records() {
        if a["type"] != "ACTIVITY_TYPE_TRADE" {
            continue;
        }
        let t = &a["trade"];
        let side = if t["isAggressor"].as_bool().expect("aggressor") {
            "aggressor"
        } else {
            "passive"
        };
        let execution = &t[format!("{side}Execution")];
        let quantity = value(&t["qtyDecimal"]);
        let price = value(&t["price"]["value"]);
        let cost = value(&t["cost"]["value"]);
        let fee = value(&execution["commissionNotionalCollected"]["value"]);
        let (index, buy, short) = match t[side]["intent"].as_str().expect("intent") {
            "ORDER_INTENT_BUY_LONG" => (0, true, false),
            "ORDER_INTENT_SELL_LONG" => (1, false, false),
            "ORDER_INTENT_BUY_SHORT" => (2, true, true),
            "ORDER_INTENT_SELL_SHORT" => (3, false, true),
            _ => panic!("undeclared native intent"),
        };
        let signed_quantity = if buy {
            quantity.clone()
        } else {
            quantity.neg()
        };
        let change = if short {
            ClaimPosition {
                quantity: signed_quantity.neg(),
                cash_entitlement: signed_quantity,
            }
        } else {
            ClaimPosition {
                quantity: signed_quantity,
                cash_entitlement: Q::zero(),
            }
        };
        let principal_cash = if buy {
            cost.sub(&fee).neg()
        } else {
            cost.add(&fee)
        };
        assert!(claim_value(&change, &price).add(&principal_cash).is_zero());

        // Independently evaluate the exchange's long/NO payout at both resolution outcomes.
        // The observed principal above also checks an interior price, not just the endpoints.
        for payoff in [Q::zero(), Q::one()] {
            let native_unit = if short {
                Q::one().sub(&payoff)
            } else {
                payoff.clone()
            };
            let native_value = quantity.mul(&native_unit);
            let expected = if buy {
                native_value
            } else {
                native_value.neg()
            };
            assert!(claim_value(&change, &payoff) == expected);
            if short {
                let lost_entitlement = ClaimPosition {
                    quantity: change.quantity.clone(),
                    cash_entitlement: Q::zero(),
                };
                assert!(matches!(
                    compare_amounts(Coordinate::Cash, &claim_value(&lost_entitlement, &payoff), &expected),
                    Verdict::Refuted { kind: WitnessKind::CashResidual, violation, .. }
                        if violation == quantity
                ));
            }
        }
        counts[index] += 1;
    }
    assert_eq!(counts, [642, 607, 5, 4]);
}

#[test]
fn complementary_claims_keep_their_cash_entitlement_at_zero_net_quantity() {
    let mut controls = 0;
    for a in records() {
        if a["type"] != "ACTIVITY_TYPE_TRADE" {
            continue;
        }
        let t = &a["trade"];
        let side = if t["isAggressor"].as_bool().expect("aggressor") {
            "aggressor"
        } else {
            "passive"
        };
        if t[side]["intent"] != "ORDER_INTENT_BUY_SHORT" {
            continue;
        }
        let quantity = value(&t["qtyDecimal"]);
        // A controlled matching long allocation, not a claim that this pair was traded.
        // The native NO quantity and complementary payout are retained exchange evidence.
        let long = ClaimPosition {
            quantity: quantity.clone(),
            cash_entitlement: Q::zero(),
        };
        let no = ClaimPosition {
            quantity: quantity.neg(),
            cash_entitlement: quantity.clone(),
        };
        let pair = claim_after(&long, &no);
        assert!(pair.quantity.is_zero());
        assert!(pair.cash_entitlement == quantity);
        for payoff in [Q::zero(), value(&t["price"]["value"]), Q::one()] {
            assert!(claim_value(&pair, &payoff) == quantity);
            assert!(matches!(
                compare_amounts(Coordinate::Cash, &Q::zero(), &claim_value(&pair, &payoff)),
                Verdict::Refuted { kind: WitnessKind::CashResidual, violation, .. }
                    if violation == quantity
            ));
        }
        controls += 1;
    }
    assert_eq!(controls, 5);
}

#[test]
fn native_resolutions_move_claim_value_to_cash_without_counting_it_twice() {
    let mut resolutions = 0;
    let mut positive_payouts = 0;
    for a in records() {
        if a["type"] != "ACTIVITY_TYPE_POSITION_RESOLUTION" {
            continue;
        }
        let p = &a["positionResolution"];
        let quantity = value(&p["beforePosition"]["netPositionDecimal"]);
        let long_wins = match p["side"].as_str().expect("resolution side") {
            "POSITION_RESOLUTION_SIDE_LONG" => true,
            "POSITION_RESOLUTION_SIDE_SHORT" => false,
            _ => panic!("undeclared resolution"),
        };
        let payoff = if long_wins { Q::one() } else { Q::zero() };
        let before = ClaimPosition {
            quantity: quantity.clone(),
            cash_entitlement: if quantity.is_negative() {
                quantity.neg()
            } else {
                Q::zero()
            },
        };
        let expected = if long_wins != quantity.is_negative() {
            quantity.abs()
        } else {
            Q::zero()
        };
        assert!(claim_value(&before, &payoff) == expected);
        let retired = claim_after(
            &before,
            &ClaimPosition {
                quantity: before.quantity.neg(),
                cash_entitlement: before.cash_entitlement.neg(),
            },
        );
        assert!(retired.quantity == value(&p["afterPosition"]["netPositionDecimal"]));
        assert!(claim_value(&retired, &payoff).is_zero());

        // Cash application timing is a control, not reconstructed from realized P&L.
        // The resolution fixes the entitlement; payment must retire that same entitlement.
        assert!(unsettled_cash(&expected, &[]) == expected);
        let applications = [expected.clone()];
        let settled = sum_postings(&applications);
        let pending = unsettled_cash(&expected, &applications);
        assert!(pending.is_zero());
        assert!(settled.add(&pending) == claim_value(&before, &payoff));
        if !expected.is_zero() {
            for incorrectly_counted in [Q::zero(), settled.add(&expected)] {
                assert!(matches!(
                    compare_amounts(Coordinate::Cash, &incorrectly_counted, &expected),
                    Verdict::Refuted { kind: WitnessKind::CashResidual, violation, .. }
                        if violation == expected
                ));
            }
            positive_payouts += 1;
        }
        resolutions += 1;
    }
    assert_eq!((resolutions, positive_payouts), (154, 41));
}

#[test]
fn filled_executions_still_require_cash_for_unposted_fees() {
    let mut buys = 0;
    let mut filled_with_fee = 0;
    for a in records() {
        if a["type"] != "ACTIVITY_TYPE_TRADE" {
            continue;
        }
        let t = &a["trade"];
        let side = if t["isAggressor"].as_bool().expect("aggressor") {
            "aggressor"
        } else {
            "passive"
        };
        if !matches!(
            t[side]["intent"].as_str(),
            Some("ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT")
        ) {
            continue;
        }
        let cost = value(&t["cost"]["value"]);
        let fee = value(&t[format!("{side}Execution")]["commissionNotionalCollected"]["value"]);
        let principal = cost.sub(&fee);
        // Counterfactual loss, break-even and profit on each real acquisition.
        // Principal and commission are counted once, never credited twice.
        let loss =
            |payment| exact::conservation::closed_shortfall(&[principal.neg(), fee.neg(), payment]);
        assert!(loss(Q::zero()) == cost);
        assert!(loss(principal.clone()) == fee);
        assert!(loss(cost.clone()).is_zero());
        assert!(loss(cost.add(&Q::one())).is_zero());
        // A controlled separation of this execution's actual principal and fee postings.
        // Its cost is not asserted to cap other fills or the entire source order.
        assert!(matches!(remaining_commitment(&cost, &Q::zero()),
            Verdict::Established { checked } if checked == cost));
        assert!(matches!(remaining_commitment(&cost, &principal),
            Verdict::Established { checked } if checked == fee));
        assert!(matches!(remaining_commitment(&cost, &cost),
            Verdict::Established { checked } if checked.is_zero()));
        assert!(
            matches!(check_cash_path(&cost, &[principal.neg(), fee.neg()], &[cost.clone(), fee.clone(), Q::zero()]),
            Verdict::Established { checked } if checked.is_zero())
        );
        if !fee.is_zero() {
            // Known no: a principal-only cap is disproved by the recorded total debit.
            assert!(matches!(remaining_commitment(&principal, &cost),
                Verdict::Refuted { kind: WitnessKind::ReserveTransition, violation, .. }
                    if violation == fee));
            if t[side]["state"] == "ORDER_STATE_FILLED" {
                assert!(matches!(
                    releasable_after_reconciliation(&cost, &principal, &Q::zero(), false, true),
                    Verdict::Rejected {
                        reason: RejectReason::IncompleteHistory
                    }
                ));
                filled_with_fee += 1;
            }
        }
        buys += 1;
    }
    assert_eq!((buys, filled_with_fee), (647, 84));
}

#[test]
fn a_recorded_fee_rebate_does_not_discharge_unconfirmed_future_debits() {
    let mut cost = Q::zero();
    let mut fees = Q::zero();
    let mut rebate = Q::zero();
    let mut rebates = 0;
    for a in records() {
        if a["type"] == "ACTIVITY_TYPE_TRADE" {
            let t = &a["trade"];
            let side = if t["isAggressor"].as_bool().expect("aggressor") {
                "aggressor"
            } else {
                "passive"
            };
            if matches!(
                t[side]["intent"].as_str(),
                Some("ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_BUY_SHORT")
            ) {
                cost = cost.add(&value(&t["cost"]["value"]));
                fees = fees.add(&value(
                    &t[format!("{side}Execution")]["commissionNotionalCollected"]["value"],
                ));
            }
        } else if a["type"] == "ACTIVITY_TYPE_TAKER_FEE_REBATE" {
            let credit = &a["accountBalanceChange"];
            assert_eq!(credit["status"], "ACCOUNT_BALANCE_CHANGE_STATUS_COMPLETED");
            rebate = rebate.add(&value(&credit["amount"]["value"]));
            rebates += 1;
        }
    }
    assert_eq!(rebates, 1);
    assert!(cost == q("1828.2809") && fees == q("13.64") && rebate == q("21.5"));
    // Counterfactual posting order on retained amounts, without attributing the account rebate
    // to any particular fill: principal, credit, then fees. The original cap stays in force
    // until a separately verified source closure can justify a smaller one.
    let principal = cost.sub(&fees);
    let posted_after_credit = principal.sub(&rebate);
    let reserve_after_credit = fees.add(&rebate);
    assert!(matches!(remaining_commitment(&cost, &posted_after_credit),
        Verdict::Established { checked } if checked == reserve_after_credit));
    assert!(
        matches!(check_continuation_transition(&fees, &rebate.neg(), &reserve_after_credit),
        Verdict::Established { checked } if checked.is_zero())
    );
    let final_posted = posted_after_credit.add(&fees);
    assert!(matches!(remaining_commitment(&cost, &final_posted),
        Verdict::Established { checked } if checked == rebate));

    // A reduced cap is a controlled source premise here. Neither the rebate nor terminal
    // execution status supplies the required posting-completion and reconciliation evidence.
    let confirmed_cap = cost.sub(&rebate);
    assert!(
        matches!(remaining_commitment(&confirmed_cap, &final_posted),
        Verdict::Established { checked } if checked.is_zero())
    );
    for (complete, reconciled) in [(false, true), (true, false)] {
        assert!(matches!(
            releasable_after_reconciliation(&rebate, &Q::zero(), &Q::zero(), complete, reconciled),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ));
    }
    assert!(
        matches!(releasable_after_reconciliation(&rebate, &Q::zero(), &Q::zero(), true, true),
        Verdict::Established { checked } if checked == rebate)
    );
    // A genuine extra debit beyond that cap has an exact witness, not a reserve clamped to zero.
    assert!(
        matches!(remaining_commitment(&confirmed_cap, &final_posted.add(&fees)),
        Verdict::Refuted { kind: WitnessKind::ReserveTransition, violation, .. }
            if violation == fees)
    );
}

fn record_position_change(changes: &mut Vec<(Vec<u8>, Vec<Q>)>, slug: &[u8], change: Q) {
    if let Some((_, amounts)) = changes.iter_mut().find(|(key, _)| key == slug) {
        amounts.push(change);
    } else {
        changes.push((slug.to_vec(), vec![change]));
    }
}

#[test]
fn real_pmus_fills_and_resolutions_reconstruct_the_empty_position_inventory() {
    let mut changes: Vec<(Vec<u8>, Vec<Q>)> = Vec::new();
    let mut fills = 0;
    let mut resolutions = 0;
    for a in records() {
        match a["type"].as_str().expect("activity type") {
            "ACTIVITY_TYPE_TRADE" => {
                let t = &a["trade"];
                let side = if t["isAggressor"].as_bool().expect("aggressor") {
                    "aggressor"
                } else {
                    "passive"
                };
                let intent = t[side]["intent"].as_str().expect("intent");
                let quantity = value(&t["qtyDecimal"]);
                let change = match intent {
                    "ORDER_INTENT_BUY_LONG" | "ORDER_INTENT_SELL_SHORT" => quantity,
                    "ORDER_INTENT_SELL_LONG" | "ORDER_INTENT_BUY_SHORT" => quantity.neg(),
                    _ => panic!("undeclared intent"),
                };
                record_position_change(
                    &mut changes,
                    t["marketSlug"].as_str().expect("slug").as_bytes(),
                    change,
                );
                fills += 1;
            }
            "ACTIVITY_TYPE_POSITION_RESOLUTION" => {
                let p = &a["positionResolution"];
                let net = value(&p["beforePosition"]["netPositionDecimal"]);
                record_position_change(
                    &mut changes,
                    p["marketSlug"].as_str().expect("slug").as_bytes(),
                    net.neg(),
                );
                resolutions += 1;
            }
            "ACTIVITY_TYPE_ACCOUNT_DEPOSIT"
            | "ACTIVITY_TYPE_TAKER_FEE_REBATE"
            | "ACTIVITY_TYPE_REFERRAL_BONUS" => {}
            other => panic!("unexpected recorded activity {other}"),
        }
    }
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/fixtures/exchange_truth/pmus_portfolio_positions.json");
    let attestation: Value =
        serde_json::from_reader(File::open(p).expect("position capture")).expect("position JSON");
    assert_eq!(attestation["eof"], true);
    assert!(attestation["positions"]
        .as_object()
        .expect("positions")
        .is_empty());
    assert_eq!((fills, resolutions), (1258, 154));
    assert!(!changes.is_empty());
    for (slug, amounts) in changes {
        let total = sum_postings(&amounts);
        assert!(
            matches!(
                compare_amounts(Coordinate::Position, &total, &Q::zero()),
                Verdict::Established { .. }
            ),
            "position {slug:?}"
        );
        let mut missing = amounts.clone();
        missing.remove(0);
        assert!(
            matches!(
                compare_amounts(Coordinate::Position, &sum_postings(&missing), &Q::zero()),
                Verdict::Refuted {
                    kind: WitnessKind::PositionResidual,
                    ..
                }
            ),
            "missing change {slug:?}"
        );
    }
}

#[test]
fn a_later_statement_is_explained_only_by_an_exact_sum_and_a_residual_fails_in_both_directions() {
    // An established 0.00 plus every posting received since must equal the later statement.
    let postings = [q("100"), q("-2.61")];
    let check = |stated: Q| check_explained(Coordinate::Cash, &Q::zero(), &postings, &stated);
    assert!(
        matches!(check(q("97.39")), Verdict::Established { checked } if checked == q("97.39"))
    );
    for stated in [q("97.3899"), q("97.3901")] {
        assert!(matches!(check(stated), Verdict::Refuted {
            kind: WitnessKind::CashResidual, violation, .. } if violation == q("0.0001")));
    }
    assert!(matches!(
        check_explained(Coordinate::Position, &q("3"), &[q("-1")], &q("1")),
        Verdict::Refuted { kind: WitnessKind::PositionResidual, violation, .. } if violation == q("1")
    ));
}

#[test]
fn the_law_stepped_one_record_at_a_time_is_the_law_over_every_posting_since() {
    // The desk's first IBKR fill as tape-20261214T0436Z recorded it: 59.00 stated, then the
    // principal and the commission, then 58.43 stated. A penny either way is the negative control.
    let postings = [q("-0.56"), q("-0.01")];
    let opening = q("59");
    let mut state = explained_from(&opening);
    assert!(state.stated == opening && state.since.is_zero());
    for (received, amount) in postings.iter().enumerate() {
        state = explained_posting(&state, amount);
        assert!(state.stated == opening);
        assert!(state.since == sum_postings(&postings[..=received]));
    }
    for stated in [q("58.43"), q("58.42"), q("58.44")] {
        let stepped = explained_statement(Coordinate::Cash, &state, &stated);
        let whole = check_explained(Coordinate::Cash, &opening, &postings, &stated);
        assert!(stepped == whole);
        assert!(matches!(stepped, Verdict::Established { .. }) == (stated == q("58.43")));
    }
    // An explained statement is where the next one starts from, with nothing since.
    let next = explained_from(&q("58.43"));
    assert!(matches!(
        explained_statement(Coordinate::Cash, &next, &q("58.43")),
        Verdict::Established { checked } if checked == q("58.43")
    ));
    assert!(matches!(
        explained_statement(Coordinate::Position, &next, &q("58")),
        Verdict::Refuted { kind: WitnessKind::PositionResidual, violation, .. } if violation == q("0.43")
    ));
}

#[test]
fn prefix_funding_and_release_cover_remaining_postings() {
    // Actual first retained buy: 3 @ 0.86, principal 2.58, fee 0.03, cash debit 2.61.
    // The opening/maintenance combinations below are funding counterfactuals on those postings.
    let postings = [q("-2.58"), q("-0.03")];
    let maintenance = [Q::zero(), Q::zero(), Q::zero()];
    assert!(
        matches!(check_cash_path(&q("2.61"), &postings, &maintenance),
        Verdict::Established { checked } if checked.is_zero())
    );
    assert!(
        matches!(check_cash_path(&q("2.60"), &postings, &maintenance),
        Verdict::Refuted { violation, .. } if violation == q("0.01"))
    );
    assert!(
        matches!(
            check_cash_path(&q("2.61"), &[q("-2.62"), q("1")], &maintenance),
            Verdict::Refuted { .. }
        ),
        "a later credit cannot pay an earlier posting"
    );
    assert!(
        matches!(check_continuation_transition(&q("2.61"), &q("2.58"), &q("0.03")),
        Verdict::Established { checked } if checked.is_zero())
    );
    assert!(
        matches!(
            releasable_after_reconciliation(&q("2.61"), &q("2.61"), &Q::zero(), false, true),
            Verdict::Rejected { .. }
        ),
        "terminal status alone does not prove posting closure"
    );
    assert!(
        matches!(releasable_after_reconciliation(&q("2.61"), &q("2.61"), &Q::zero(), true, true),
        Verdict::Established { checked } if checked.is_zero())
    );
}
