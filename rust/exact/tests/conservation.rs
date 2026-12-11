//! Actual reduced exchange captures supply the quantities, prices, cash, and positions below.
//! Counterfactual changes are explicitly negative controls, not additional exchange evidence.

use std::fs::File;
use std::path::Path;

use exact::amount::ScalarExpr;
use exact::certificate::{RejectReason, Verdict, WitnessKind};
use exact::conservation::{
    check_cash_path, check_conservation, check_continuation_transition, check_inception_coverage,
    check_posting_term, compare_amounts, releasable_after_reconciliation, sum_postings, Coordinate,
    CoverageRequirement, HistoryCoverage, Occurrence, PostingTerm, TermPosting,
};
use exact::decimal::{read, Exponents};
use exact::num::Q;
use exact::opt::Opt;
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
fn coverage_is_required_and_nonzero_cash_residuals_fail_in_both_directions() {
    // These are explicit checker controls, not a claim that a recent endpoint proves genesis.
    let required = vec![
        CoverageRequirement {
            stream: 1,
            through: 9,
        },
        CoverageRequirement {
            stream: 2,
            through: 9,
        },
    ];
    let covered = vec![
        HistoryCoverage {
            stream: 1,
            from_inception: true,
            through: 9,
        },
        HistoryCoverage {
            stream: 2,
            from_inception: true,
            through: 9,
        },
    ];
    assert!(matches!(
        check_inception_coverage(&[], &[]),
        Verdict::Rejected { .. }
    ));
    assert!(matches!(
        check_inception_coverage(&required, &covered[..1]),
        Verdict::Rejected { .. }
    ));
    let mut recent = covered.clone();
    recent[1].from_inception = false;
    assert!(matches!(
        check_inception_coverage(&required, &recent),
        Verdict::Rejected { .. }
    ));
    let postings = [q("100"), q("-2.61")];
    let check = |attested: Q, conflict: bool| {
        check_conservation(
            Coordinate::Cash,
            &required,
            &covered,
            &postings,
            &Opt::Some { value: attested },
            conflict,
        )
    };
    assert!(
        matches!(check(q("97.39"), false), Verdict::Established { checked } if checked == q("97.39"))
    );
    for attested in [q("97.3899"), q("97.3901")] {
        assert!(matches!(check(attested, false), Verdict::Refuted {
            kind: WitnessKind::CashResidual, violation, .. } if violation == q("0.0001")));
    }
    assert!(matches!(
        check(q("97.39"), true),
        Verdict::Rejected {
            reason: RejectReason::AccountConflict
        }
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
