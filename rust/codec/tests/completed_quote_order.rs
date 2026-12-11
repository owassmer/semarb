use std::path::Path;

use exact::certificate::Verdict;
use exact::num::Q;
use serde_json::Value;
use view::{Stamp, View};

const ACCOUNT: &str = "recorded-inclusive-order";

fn fixture() -> Value {
    serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/account/usd_order_settlement.json"
    )).expect("retained native order and wallet pages")
}

fn folded(fixture: &Value) -> View {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle = codec::provenance::load_source_bundle(&directory).expect("retained original sources");
    let mut view = View::new();
    for event in bundle.declarations.iter().chain(
        codec::accounting::archived_documents(&directory, &bundle.declarations).iter()) {
        view.apply(0, Stamp { wall_ns: 0, monotonic_ns: 0 }, event);
    }
    for (index, exchange) in fixture["exchanges"].as_array().expect("native exchanges").iter().enumerate() {
        let body = &exchange["body"];
        let channel = if body.get("accounts").is_some() { "rest/accounts" }
            else if body.get("orders").is_some() { "rest/orders" }
            else if body.get("fills").is_some() { "rest/fills" }
            else if body.get("data").is_some() { "rest/transactions" }
            else if body.get("product_id").is_some() { "rest/product" }
            else { panic!("unexpected retained exchange"); };
        let cut = u64::try_from(index + 1).expect("small fixture");
        for event in codec::decode_frame("coinbase", channel, ACCOUNT, 1,
            &serde_json::to_vec(body).expect("original native body")).expect("native decoder") {
            view.apply(cut, Stamp { wall_ns: 1_797_000_000_000_000_000 + cut, monotonic_ns: cut }, &event);
        }
    }
    view
}

fn quote(view: &View) -> &view::AccountLedger {
    view.account("coinbase", ACCOUNT, &codec::num::usd_asset()).expect("native quote wallet")
}

fn group_admits(view: &View) -> bool {
    let ledger = quote(view);
    !ledger.order_cash_legs.is_empty() && ledger.order_cash_legs.keys().all(|id|
        matches!(view.check_recorded_posting(ledger, id, &ledger.postings[id].amount),
            Verdict::Established { .. }))
}

#[test]
fn recorded_inclusive_order_derives_the_whole_cash_debit_without_inventing_base_fills() {
    let view = folded(&fixture());
    let ledger = quote(&view);
    assert_eq!(ledger.quote_executions.len(), 2);
    assert_eq!(ledger.order_cash_legs.len(), 4);
    assert!(ledger.fills.is_empty(), "native quote size divided by a rounded display price is not base execution quantity");
    assert!(ledger.conflicts.is_empty());
    let order = ledger.orders.values().next().expect("original native order statement");
    let filled = order.filled.as_ref().expect("original cumulative base quantity");
    assert!(order.size.amount == codec::num::parse_q_str("control", "native", "quote", "90.02971").expect("decimal"));
    assert!(filled.amount == codec::num::parse_q_str("control", "native", "base", "90.0000097087960663").expect("decimal"));
    assert!(matches!(order.size.unit.numerator(), exact::unit::Dimension::Asset { asset }
        if *asset == codec::num::usd_asset()));
    assert!(matches!(filled.unit.numerator(), exact::unit::Dimension::Asset { asset }
        if *asset == codec::num::asset("USDT")));
    assert!(order.size.unit != filled.unit, "a quote budget is not an executed base quantity");
    assert!(group_admits(&view));
    for id in ledger.order_cash_legs.keys() {
        assert!(matches!(view.check_recorded_posting(ledger, id,
            &ledger.postings[id].amount.add(&Q::one())), Verdict::Refuted { .. }),
            "a changed keeper member must fail the independently configured order budget");
        assert!(view.check_recorded_fee(ledger, id).is_err(),
            "aggregate order cash does not certify an individual fee allocation");
    }
}

#[test]
fn native_order_cash_group_rejects_missing_duplicate_and_cross_order_members() {
    let native = fixture();
    let mut missing = native.clone();
    missing["exchanges"][3]["body"]["fills"].as_array_mut().expect("fills").remove(0);
    assert!(!group_admits(&folded(&missing)));

    let mut duplicate = native.clone();
    let mut extra = duplicate["exchanges"][3]["body"]["fills"][0].clone();
    extra["entry_id"] = serde_json::json!("adverse-additional-native-execution");
    duplicate["exchanges"][3]["body"]["fills"].as_array_mut().expect("fills").push(extra);
    assert!(!group_admits(&folded(&duplicate)));

    let mut other_order = native.clone();
    other_order["exchanges"][3]["body"]["fills"][0]["order_id"] = serde_json::json!("adverse-other-order");
    assert!(!group_admits(&folded(&other_order)));

    let mut other_budget = native;
    other_budget["exchanges"][2]["body"]["orders"][0]["order_configuration"]["market_market_ioc"]["quote_size"] =
        serde_json::json!("91.02971");
    assert!(!group_admits(&folded(&other_budget)));
}

#[test]
fn order_cash_group_does_not_promote_aggregate_fee_evidence_to_individual_allocation() {
    let mut changed = fixture();
    // Counterfactual allocation with the same total, both still nonnegative. The original
    // order budget determines aggregate cash; it does not choose which fill bears this fee.
    changed["exchanges"][3]["body"]["fills"][0]["commission"] = serde_json::json!("0.000000110129119");
    changed["exchanges"][3]["body"]["fills"][1]["commission"] = serde_json::json!("0.000900177968");
    let view = folded(&changed);
    assert!(group_admits(&view));
    for id in quote(&view).order_cash_legs.keys() {
        assert!(view.check_recorded_fee(quote(&view), id).is_err());
    }
}
