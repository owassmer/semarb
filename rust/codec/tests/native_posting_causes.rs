use std::path::Path;

use exact::certificate::Verdict;
use exact::conservation::{check_posting_term,TermPosting};
use view::{Stamp,View};

fn sourced() -> View {
    let path=Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let bundle=codec::provenance::load_source_bundle(&path).expect("retained governing sources");
    let mut view=View::new();
    for event in bundle.declarations.iter().chain(codec::accounting::archived_documents(&path,&bundle.declarations).iter()) {
        view.apply(0,Stamp { wall_ns:0,monotonic_ns:0 },event);
    }
    view
}

fn take(view:&mut View,channel:&str,payload:&serde_json::Value) {
    let stamp=Stamp { wall_ns:1_796_668_200_000_000_000,monotonic_ns:1 };
    for event in codec::decode_frame("kalshi",channel,"native-cause-control",1,
        &serde_json::to_vec(payload).expect("native response")).expect("native decoder") {
        view.apply(1,stamp,&event);
    }
    for event in codec::accounting::compile_pending(view) { view.apply(1,stamp,&event); }
}

fn check(view:&View,ledger:&view::AccountLedger,id:&str) -> Verdict<exact::num::Q> {
    let application=&ledger.posting_terms[id];
    let occurrence=&ledger.occurrences[&application.occurrence_id];
    let (term,source)=&ledger.published_posting_terms[&application.term_id];
    assert!(view.has_retained_source(source));
    assert!(ledger.occurrence_sources[&occurrence.id].iter().any(|record|view.has_retained_source(&record.source)));
    check_posting_term(&TermPosting { occurrence_id:occurrence.id,term_id:term.id,
        amount:ledger.postings[id].amount.clone() },occurrence,term)
}

#[test]
fn retained_native_execution_principal_and_settlement_have_independent_inputs() {
    let fills:serde_json::Value=serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_fills.json")).expect("native fill fixture");
    let settlements:serde_json::Value=serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_settlements.json")).expect("native settlement fixture");
    let mut view=sourced();
    take(&mut view,"rest/fills",&fills["payload"]);
    take(&mut view,"rest/settlements",&settlements["payload"]);
    let ledger=view.account("kalshi","native-cause-control",&codec::num::usd_asset()).expect("account");
    assert_eq!(ledger.posting_inputs.len(),4);
    assert!(ledger.posting_inputs.values().all(|posting| posting.kind != "paired_collateral_step"),
        "this retained page has only the two YES fills; the settlement's eleven NO contracts do not supply their missing execution clocks");
    for id in ledger.posting_inputs.keys() {
        assert!(matches!(check(&view,ledger,id),Verdict::Established { .. }));
    }
    assert_eq!(ledger.fee_posting_inputs.len(),2);
    assert!(ledger.conflicts.is_empty());
    let mut changed=settlements["payload"].clone();
    changed["settlements"][0]["revenue_dollars"]=serde_json::json!("0.0001");
    let changed_id=format!("settle:{}",changed["settlements"][0]["ticker"].as_str().expect("native market"));
    let mut adverse=sourced();
    take(&mut adverse,"rest/settlements",&changed);
    let ledger=adverse.account("kalshi","native-cause-control",&codec::num::usd_asset()).expect("account");
    assert!(matches!(check(&adverse,ledger,&changed_id),Verdict::Refuted { .. }),
        "changing the collected payout must not change its quantity and outcome law");
}

#[test]
fn native_legacy_fill_identity_must_agree_with_fill_id() {
    let mut fills:serde_json::Value=serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_fills.json")).expect("native fill fixture");
    fills["payload"]["fills"][0]["trade_id"]=serde_json::json!("conflicting-legacy-identity");
    assert!(codec::decode_frame("kalshi","rest/fills","native-cause-control",1,
        &serde_json::to_vec(&fills["payload"]).expect("native response")).is_err());
}
