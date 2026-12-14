//! Coinbase states a fee tier per kind of product. The transaction summary as it comes states the
//! spot tier; asked for product_type FUTURE at product_venue FCM it states the US futures tier, and
//! that the account is priced cost plus commission. Each is read onto the account that trades
//! under it, from replies recorded off api.coinbase.com with the desk's key.
use exact::name::{Agreement, Scoped};
use exact::num::Q;
use exact::schema::{Param, ParamValue};
use serde_json::Value;
use view::Event;

fn recorded(name: &str) -> Vec<u8> {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/coinbase/account")
        .join(format!("{name}.json"));
    let mut fixture: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    serde_json::to_vec(&fixture["payload"].take()).expect("payload")
}

fn q(text: &str) -> Q {
    exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::UpTo { greatest: 64 }).expect("decimal")
}

fn terms(channel: &str, name: &str) -> (String, Vec<Param>) {
    let events = codec::declared_frame("coinbase", channel, "acct", 1, &recorded(name)).expect("the reply reads");
    assert!(events.len() == 1);
    let Event::AccountTerms { account, scope, params, replace_scope, .. } = &events[0] else {
        panic!("a fee tier is the account's terms");
    };
    assert!(*scope == Agreement::of(Scoped::of(b"account", b"terms")) && *replace_scope);
    (account.clone(), params.clone())
}

fn scalar(params: &[Param], code: &[u8]) -> Option<Q> {
    params.iter().find_map(|param| {
        if let ParamValue::Scalar { value } = &param.value {
            if param.quantity.id().code() == code {
                return Some(value.clone());
            }
        }
        None
    })
}

fn flag(params: &[Param], code: &[u8]) -> Option<bool> {
    params.iter().find_map(|param| {
        if let ParamValue::Flag { value } = &param.value {
            if param.quantity.id().code() == code {
                return Some(*value);
            }
        }
        None
    })
}

#[test]
fn the_spot_and_the_futures_fee_tiers_are_each_read_onto_the_account_that_trades_under_them() {
    let (spot_account, spot) = terms("rest/transaction_summary", "rest_transaction_summary");
    assert!(spot_account == "acct");
    assert!(scalar(&spot, b"taker_fee_rate") == Some(q("0.009")) && scalar(&spot, b"maker_fee_rate") == Some(q("0.005")));
    assert!(flag(&spot, b"cost_plus_commission") == Some(false));
    let (fcm_account, fcm) = terms("rest/transaction_summary_fcm", "rest_transaction_summary_fcm");
    assert!(fcm_account == "acct:fcm");
    assert!(scalar(&fcm, b"taker_fee_rate") == Some(q("0.001")) && scalar(&fcm, b"maker_fee_rate") == Some(q("0.00095")));
    assert!(flag(&fcm, b"cost_plus_commission") == Some(true));
    // The declaration asks for the futures tier as it was recorded.
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources/coinbase.json");
    let events = codec::terms::decode_venue_terms(&std::fs::read(source).expect("declaration")).expect("terms");
    let asked = events.iter().any(|event| {
        if let Event::VenueTermDeclared(term) = event {
            if let view::VenueTermRule::FeedManifest(manifest) = &term.rule {
                return manifest.rest_endpoints.iter().any(|ep| {
                    ep.channel == "rest/transaction_summary_fcm"
                        && ep.path == "/api/v3/brokerage/transaction_summary?product_type=FUTURE&product_venue=FCM"
                        && ep.require_auth
                });
            }
        }
        false
    });
    assert!(asked);
}
