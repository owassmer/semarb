//! Native Money.currency reaches contract coordinates; a cash precision rule never substitutes
//! for a missing denomination. Positive controls use the retained publisher catalog and L2.

use exact::name::{Agreement, Scoped};
use exact::schema::ParamValue;
use serde_json::Value;
use view::{Event, Stamp};

fn payload(filename: &str) -> Value {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/polymarket-us/catalog")
        .join(filename);
    let fixture: Value =
        serde_json::from_slice(&std::fs::read(path).expect("retained publisher frame"))
            .expect("fixture");
    fixture["payload"].clone()
}

fn decode(channel: &str, value: &Value) -> Result<Vec<Event>, codec::DecodeError> {
    codec::declared_frame(
        "polymarket-us",
        channel,
        "",
        1,
        &serde_json::to_vec(value).expect("wire JSON"),
    )
}

fn currencies(events: &[Event]) -> Vec<Vec<u8>> {
    events
        .iter()
        .filter_map(|event| {
            if let Event::ListingDeclared { params, .. } | Event::AgreementTerms { params, .. } =
                event
            {
                Some(params.iter().filter_map(|p| {
                    if p.quantity.id().code() == b"quote_currency" {
                        if let ParamValue::Asset { asset } = &p.value {
                            return Some(asset.id().code().to_vec());
                        }
                    }
                    None
                }))
            } else {
                None
            }
        })
        .flatten()
        .collect()
}

#[test]
fn native_catalog_and_both_book_transports_preserve_publisher_currency() {
    let catalog = payload("rest_events_price_range.json");
    let expected = catalog["events"][0]["markets"][0]["bestBidQuote"]["currency"]
        .as_str()
        .expect("native currency");
    let declarations = decode("rest/events", &catalog).expect("native catalog");
    let found = currencies(&declarations);
    assert!(!found.is_empty());
    assert!(found.iter().all(|currency| currency == expected.as_bytes()));
    let book = payload("rest_market_book.json");
    let expected = book["marketData"]["bids"][0]["px"]["currency"]
        .as_str()
        .expect("native book currency");
    for channel in ["rest/book", "ws/markets"] {
        let events = decode(channel, &book).expect("native depth");
        assert_eq!(currencies(&events), vec![expected.as_bytes().to_vec()]);
        assert!(events
            .iter()
            .any(|event| matches!(event, Event::BookSnapshot { .. })));
    }
}

#[test]
fn conflicting_publisher_currencies_reject_the_entire_frame() {
    let mut catalog = payload("rest_events_price_range.json");
    catalog["events"][0]["markets"][0]["bestAskQuote"]["currency"] =
        Value::String("EUR".to_owned());
    assert!(decode("rest/events", &catalog).is_err());
    let mut book = payload("rest_market_book.json");
    book["marketData"]["offers"][0]["px"]["currency"] = Value::String("EUR".to_owned());
    assert!(decode("rest/book", &book).is_err());
    assert!(decode("ws/markets", &book).is_err());
}

#[test]
fn absent_currency_does_not_inherit_the_only_cash_precision_currency() {
    let mut catalog = payload("rest_events_price_range.json");
    let market = &mut catalog["events"][0]["markets"][0];
    let slug = market["slug"].as_str().expect("native slug").to_owned();
    for field in ["bestBidQuote", "bestAskQuote"] {
        market[field]
            .as_object_mut()
            .expect("money object")
            .remove("currency");
    }
    for side in market["marketSides"].as_array_mut().expect("native sides") {
        side["quote"]
            .as_object_mut()
            .expect("side money")
            .remove("currency");
    }
    let mut view = view::Folded::default();
    let stamp = Stamp {
        wall_ns: 1_796_835_491_000_000_000,
        monotonic_ns: 1,
    };
    for event in
        codec::terms::decode_venue_terms(include_bytes!("../../../../rows/sources/polymarket-us.json"))
            .expect("actual cash precision declarations")
    {
        view.apply(0, stamp, &event);
    }
    for event in
        decode("rest/events", &catalog).expect("a missing field is no invented declaration")
    {
        view.apply(1, stamp, &event);
    }
    let agreement = Agreement::of(Scoped::of(b"polymarket-us market", slug.as_bytes()));
    let listing = view.listing(&agreement).expect("native listing");
    let result = view.resolve_venue_terms(
        "polymarket-us",
        "",
        &slug,
        Some(&listing),
        &[],
        &view::terms::utc_from_wall_ns(stamp.wall_ns),
    );
    assert!(matches!(result, Err("missing_native_denomination")));
}

#[test]
fn native_trade_and_order_prices_preserve_currency_and_reject_disagreement() {
    let fixture_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/polymarket-us/account/rest_portfolio_activities.json");
    let fixture: Value =
        serde_json::from_slice(&std::fs::read(fixture_path).expect("retained native activities"))
            .expect("native activity JSON");
    let activity = fixture["payload"]["activities"]
        .as_array()
        .expect("activities")
        .iter()
        .find(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
        .expect("retained executed trade")
        .clone();
    let execution_key = if activity["trade"]["isAggressor"]
        .as_bool()
        .expect("native role")
    {
        "aggressorExecution"
    } else {
        "passiveExecution"
    };
    let expected = activity["trade"]["price"]["currency"]
        .as_str()
        .expect("native trade currency")
        .as_bytes()
        .to_vec();
    let activities = serde_json::json!({"activities": [activity.clone()]});
    let declarations = currencies(&decode("rest/activities", &activities).expect("native trade"));
    assert!(!declarations.is_empty());
    assert!(declarations.iter().all(|currency| currency == &expected));

    let order = activity["trade"][execution_key]["order"].clone();
    let orders = serde_json::json!({"orders": [order]});
    assert_eq!(
        currencies(&decode("rest/orders", &orders).expect("native order")),
        vec![expected]
    );

    let mut conflicting = activities.clone();
    conflicting["activities"][0]["trade"][execution_key]["lastPx"]["currency"] =
        Value::String("EUR".to_owned());
    assert!(decode("rest/activities", &conflicting).is_err());

    fn remove_currencies(value: &mut Value) {
        match value {
            Value::Object(fields) => {
                fields.remove("currency");
                for value in fields.values_mut() {
                    remove_currencies(value);
                }
            }
            Value::Array(values) => {
                for value in values {
                    remove_currencies(value);
                }
            }
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }
    let mut missing = activities;
    remove_currencies(&mut missing);
    assert!(
        currencies(&decode("rest/activities", &missing).expect("no invented currency")).is_empty()
    );
    let mut missing_order = orders;
    remove_currencies(&mut missing_order);
    assert!(
        currencies(&decode("rest/orders", &missing_order).expect("no order fallback")).is_empty()
    );
}
