//! Native contract declarations and later terms on that exact agreement resolve together.
//! The retained PMUS trade carries USD on its Money fields while its embedded market omits it.

use exact::name::{Agreement, Asset, Quantity, Scoped};
use exact::num::Mag;
use exact::schema::{Param, ParamValue};
use serde_json::{json, Value};
use view::{Event, Stamp, View};

fn fixture(path: &str) -> Value {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/polymarket-us")
        .join(path);
    let document: Value = serde_json::from_slice(&std::fs::read(path).expect("publisher fixture"))
        .expect("retained JSON");
    document["payload"].clone()
}

fn stamp() -> Stamp {
    Stamp {
        wall_ns: 1_796_880_000_000_000_000,
        monotonic_ns: 1,
    }
}

fn terms_view() -> view::Folded {
    let mut view = view::Folded::default();
    for event in
        codec::terms::decode_venue_terms(include_bytes!("../../../../rows/sources/polymarket-us.json"))
            .expect("source declarations")
    {
        view.apply(0, stamp(), &event);
    }
    view
}

fn record(view: &mut view::Folded, cut: u64, channel: &str, payload: &Value) -> Vec<Event> {
    let events = codec::declared_frame(
        "polymarket-us",
        channel,
        "native-account",
        1,
        &serde_json::to_vec(payload).expect("native wire JSON"),
    )
    .expect("native decoding");
    for event in &events {
        view.apply(cut, stamp(), event);
    }
    events
}

fn currency(params: &[Param]) -> Vec<&Asset> {
    params
        .iter()
        .filter_map(|parameter| {
            if parameter.quantity.id().code() == b"quote_currency" {
                if let ParamValue::Asset { asset } = &parameter.value {
                    return Some(asset);
                }
            }
            None
        })
        .collect()
}

fn resolve(view: &View, listing: &Agreement) -> Result<view::ResolvedVenueTerms, &'static str> {
    let listing = view.listing(listing).expect("native listing");
    let code = std::str::from_utf8(listing.agreement.id().code()).expect("native code");
    view.resolve_venue_terms(
        "polymarket-us",
        "native-account",
        code,
        Some(&listing),
        &[("order_entry".to_owned(), "api".to_owned())],
        &view::terms::utc_from_wall_ns(stamp().wall_ns),
    )
}

#[test]
fn native_activity_currency_terms_reach_the_same_declared_listing() {
    let payload = fixture("account/rest_portfolio_activities.json");
    let activity = payload["activities"]
        .as_array()
        .expect("activities")
        .iter()
        .find(|activity| activity["type"] == "ACTIVITY_TYPE_TRADE")
        .expect("retained fill")
        .clone();
    let expected = activity["trade"]["price"]["currency"]
        .as_str()
        .expect("literal currency");
    let mut view = terms_view();
    let events = record(
        &mut view,
        7,
        "rest/activities",
        &json!({"activities":[activity.clone()]}),
    );
    let native = events
        .iter()
        .find_map(|event| {
            if let Event::ListingDeclared {
                listing, params, ..
            } = event
            {
                if currency(params).is_empty() {
                    return Some(listing.clone());
                }
            }
            None
        })
        .expect("the real embedded market does not carry a quote currency");
    assert!(events.iter().any(|event| matches!(event, Event::AgreementTerms { agreement, params }
        if agreement == &native && currency(params).iter().any(|asset|asset.id().code() == expected.as_bytes()))));
    let listing = view.listing(&native).expect("resolved native declaration");
    assert_eq!(currency(&listing.params).len(), 1);
    assert_eq!(currency(&listing.params)[0].id().registry(), b"asset");
    assert_eq!(
        currency(&listing.params)[0].id().code(),
        expected.as_bytes()
    );
    assert!(resolve(&view, &native).is_ok());
}

#[test]
fn same_agreement_terms_preserve_catalog_and_book_evidence_and_reject_conflicts() {
    let catalog = fixture("catalog/rest_events_price_range.json");
    let book = fixture("catalog/rest_market_book.json");
    let slug = book["marketData"]["marketSlug"]
        .as_str()
        .expect("book listing");
    let native = Agreement::of(Scoped::of(b"polymarket-us market", slug.as_bytes()));
    let mut view = terms_view();
    record(&mut view, 3, "rest/events", &catalog);
    record(&mut view, 8, "rest/book", &book);
    let listing = view.listing(&native).expect("same native contract");
    assert!(listing.records.contains(&Mag::from_u64(3)));
    assert!(listing.records.contains(&Mag::from_u64(8)));
    assert_eq!(
        currency(&listing.params).len(),
        1,
        "equal values coalesce without dropping evidence"
    );
    assert!(resolve(&view, &native).is_ok());

    let mut competing = book.clone();
    for side in ["bids", "offers"] {
        for level in competing["marketData"][side]
            .as_array_mut()
            .expect("native levels")
        {
            level["px"]["currency"] = Value::String("EUR".to_owned());
        }
    }
    record(&mut view, 9, "rest/book", &competing);
    assert!(matches!(
        resolve(&view, &native),
        Err("ambiguous_native_denomination")
    ));

    // Identical bytes in another asset namespace are a different denomination, too.
    view.apply(
        10,
        stamp(),
        &Event::AgreementTerms {
            agreement: native.clone(),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"quote_currency")),
                value: ParamValue::Asset {
                    asset: Asset::of(Scoped::of(b"another clearing asset", b"USD")),
                },
            }],
        },
    );
    let listing = view
        .listing(&native)
        .expect("conflicting source declarations retained");
    assert_eq!(currency(&listing.params).len(), 2);
    assert!(matches!(
        resolve(&view, &native),
        Err("ambiguous_native_denomination")
    ));
}
