//! Polymarket US's list of open events nests only an event's primary markets. Asked for one
//! market type alone it nests that type, so the open events are walked as they come and once for
//! each type the list leaves out, spreads, totals and props, and every market is declared under the
//! event that nests it. Read from replies recorded off gateway.polymarket.us.
use exact::name::{Agreement, Quantity, Scoped};
use exact::num::Q;
use exact::schema::ParamValue;
use serde_json::Value;
use view::Event;

fn recorded(name: &str) -> (Value, Vec<u8>) {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/polymarket-us")
        .join(format!("{name}.json"));
    let mut fixture: Value = serde_json::from_slice(&std::fs::read(file).expect("fixture")).expect("json");
    let payload = fixture["payload"].take();
    let bytes = serde_json::to_vec(&payload).expect("payload");
    (payload, bytes)
}

fn manifest() -> view::FeedManifestSpec {
    let source = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources/polymarket-us.json");
    let events = codec::terms::decode_venue_terms(&std::fs::read(source).expect("declaration")).expect("terms");
    events
        .iter()
        .find_map(|event| {
            if let Event::VenueTermDeclared(term) = event {
                if let view::VenueTermRule::FeedManifest(manifest) = &term.rule {
                    return Some(manifest.clone());
                }
            }
            None
        })
        .expect("Polymarket US declares its feeds")
}

/// The walk of the open events as they come is followed, in the same lane, by the same walk asked
/// for spreads and asked for totals: the same pagination, the same books subscribed from what
/// they nest, read by the same reader.
#[test]
fn the_open_events_are_walked_for_their_spreads_and_totals_beside_their_primary_markets() {
    let manifest = manifest();
    let at = |channel: &str| manifest.rest_endpoints.iter().position(|ep| ep.channel == channel).expect("declared");
    let open = at("rest/events_open");
    assert!(at("rest/events_spreads") == open + 1 && at("rest/events_totals") == open + 2 && at("rest/events_props") == open + 3);
    let walk = &manifest.rest_endpoints[open];
    assert!(walk.extract_symbols.is_some());
    let codecs = codec::declared().expect("declarations");
    for (channel, kind, books) in [
        ("rest/events_spreads", "spreads", true),
        ("rest/events_totals", "totals", true),
        ("rest/events_props", "props", false),
    ] {
        let ep = &manifest.rest_endpoints[at(channel)];
        assert!(ep.path == format!("{}&marketTypes={kind}", walk.path));
        assert!(ep.pagination == walk.pagination && ep.priority == walk.priority && ep.host_kind == walk.host_kind);
        assert!(ep.every_n_cycles == walk.every_n_cycles && ep.require_auth == walk.require_auth);
        // Spreads and totals subscribe the books of what they nest, as the open walk does; props
        // are declared and their books are not subscribed.
        assert!(if books { ep.extract_symbols == walk.extract_symbols } else { ep.extract_symbols.is_none() });
        assert!(codecs.reader("polymarket-us", channel).expect("bound").0 == codecs.reader("polymarket-us", "rest/events_open").expect("bound").0);
    }
}

/// A spread, a total and a prop are each declared as a listing under the event that nests it, with
/// the event's membership, as the open walk declares an event's primary markets. The event states
/// its spreads and totals (numSpreadsAndTotalsMarkets), which the list as it comes does not nest.
#[test]
fn a_spread_and_a_total_are_declared_under_the_event_that_nests_them() {
    for (name, channel, kind) in [
        ("rest_events_spreads", "rest/events_spreads", "spreads"),
        ("rest_events_totals", "rest/events_totals", "totals"),
        ("rest_events_props", "rest/events_props", "props"),
    ] {
        let (payload, bytes) = recorded(name);
        let event = &payload["events"][0];
        let id = match &event["id"] {
            Value::String(id) => id.clone(),
            Value::Number(id) => id.to_string(),
            Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => panic!("an event names itself"),
        };
        assert!(event["marketCounts"]["numSpreadsAndTotalsMarkets"].as_u64().is_some_and(|n| n > 0));
        let markets = event["markets"].as_array().expect("nested markets");
        assert!(!markets.is_empty() && markets.iter().all(|market| market["marketType"] == kind));
        let events = codec::declared_frame("polymarket-us", channel, "", 1, &bytes).expect("the reply reads");
        let declared: Vec<_> = events
            .iter()
            .filter_map(|event| {
                if let Event::ListingDeclared { listing, params, .. } = event {
                    return Some((listing.clone(), params.clone()));
                }
                None
            })
            .collect();
        assert!(declared.len() == markets.len());
        let membership = Quantity::of(Scoped::of(b"polymarket-us membership", id.as_bytes()));
        for (market, (listing, params)) in markets.iter().zip(&declared) {
            let slug = market["slug"].as_str().expect("slug");
            assert!(*listing == Agreement::of(Scoped::of(b"polymarket-us market", slug.as_bytes())));
            for (key, registry, code) in [
                ("market_type", "polymarket-us market type", kind),
                ("outcome", "declared parameter", "long_side_description"),
                ("grouping", "declared parameter", id.as_str()),
            ] {
                assert!(params.iter().any(|p| p.quantity.id().code() == key.as_bytes()
                    && p.value == ParamValue::Quantity {
                        quantity: Quantity::of(Scoped::of(registry.as_bytes(), code.as_bytes()))
                    }), "{slug} lacks {key}");
            }
            for side in market["marketSides"].as_array().expect("sides") {
                let field = if side["long"] == true { "long_side_description" } else { "short_side_description" };
                let description = side["description"].as_str().expect("side description");
                assert!(params.iter().any(|p| p.quantity.id().code() == field.as_bytes()
                    && matches!(&p.value, ParamValue::Inline { text, .. } if text.is(description.as_bytes()))));
            }
            assert!(params.iter().any(|param| param.quantity == membership
                && param.value
                    == ParamValue::Quantity { quantity: Quantity::of(Scoped::of(b"polymarket-us event", id.as_bytes())) }));
        }
    }
}

#[test]
fn minimum_trade_quantity_belongs_to_each_market() {
    let (mut page, _) = recorded("catalog/rest_markets_list");
    let minimums = |page: &Value| {
        let bytes = serde_json::to_vec(page).unwrap();
        codec::declared_frame("polymarket-us", "rest/markets", "", 1, &bytes)
            .unwrap()
            .into_iter()
            .filter_map(|event| {
                let Event::ListingDeclared { params, .. } = event else { return None };
                let minimum = params.into_iter().find(|p| p.quantity.id().code() == b"least_fill");
                Some(minimum.map(|p| p.value))
            })
            .collect::<Vec<_>>()
    };
    let one = Some(ParamValue::Scalar { value: Q::from_u64(1) });
    assert!(minimums(&page) == [one.clone(), one.clone()]);
    page["markets"][0]["minimumTradeQty"] = Value::Null;
    assert!(minimums(&page) == [None, one.clone()]);
    page["markets"][0].as_object_mut().unwrap().remove("minimumTradeQty");
    assert!(minimums(&page) == [None, one]);
}

#[test]
fn resolved_moneylines_name_the_winner_only_from_the_parent_matched_pair() {
    let (mut page, _) = recorded("catalog/rest_markets_list");
    let decode = |page: &Value| {
        codec::declared_frame("polymarket-us", "rest/markets", "", 1,
            &serde_json::to_vec(page).unwrap()).unwrap()
    };
    let winners = |events: &[Event]| events.iter().filter_map(|event| {
        let Event::Determination { stated_underlying: Some(word), .. } = event else { return None };
        assert!(word.value.is_none());
        Some(word.text.clone())
    }).collect::<Vec<_>>();
    let expected = ["Chargers", "Panthers"];
    assert_eq!(winners(&decode(&page)), expected);
    let sides = page["markets"][0]["marketSides"].as_array_mut().unwrap();
    sides.reverse();
    assert_eq!(winners(&decode(&page)), expected);
    page["markets"][0]["marketSides"][0]["marketId"] = 2.into();
    assert_eq!(winners(&decode(&page)), ["Panthers"]);
}
