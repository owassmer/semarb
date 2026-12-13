use exact::schema::ParamValue;
use serde_json::Value;
use view::{Listing, ScheduledTradingClose, Stamp, View};

fn payload(path: &str) -> Value {
    let file = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures")
        .join(path);
    let mut frame: Value = serde_json::from_slice(&std::fs::read(file).unwrap()).unwrap();
    frame["payload"].take()
}

fn ingest(view: &mut View, origin: &str, channel: &str, bytes: &[u8]) {
    let cut = view.cut_u64();
    let stamp = Stamp {
        wall_ns: 1_796_592_000_000_000_000,
        monotonic_ns: cut,
    };
    for event in codec::decode_frame(origin, channel, "fixture", 1, bytes).unwrap() {
        view.apply(cut, stamp, &event);
    }
}

fn publish(view: &mut View, origin: &str) {
    let dir = codec::terms::locate_sources_dir().unwrap();
    let bundle = codec::provenance::load_scoped_bundle(&dir, |_| false).unwrap();
    for f in bundle.frames {
        if f.origin == origin || f.origin == codec::provenance::DOCUMENT_ORIGIN {
            ingest(view, &f.origin, &f.channel, &f.payload);
        }
    }
}

fn assert_close(listing: &Listing, utc: &str) {
    let ScheduledTradingClose::Declared(close) = listing.scheduled_trading_close() else {
        panic!("expected a single declared closing instant")
    };
    assert!(close.ticks_ns() == codec::num::parse_rfc3339("utc", utc).unwrap().ticks_ns());
}

#[test]
fn asset_trading_ends_at_the_window_only_with_current_issuer_evidence() {
    let mut view = View::new();
    let catalog = payload("polymarket-us/catalog/rest_events_price_range.json");
    ingest(
        &mut view,
        "polymarket-us",
        "rest/events",
        &serde_json::to_vec(&catalog).unwrap(),
    );
    let original = view.resolved_listings().next().unwrap();
    assert!(matches!(
        original.scheduled_trading_close(),
        ScheduledTradingClose::Absent
    ));
    publish(&mut view, "polymarket-us");
    for listing in view.resolved_listings() {
        assert_close(&listing, "2027-01-01T05:00:00Z");
        assert!(listing.records.len() > original.records.len());
    }
    ingest(
        &mut view,
        codec::provenance::DOCUMENT_ORIGIN,
        "pmus_crypto_faqs",
        b"changed publication",
    );
    assert!(matches!(
        view.listing(&original.agreement)
            .unwrap()
            .scheduled_trading_close(),
        ScheduledTradingClose::Absent
    ));
}

#[test]
fn ordinary_expiration_and_earlier_actual_closure_are_both_retained() {
    let mut view = View::new();
    publish(&mut view, "polymarket-us");
    let mut catalog = payload("polymarket-us/catalog/rest_markets_list.json");
    catalog["markets"].as_array_mut().unwrap().truncate(1);
    ingest(
        &mut view,
        "polymarket-us",
        "rest/markets",
        &serde_json::to_vec(&catalog).unwrap(),
    );
    let listing = view.resolved_listings().next().unwrap();
    assert_close(&listing, "2025-11-03T18:00:00Z");
    assert!(view::liquidity::retired(
        &view,
        "polymarket-us",
        &listing,
        &view.current_utc().unwrap()
    ));
}

#[test]
fn lifecycle_declaration_supplies_the_same_economic_inputs_as_the_catalogue() {
    let mut view = View::new();
    publish(&mut view, "kalshi");
    for file in ["lifecycle_event_lifecycle", "lifecycle_created"] {
        let frame = payload(&format!("kalshi/{file}.json"));
        ingest(
            &mut view,
            "kalshi",
            "ws/v2",
            &serde_json::to_vec(&frame).unwrap(),
        );
    }
    let listing = view.resolved_listings().next().unwrap();
    let (_, spec) = view.public_spec(&listing).unwrap().unwrap();
    assert!(spec.full_payout == Some(exact::num::Q::one()));
    assert!(listing
        .params
        .iter()
        .any(|p| p.quantity.id().code() == b"quote_currency"
            && matches!(&p.value,ParamValue::Asset{asset} if *asset == codec::num::usd_asset())));
    for code in [
        "title",
        "primary rules",
        "secondary rules",
        "floor strike",
        "price_tick",
        "event",
        "series",
    ] {
        assert!(
            listing
                .params
                .iter()
                .any(|p| p.quantity.id().code() == code.as_bytes()),
            "{code}"
        );
    }
    let ScheduledTradingClose::Declared(close) = listing.scheduled_trading_close() else {
        panic!("lifecycle close")
    };
    assert!(close.ticks_ns() == codec::num::unix_secs_instant("kalshi", 1796864400).ticks_ns());
    ingest(
        &mut view,
        codec::provenance::DOCUMENT_ORIGIN,
        "kalshi_orderbook_responses",
        b"changed",
    );
    assert!(!view
        .listing(&listing.agreement)
        .unwrap()
        .params
        .iter()
        .any(|p| p.quantity.id().code() == b"quote_currency"));
}

#[test]
fn product_session_is_distinct_from_expiry_and_spot_uses_its_own_quote_grid() {
    let mut view = View::new();
    publish(&mut view, "coinbase");
    let future = payload("coinbase/rest_product_cde_future.json");
    ingest(
        &mut view,
        "coinbase",
        "rest/product",
        &serde_json::to_vec(&future).unwrap(),
    );
    let listing = view.resolved_listings().next().unwrap();
    assert_close(&listing, "2026-12-07T22:00:00Z");
    assert!(listing
        .params
        .iter()
        .any(|p| p.quantity.id().code() == b"contract_expiry"));
    let mut spot = payload("coinbase/rest_product_spot.json");
    spot["product_id"] = "BTC-EUR".into();
    spot["quote_currency_id"] = "EUR".into();
    ingest(
        &mut view,
        "coinbase",
        "rest/product",
        &serde_json::to_vec(&spot).unwrap(),
    );
    let summary = payload("coinbase/account/rest_transaction_summary.json");
    ingest(
        &mut view,
        "coinbase",
        "rest/transaction_summary",
        &serde_json::to_vec(&summary).unwrap(),
    );
    let mut euro = view
        .resolved_listings()
        .find(|l| l.agreement.id().code() == b"BTC-EUR")
        .unwrap();
    assert!(matches!(
        euro.scheduled_trading_close(),
        ScheduledTradingClose::Absent
    ));
    let resolve = |listing: &Listing| {
        view.resolve_venue_terms(
            "coinbase",
            "fixture",
            "BTC-EUR",
            Some(listing),
            &[],
            &view.current_utc().unwrap(),
        )
    };
    assert!(
        resolve(&euro)
            .expect("native quote grid")
            .balance_grid
            .to_q()
            == codec::num::parse_q_str("coinbase", "rest/product", "quote_increment", "0.01")
                .unwrap()
    );
    euro.params
        .retain(|p| p.quantity.id().code() != b"quote_increment");
    assert!(matches!(
        resolve(&euro),
        Err("invalid_listing_quote_increment")
    ));
}

#[test]
fn futures_order_bounds_count_contracts_and_price_their_underlying_units() {
    use exact::num::{Sign, Q};

    let products = include_bytes!(
        "../../../rows/evidence/sources/0d01c7258d9488bb038e88ec2e5fa33787e2275f024509fd6212117b578a0ae2.json"
    );
    let mut view = View::new();
    publish(&mut view, "coinbase");
    ingest(&mut view, "coinbase", "rest/products", products);
    let summary = payload("coinbase/account/rest_transaction_summary.json");
    ingest(
        &mut view,
        "coinbase",
        "rest/transaction_summary",
        &serde_json::to_vec(&summary).unwrap(),
    );
    let page: Value = serde_json::from_slice(products).unwrap();
    let rows = page["products"].as_array().unwrap();
    assert_eq!(rows.len(), 100);
    let at = view.current_utc().unwrap();
    let read = |field: &str, row: &Value| {
        codec::num::parse_q_value("coinbase", "rest/products", field, &row[field]).unwrap()
    };
    for product in rows {
        let id = product["product_id"].as_str().unwrap();
        let terms = view
            .resolve_venue_terms("coinbase", "fixture", id, None, &[], &at)
            .unwrap();
        let Q::Of {
            sign: Sign::Pos,
            size,
        } = read("contract_size", &product["future_product_details"])
        else {
            panic!("invalid multiplier for {id}");
        };
        assert!(terms.contract_size == size.to_q(), "{id}");
        assert!(terms.least_fill.to_q() == Q::one(), "{id}");
        assert_eq!(
            terms.conditions.limit_mode(false, false).is_err(),
            product["view_only"].as_bool().unwrap(),
            "{id}"
        );

        // At one price tick the base ceiling binds. Give the order one
        // extra contract of depth so an erroneous larger range is visible.
        let maximum = read("base_max_size", product);
        let depth = maximum.add(&Q::one());
        let tick = terms.price_tick.to_q();
        let lots = |price| {
            terms
                .conditions
                .lots(&terms.least_fill, price, &depth)
                .unwrap()
        };
        let range = lots(&tick);
        assert!(range.first == read("base_min_size", product), "{id}");
        assert!(range.last == maximum, "{id}");

        // At the USD ceiling exactly one contract fits. One more tick
        // excludes it even when the contract multiplier is below one.
        let ceiling = read("quote_max_size", product).over(Sign::Pos, &size);
        assert!(lots(&ceiling).count() == Q::one(), "{id}");
        assert!(lots(&ceiling.add(&tick)).count().is_zero(), "{id}");
    }
}

#[test]
fn order_size_bounds_and_modes_follow_product_updates_in_their_native_units() {
    let mut view = View::new();
    for file in ["rest_product_spot", "rest_product_cde_future"] {
        let product = payload(&format!("coinbase/{file}.json"));
        let bytes = serde_json::to_vec(&product).unwrap();
        ingest(&mut view, "coinbase", "rest/product", &bytes);
        let listing = view
            .resolved_listings()
            .find(|l| l.agreement.id().code() == product["product_id"].as_str().unwrap().as_bytes())
            .unwrap();
        for name in [
            "base_min_size",
            "base_max_size",
            "quote_min_size",
            "quote_max_size",
        ] {
            let expected = codec::num::parse_q_str(
                "coinbase",
                "rest/product",
                name,
                product[name].as_str().unwrap(),
            )
            .unwrap();
            assert!(listing
                .params
                .iter()
                .any(|p| p.quantity.id().code() == name.as_bytes()
                    && matches!(&p.value, ParamValue::Scalar {value} if *value == expected)));
        }
        for name in [
            "limit_only",
            "cancel_only",
            "post_only",
            "view_only",
            "auction_mode",
            "is_disabled",
            "trading_disabled",
        ] {
            assert!(listing
                .params
                .iter()
                .any(|p| p.quantity.id().code() == name.as_bytes()
                    && matches!(p.value, ParamValue::Flag { value: false })));
        }
    }

    let mut status = payload("coinbase/ws_status.json");
    status["events"][0]["products"][0]["status"] = "limit_only".into();
    ingest(
        &mut view,
        "coinbase",
        "ws/advanced",
        &serde_json::to_vec(&status).unwrap(),
    );
    let spot = |v: &View| {
        v.resolved_listings()
            .find(|l| l.agreement.id().code() == b"BTC-USD")
            .unwrap()
    };
    let limited = |l: &Listing| {
        l.params.iter().any(|p| {
            p.quantity.id().code() == b"limit_only"
                && matches!(p.value, ParamValue::Flag { value: true })
        })
    };
    let current = spot(&view);
    assert!(limited(&current));
    assert!(current
        .params
        .iter()
        .any(|p| p.quantity.id().code() == b"min_market_funds"
            && matches!(&p.value,ParamValue::Scalar {value} if *value==exact::num::Q::one())));
    let mut update = payload("coinbase/rest_product_spot.json");
    ingest(
        &mut view,
        "coinbase",
        "rest/product",
        &serde_json::to_vec(&update).unwrap(),
    );
    assert!(!limited(&spot(&view)));
    for (field, bad) in [("limit_only", "false"), ("quote_min_size", "-1")] {
        update[field] = bad.into();
        assert!(codec::decode_frame(
            "coinbase",
            "rest/product",
            "fixture",
            1,
            &serde_json::to_vec(&update).unwrap()
        )
        .is_err());
        update[field] = Value::Null;
    }
}
