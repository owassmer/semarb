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

fn ingest(view: &mut view::Folded, origin: &str, channel: &str, bytes: &[u8]) {
    let cut = view.cut_u64();
    let stamp = Stamp {
        wall_ns: 1_796_592_000_000_000_000,
        monotonic_ns: cut,
    };
    for event in codec::declared_frame(origin, channel, "fixture", 1, bytes).unwrap() {
        view.apply(cut, stamp, &event);
    }
}

fn publish(view: &mut view::Folded, origin: &str) {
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

fn assert_resolution(listing: &Listing, expected: Option<&str>) {
    let mut fields = listing.params.iter().filter(|p| {
        p.quantity.id().registry() == b"term" && p.quantity.id().code() == b"resolution time"
    });
    if let Some(utc) = expected {
        let ParamValue::Instant { value } = &fields.next().expect("issued resolution").value else {
            panic!("resolution must be a typed instant")
        };
        assert!(value.ticks_ns() == codec::num::parse_rfc3339("utc", utc).unwrap().ticks_ns());
    }
    assert!(fields.next().is_none());
}

#[test]
fn issued_clock_and_shared_fixing_require_the_current_product_schedule() {
    // alphard_ibkr_union 90169, unmodified ContractData including session hours.
    let raw = include_bytes!("../../../../rows/evidence/fixtures/ibkr/cfbtc-contract.pb");
    let mut view = view::Folded::default();
    ingest(&mut view, "ibkr", "tws/v228", raw);
    let original = view.resolved_listings().next().unwrap();
    let listing = |v: &View| v.listing(&original.agreement).unwrap();
    let fixing = |l: &Listing| {
        let event = l.params.iter().find(|p| p.quantity.id().code() == b"event")?;
        let ParamValue::Agreement { agreement } = &event.value else {
            panic!("event must name a fixing agreement")
        };
        Some(agreement.clone())
    };
    assert!(matches!(
        original.scheduled_trading_close(),
        ScheduledTradingClose::Absent
    ));
    assert!(fixing(&original).is_none());
    assert_resolution(&original, None);
    let broker = codec::num::parse_rfc3339("utc", "2026-12-13T22:15:00Z").unwrap();
    assert!(original.params.iter().any(|p| {
        p.quantity.id().code() == b"broker last trade"
            && matches!(&p.value, ParamValue::Instant { value } if value.ticks_ns() == broker.ticks_ns())
    }));
    publish(&mut view, "ibkr");
    let issued = listing(&view);
    assert_close(&issued, "2026-12-13T06:00:00Z");
    assert_resolution(&issued, Some("2026-12-13T06:00:00Z"));
    for (utc, retired) in [
        ("2026-12-13T05:59:59Z", false),
        ("2026-12-13T06:00:00Z", true),
        ("2026-12-13T07:00:00Z", true),
    ] {
        let at = codec::num::parse_rfc3339("utc", utc).unwrap();
        assert_eq!(
            view::liquidity::retired(&view, "ibkr", &issued, &at),
            retired
        );
    }
    let midnight = fixing(&issued).unwrap();
    let terms = view
        .resolve_venue_terms(
            "ibkr",
            "",
            "CFBTC_12132600_45700_YES",
            None,
            &[],
            &view.current_utc().unwrap(),
        )
        .unwrap();
    assert!(terms
        .term_ids_used
        .iter()
        .any(|id| id == "ibkr.cfbtc_trading_close"));
    let sources = view.governing_sources_for_terms("ibkr", &terms.term_ids_used);
    assert!(sources
        .iter()
        .any(|v| v.source.id().code() == b"forecastex_cfbtc"));

    let amend = |v: &mut view::Folded, time: &[u8; 5]| {
        let mut bytes = *raw;
        let index = bytes.windows(5).position(|w| w == b"12 AM").unwrap();
        bytes[index..index + 5].copy_from_slice(time);
        ingest(v, "ibkr", "tws/v228", &bytes);
    };
    amend(&mut view, b"01 AM");
    assert_close(&listing(&view), "2026-12-13T07:00:00Z");
    assert_resolution(&listing(&view), Some("2026-12-13T07:00:00Z"));
    assert!(fixing(&listing(&view)).unwrap() != midnight);
    assert!(view.check_contract_listing(&issued).is_err());
    amend(&mut view, b"xx AM");
    assert!(matches!(
        listing(&view).scheduled_trading_close(),
        ScheduledTradingClose::Absent
    ));
    assert!(fixing(&listing(&view)).is_none());
    assert_resolution(&listing(&view), None);
    amend(&mut view, b"12 AM");
    assert!(fixing(&listing(&view)) == Some(midnight));
    ingest(
        &mut view,
        codec::provenance::DOCUMENT_ORIGIN,
        "forecastex_cfbtc",
        b"revision",
    );
    let withdrawn = listing(&view);
    assert!(matches!(
        withdrawn.scheduled_trading_close(),
        ScheduledTradingClose::Absent
    ));
    assert!(fixing(&withdrawn).is_none());
    assert_resolution(&withdrawn, None);
    assert!(withdrawn
        .params
        .iter()
        .any(|p| p.quantity.id().code() == b"side"));
    assert!(view
        .governing_sources_for_terms("ibkr", &terms.term_ids_used)
        .is_empty());
    let mut dependencies = view
        .contract_field_terms(&withdrawn)
        .into_iter()
        .map(|term| term.id.as_str())
        .collect::<Vec<_>>();
    dependencies.sort_unstable();
    assert_eq!(
        dependencies,
        ["ibkr.cfbtc_trading_close", "ibkr.forecastex_contract_spec"]
    );
}

#[test]
fn independent_close_disagreement_prevents_execution_and_fixing_join() {
    use exact::name::{Quantity, Scoped};
    use exact::schema::Param;
    let raw = include_bytes!("../../../../rows/evidence/fixtures/ibkr/cfbtc-contract.pb");
    let mut view = view::Folded::default();
    ingest(&mut view, "ibkr", "tws/v228", raw);
    publish(&mut view, "ibkr");
    let listing = view.resolved_listings().next().unwrap();
    assert_close(&listing, "2026-12-13T06:00:00Z");
    let cut = view.cut_u64();
    view.apply(
        cut,
        Stamp {
            wall_ns: 1_796_592_000_000_000_000,
            monotonic_ns: cut,
        },
        &view::Event::AgreementTerms {
            agreement: codec::ibkr::contract_agreement(954990918),
            params: vec![Param {
                quantity: Quantity::of(Scoped::of(b"term", b"close time")),
                value: ParamValue::Instant {
                    value: codec::num::parse_rfc3339("utc", "2026-12-13T07:00:00Z").unwrap(),
                },
            }],
        },
    );
    let revised = view.listing(&listing.agreement).unwrap();
    assert_resolution(&revised, Some("2026-12-13T06:00:00Z"));
    assert!(matches!(
        revised.scheduled_trading_close(),
        ScheduledTradingClose::Conflicting(_)
    ));
    assert!(!revised
        .params
        .iter()
        .any(|p| p.quantity.id().code() == b"event"));
    assert!(view::liquidity::retired(
        &view,
        "ibkr",
        &revised,
        &view.current_utc().unwrap()
    ));
}

#[test]
fn asset_trading_ends_at_the_window_only_with_current_issuer_evidence() {
    let mut view = view::Folded::default();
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
    let mut view = view::Folded::default();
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

/// The lifecycle messages state a market's schedule, bands, rules and strike, and its event's
/// series. They state no market type, so the binary settlement term, which the market type
/// selects, comes into force when the catalogue states it. Here that is a catalogue record
/// for the recorded market stating its market_type, as GET /markets states it.
#[test]
fn lifecycle_declaration_supplies_the_same_economic_inputs_as_the_catalogue() {
    let mut view = view::Folded::default();
    publish(&mut view, "kalshi");
    let mut ticker = String::new();
    for file in ["lifecycle_event_lifecycle", "lifecycle_created"] {
        let frame = payload(&format!("kalshi/{file}.json"));
        if let Some(market) = frame["msg"]["market_ticker"].as_str() {
            ticker = market.to_owned();
        }
        ingest(
            &mut view,
            "kalshi",
            "ws/v2",
            &serde_json::to_vec(&frame).unwrap(),
        );
    }
    let catalogue = serde_json::json!({"market": {"ticker": ticker, "market_type": "binary"}});
    ingest(&mut view, "kalshi", "rest/markets", &serde_json::to_vec(&catalogue).unwrap());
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
fn status_increments_do_not_replace_product_cash_or_lot_terms() {
    // USDT-USD, 0735Z receipt 4870 (product fields) and 18283 (status row).
    let product = serde_json::json!({"product_id":"USDT-USD","product_type":"SPOT","base_currency_id":"USDT","quote_currency_id":"USD","price_increment":"0.00001","base_increment":"0.01","quote_increment":"0.00001","status":"online"});
    let mut status = payload("coinbase/ws_status.json");
    status["events"][0]["products"] = serde_json::json!([{"base_currency":"USDT","base_increment":"0.01","display_name":"USDT/USD","id":"USDT-USD","min_market_funds":"1","product_type":"SPOT","quote_currency":"USD","quote_increment":"0.01","status":"online","status_message":""}]);
    let rest = serde_json::to_vec(&serde_json::json!({"products":[product]})).unwrap();
    let ws = serde_json::to_vec(&status).unwrap();
    let decimal = |text| codec::num::parse_q_str("coinbase", "rest/products", "increment", text).unwrap();
    for status_first in [false, true] {
        let mut view = view::Folded::default();
        let value = |v: &View, name: &[u8]| v.listing_param_scalar("coinbase", "USDT-USD", name);
        if status_first {
            ingest(&mut view, "coinbase", "ws/advanced", &ws);
            assert!(value(&view, b"quote_increment").is_none());
            assert!(value(&view, b"least_fill").is_none());
        }
        ingest(&mut view, "coinbase", "rest/products", &rest);
        ingest(&mut view, "coinbase", "ws/advanced", &ws);
        assert!(value(&view, b"quote_increment") == Some(decimal("0.00001")));
        assert!(value(&view, b"price_tick") == Some(decimal("0.00001")));
        assert!(value(&view, b"status_quote_increment") == Some(decimal("0.01")));
        assert!(value(&view, b"min_market_funds") == Some(decimal("1")));
        let mut changed = status.clone();
        changed["events"][0]["products"][0]["base_increment"] = "0.1".into();
        ingest(&mut view, "coinbase", "ws/advanced", &serde_json::to_vec(&changed).unwrap());
        assert!(value(&view, b"least_fill") == Some(decimal("0.01")));
        assert!(value(&view, b"status_base_increment") == Some(decimal("0.1")));
    }
}

#[test]
fn index_point_evidence_is_order_independent_and_never_a_cash_unit() {
    let mut page = payload("polymarket-us/catalog/equity_windows.json");
    let decode = |bytes: &[u8]| codec::declared_frame("polymarket-us", "rest/markets", "", 1, bytes);
    let events = decode(&serde_json::to_vec(&page).unwrap()).unwrap();
    let markets = page["markets"].as_array().unwrap();
    assert_eq!(markets.len(), 4);
    for market in markets {
        let terms = &market["assetPriceTerms"];
        let slug = market["slug"].as_str().unwrap().as_bytes();
        let params = events.iter().find_map(|event| {
            let view::Event::ListingDeclared { listing, params, .. } = event else { return None };
            (listing.id().code() == slug).then_some(params)
        }).unwrap();
        let symbol = terms["asset"]["symbol"].as_str().unwrap().as_bytes();
        assert!(params.iter().any(|p| p.quantity.id().code() == b"opening_index_unit"
            && matches!(&p.value, ParamValue::Quantity { quantity }
                if quantity.id().registry() == b"polymarket-us index points" && quantity.id().code() == symbol)));
        assert!(!params.iter().any(|p| p.quantity.id().code() == b"asset_price_currency"));
        // Repeat with the denomination token before its class and symbol.
        let reversed = format!(
            r#"{{"markets":[{{"slug":{},"assetPriceTerms":{{"priceToBeat":{},"asset":{}}}}}]}}"#,
            market["slug"], terms["priceToBeat"], terms["asset"]
        );
        let reordered = decode(reversed.as_bytes()).unwrap();
        let view::Event::ListingDeclared { params: after, .. } = &reordered[0] else {
            panic!("missing reordered declaration")
        };
        for name in [b"price_to_beat".as_slice(), b"opening_index_unit"] {
            let parameter = params.iter().find(|p| p.quantity.id().code() == name).unwrap();
            assert!(after.contains(parameter));
        }
    }
    let accepted = |page: &Value| decode(&serde_json::to_vec(page).unwrap()).is_ok();
    let term = "assetPriceTerms";
    page["markets"][0][term]["priceToBeat"]["currency"] = "USD".into();
    assert!(!accepted(&page));
    page["markets"][0][term]["asset"]["assetClass"] = "ASSET_CLASS_CRYPTO".into();
    assert!(accepted(&page));
    page["markets"][0][term]["strike"] = serde_json::json!({"currency":"EUR"});
    assert!(!accepted(&page));
    page["markets"][0][term]["strike"] = Value::Null;
    page["markets"][0][term]["priceToBeat"]["currency"] = "".into();
    assert!(!accepted(&page));
    page["markets"][0][term]["asset"]["assetClass"] = "ASSET_CLASS_EQUITY".into();
    page["markets"][0][term]["asset"]["symbol"] = Value::Null;
    assert!(!accepted(&page));
    page["markets"][0][term] = Value::Null;
    page["markets"][0]["bestBidQuote"] = serde_json::json!({"currency":""});
    assert!(!accepted(&page));
}

#[test]
fn product_session_is_distinct_from_expiry_and_spot_uses_its_own_quote_grid() {
    let mut view = view::Folded::default();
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
    assert_resolution(&listing, None);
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
        "../../../../rows/evidence/sources/0d01c7258d9488bb038e88ec2e5fa33787e2275f024509fd6212117b578a0ae2.json"
    );
    let mut view = view::Folded::default();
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
    let mut view = view::Folded::default();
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
        assert!(codec::declared_frame(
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

/// Each one-sided strike type a Kalshi binary market states selects its declared measured term
/// (kalshi.json, kalshi.strike_*): the market pays one dollar on the value Kalshi determines for
/// it, compared with the strike its type reads, strictly or inclusively as the type's name says.
/// The term names no published series, so the award pays on this listing's own determination.
/// A strike type the terms do not declare (between, custom, structured) keeps the binary term and
/// no program.
#[test]
fn a_kalshi_strike_type_declares_the_markets_program() {
    let q = |text: &str| exact::decimal::read(text.as_bytes(), exact::decimal::Exponents::None).expect("decimal");
    let recorded = payload("kalshi/rest_market_catalog.json");
    let market = |strike_type: &str, field: &str| {
        let mut market = recorded["markets"][0].clone();
        let object = market.as_object_mut().unwrap();
        for key in ["mve_selected_legs", "mve_collection_ticker", "floor_strike", "cap_strike", "custom_strike"] {
            object.remove(key);
        }
        object.insert("ticker".into(), "KXTEST-26DEC14-T85".into());
        object.insert("strike_type".into(), strike_type.into());
        object.insert(field.into(), 85.into());
        serde_json::json!({"markets": [market], "cursor": ""})
    };
    let cases = [
        ("greater", "floor_strike", ["0", "0", "1"]),
        ("greater_or_equal", "floor_strike", ["0", "1", "1"]),
        ("less", "cap_strike", ["1", "0", "0"]),
        ("less_or_equal", "cap_strike", ["1", "1", "0"]),
    ];
    for (strike_type, field, paid) in cases {
        let mut view = view::Folded::default();
        publish(&mut view, "kalshi");
        ingest(&mut view, "kalshi", "rest/markets", &serde_json::to_vec(&market(strike_type, field)).unwrap());
        let listing = view.resolved_listings().next().unwrap();
        let (term, spec) = view.public_spec(&listing).unwrap().unwrap();
        assert!(term.id == format!("kalshi.strike_{strike_type}"), "{strike_type} selected {}", term.id);
        let award = spec.award(&listing).unwrap().unwrap();
        assert!(matches!(&award.pays_on, view::terms::PaysOn::Determination(of) if *of == listing.agreement));
        for (value, paid) in ["84.99", "85", "85.01"].into_iter().zip(paid) {
            assert!(award.normal.amount(&q(value)) == q(paid), "{strike_type} at {value}");
        }
        assert!(award.upper == Some(exact::num::Q::one()));
    }
    // Between: one dollar from the floor through the cap, both included: a step up at the floor
    // and a step down past the cap.
    {
        let mut between = market("between", "floor_strike");
        between["markets"][0].as_object_mut().unwrap().insert("cap_strike".into(), 90.into());
        let mut view = view::Folded::default();
        publish(&mut view, "kalshi");
        ingest(&mut view, "kalshi", "rest/markets", &serde_json::to_vec(&between).unwrap());
        let listing = view.resolved_listings().next().unwrap();
        let (term, spec) = view.public_spec(&listing).unwrap().unwrap();
        assert!(term.id == "kalshi.strike_between", "between selected {}", term.id);
        let award = spec.award(&listing).unwrap().unwrap();
        for (value, paid) in [("84.99", "0"), ("85", "1"), ("87.5", "1"), ("90", "1"), ("90.01", "0")] {
            assert!(award.amount(&q(value)) == q(paid), "between at {value}");
            assert!(award.contains(&q(paid)));
        }
        assert!(award.upper == Some(exact::num::Q::one()));
    }
    for strike_type in ["custom", "structured"] {
        let mut view = view::Folded::default();
        publish(&mut view, "kalshi");
        ingest(&mut view, "kalshi", "rest/markets", &serde_json::to_vec(&market(strike_type, "floor_strike")).unwrap());
        let listing = view.resolved_listings().next().unwrap();
        let (term, spec) = view.public_spec(&listing).unwrap().unwrap();
        assert!(term.id == "kalshi.binary_settlement", "{strike_type} selected {}", term.id);
        assert!(spec.award(&listing).unwrap().is_none());
    }
}

#[test]
fn pmus_crypto_range_and_one_touch_terms_bind_automated_families_and_exclude_hand_listed_yearly() {
    use exact::amount::NearestRule;
    use view::terms::{FixingRounding, PaysOn};

    let raw = include_bytes!("../../../../rows/evidence/fixtures/polymarket-us/range_and_one_touch.json");
    let mut view = view::Folded::default();
    publish(&mut view, "polymarket-us");
    ingest(&mut view, "polymarket-us", "rest/markets", raw);
    let spec_of = |v: &view::Folded, slug: &str| {
        let listing = v.resolved_listing_by_code("polymarket-us", slug).unwrap();
        let (term, spec) = v.public_spec(&listing).unwrap().unwrap();
        (listing, term.id.clone(), spec.clone())
    };
    let q = |s: &str| {
        let neg = s.as_bytes().first() == Some(&b'-');
        let body = if neg { &s[1..] } else { s };
        let (whole, frac) = match body.split_once('.') {
            Some((w, f)) => (w, f),
            None => (body, ""),
        };
        let mut scale = exact::num::PosMag::one();
        for _ in 0..frac.len() {
            scale = scale.mul(&exact::num::PosMag::from_u64(10).unwrap());
        }
        let digits: u64 = format!("{whole}{frac}").parse().unwrap();
        let sign = if neg { exact::num::Sign::Neg } else { exact::num::Sign::Pos };
        exact::num::Q::from_u64(digits).over(sign, &exact::num::PosQ::whole(scale))
    };

    // Hourly interior range bucket: closed [53.00, 53.99] via two-leg MeasuredAward, HalfUp.
    let (listing, term_id, spec) = spec_of(&view, "cpcsol-sol-range-hr-2026-12-16-2300z-53");
    assert_eq!(term_id, "pmus.crypto.range_interior");
    let award = spec.award(&listing).unwrap().unwrap();
    assert_eq!(award.further.len(), 1);
    let PaysOn::Observation(fixing) = &award.pays_on else { panic!("observation fixing") };
    assert_eq!(fixing.series.id, "SOLUSD_RTI");
    let (_, round) = FixingRounding::split_fixing(fixing).unwrap();
    assert_eq!(round, Some(FixingRounding { places: 2, mode: NearestRule::HalfUp }));
    for (x, paid) in [("52.99", "0"), ("53", "1"), ("53.5", "1"), ("53.99", "1"), ("54", "0")] {
        assert!(award.amount(&q(x)) == q(paid), "interior range at {x}");
        assert!(award.contains(&q(paid)));
    }
    assert!(award.upper == Some(exact::num::Q::one()));

    // Hourly range tails (below & above).
    let (below_l, below_id, below_spec) = spec_of(&view, "cpcsol-sol-range-hr-2026-12-16-2300z-below-48");
    assert_eq!(below_id, "pmus.crypto.range_below");
    let below_award = below_spec.award(&below_l).unwrap().unwrap();
    assert!(below_award.amount(&q("47.99")) == q("1") && below_award.amount(&q("48")) == q("0"));

    let (above_l, above_id, above_spec) = spec_of(&view, "cpcsol-sol-range-hr-2026-12-16-2300z-above-60");
    assert_eq!(above_id, "pmus.crypto.range_above");
    let above_award = above_spec.award(&above_l).unwrap().unwrap();
    assert!(above_award.amount(&q("59.99")) == q("0") && above_award.amount(&q("60")) == q("1"));

    // Monthly & weekly One-Touch: rolling 60s 20% trimmed mean, windows=inside, HalfUp.
    for (slug, expected_id, expected_op, at_paid) in [
        ("cpc-btc-hit-h-m-2026-12-65000", "pmus.crypto.one_touch_reaches", b"running_max".as_slice(), ("64999.99", "0", "65000", "1")),
        ("cpc-btc-hit-h-w-2026-12-18-57500", "pmus.crypto.one_touch_reaches", b"running_max".as_slice(), ("57499.99", "0", "57500", "1")),
        ("cpc-btc-hit-l-m-2026-12-40000", "pmus.crypto.one_touch_dips", b"running_min".as_slice(), ("40000", "1", "40000.01", "0")),
    ] {
        let (l, id, s) = spec_of(&view, slug);
        assert_eq!(id, expected_id, "{slug}");
        let aw = s.award(&l).unwrap().unwrap();
        let PaysOn::Observation(fix) = &aw.pays_on else { panic!("one-touch fixing") };
        assert_eq!(fix.series.id, "BRTI");
        let (raw_ops, round) = FixingRounding::split_fixing(fix).unwrap();
        assert_eq!(round, Some(FixingRounding { places: 2, mode: NearestRule::HalfUp }));
        assert_eq!(raw_ops.len(), 2);
        assert_eq!(raw_ops[1].op.1.as_slice(), expected_op);
        assert!(raw_ops[1].params.contains_key(&(b"parameter".to_vec(), b"windows".to_vec())));
        assert!(aw.amount(&q(at_paid.0)) == q(at_paid.1) && aw.amount(&q(at_paid.2)) == q(at_paid.3));
    }

    // Open-universe horizon control: a newly introduced automated horizon (`quarterly`, empty
    // `marketType`) binds `pmus.crypto.range_interior` automatically with zero closed horizon list.
    let mut novel_horizon: serde_json::Value = serde_json::from_slice(raw).unwrap();
    let sol = novel_horizon["markets"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|m| m["slug"] == "cpcsol-sol-range-hr-2026-12-16-2300z-53")
        .unwrap();
    sol["slug"] = serde_json::json!("cpcsol-sol-range-qtr-2026-12-31-53");
    sol["assetPriceTerms"]["horizon"] = serde_json::json!("quarterly");
    let novel_bytes = serde_json::to_vec(&novel_horizon).unwrap();
    ingest(&mut view, "polymarket-us", "rest/markets", &novel_bytes);
    let (qtr_l, qtr_id, qtr_spec) = spec_of(&view, "cpcsol-sol-range-qtr-2026-12-31-53");
    assert_eq!(qtr_id, "pmus.crypto.range_interior");
    assert!(qtr_spec.award(&qtr_l).unwrap().is_some());

    // Hand-listed yearly markets carry `marketType: "futures"` and state their own 20% trimmed-mean
    // statistic in their description; they must NOT bind automated simple-average `range_interior`
    // and instead remain on `pmus.binary` for System One to compile from their own rules.
    let (yr_l, yr_id, yr_spec) = spec_of(&view, "cpc-btc-pricerange-yr-12-31-2026-42500");
    assert_ne!(yr_id, "pmus.crypto.range_interior");
    assert!(yr_spec.award(&yr_l).unwrap().is_none());
}
