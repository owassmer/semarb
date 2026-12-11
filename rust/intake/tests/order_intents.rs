//! Every native PMUS intent in the retained account history survives the submission grammar.
//! These are serialization controls with no capital authorization and no transport dispatch.

use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

use exact::num::Q;
use exact::schema::Side;
use intake::order_wire::{
    OrderQtyWire, OutboundOrderIntent, TimeInForce, decode_order_wire, encode_order_submission,
    outbound_order_contexts,
};
use serde_json::Value;
use tape::record::{Direction, Envelope, Record, Seq};

#[path = "support/kalshi_capture.rs"]
mod kalshi_capture;

fn decimal(value: &str) -> Q {
    exact::decimal::read(value.as_bytes(), exact::decimal::Exponents::None).expect("native decimal")
}

fn assert_roundtrip(view: &view::View, intent: &OutboundOrderIntent, raw: &[u8]) {
    let envelope: Value = serde_json::from_slice(raw).expect("native submission envelope");
    let decoded =
        decode_order_wire(&intent.origin, &envelope["body"], view).expect("native decoder");
    assert_eq!(decoded.listing_code, intent.listing_code);
    assert!(decoded.side == intent.side);
    assert_eq!(decoded.tags, intent.context);
    assert!(
        matches!(decoded.qty, OrderQtyWire::ContractsAtLimit { qty, limit_price, max_fill_price: None }
        if qty == intent.qty && limit_price == intent.limit_price)
    );
}

fn precision_mutations(intent: &OutboundOrderIntent) -> [OutboundOrderIntent; 2] {
    let mut quantity = intent.clone();
    quantity.qty = quantity.qty.add(&decimal("0.000000000001"));
    let mut price = intent.clone();
    price.limit_price = price.limit_price.add(&decimal("0.000000000001"));
    [quantity, price]
}

#[test]
fn all_four_original_intents_preserve_context_quantity_and_yes_price() {
    let mut fold = intake::Fold::new();
    fold.load_default_venue_terms()
        .expect("retained source laws");
    let mut native = BTreeMap::new();
    let mut cut = 0;
    for path in evidence::list("20261205T073848Z/pmus") {
        let mut parts = evidence::file_name(&path).split('_');
        if parts.next() != Some("portfolio") || parts.next() != Some("activities") {
            continue;
        }
        let bytes = evidence::read(&path);
        let page: Value = serde_json::from_slice(&bytes).expect("original activities");
        cut += 1;
        let output = fold.take(&Envelope {
            seq: Seq(cut),
            stamp: tape::clock::now(),
            record: Record::Frame {
                stream_id: 0,
                origin: "polymarket-us".to_owned(),
                channel: "rest/activities".to_owned(),
                account: "native-intent-control".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: bytes,
            },
        });
        assert!(output.decode_error.is_none());
        for activity in page["activities"]
            .as_array()
            .expect("original activity inventory")
        {
            if activity["type"] != "ACTIVITY_TYPE_TRADE" {
                continue;
            }
            let trade = &activity["trade"];
            let execution = if trade["isAggressor"]
                .as_bool()
                .expect("native execution role")
            {
                &trade["aggressorExecution"]
            } else {
                &trade["passiveExecution"]
            };
            let order = &execution["order"];
            native
                .entry(order["intent"].as_str().expect("native intent").to_owned())
                .or_insert_with(|| {
                    (
                        order.clone(),
                        execution["transactTime"]
                            .as_str()
                            .expect("original execution time")
                            .to_owned(),
                    )
                });
        }
        if native.len() == 4 {
            break;
        }
    }
    assert_eq!(
        native.keys().map(String::as_str).collect::<BTreeSet<_>>(),
        BTreeSet::from([
            "ORDER_INTENT_BUY_LONG",
            "ORDER_INTENT_SELL_LONG",
            "ORDER_INTENT_BUY_SHORT",
            "ORDER_INTENT_SELL_SHORT"
        ])
    );
    for (native_intent, (body, written_at)) in native {
        let at = codec::num::parse_rfc3339("polymarket-us", &written_at)
            .expect("native execution clock");
        let decoded =
            decode_order_wire("polymarket-us", &body, fold.view()).expect("original native order");
        let OrderQtyWire::ContractsAtLimit {
            qty,
            limit_price,
            max_fill_price: None,
        } = &decoded.qty
        else {
            panic!("original fixed native order");
        };
        assert!(outbound_order_contexts("polymarket-us", decoded.side).contains(&decoded.tags));
        let intent = OutboundOrderIntent {
            origin: "polymarket-us".to_owned(),
            account: "native-intent-control".to_owned(),
            client_order_id: "unfunded-native-serialization-control".to_owned(),
            listing_code: decoded.listing_code.clone(),
            side: decoded.side,
            context: decoded.tags.clone(),
            qty: qty.clone(),
            limit_price: limit_price.clone(),
            worst_debit: Q::zero(),
            worst_loss: Q::zero(),
            time_in_force: TimeInForce::Day,
            post_only: false,
            deadline_monotonic_ns: 0,
        };
        let output: Value = serde_json::from_slice(
            &encode_order_submission(fold.view(), &intent, &at)
                .expect("source-preserving native encoder"),
        )
        .expect("native envelope");
        assert_eq!(output["body"]["intent"], native_intent);
        let repeated = decode_order_wire("polymarket-us", &output["body"], fold.view())
            .expect("wire roundtrip");
        assert!(
            repeated == decoded,
            "native intent, quantity or YES price changed"
        );
        for changed in precision_mutations(&intent) {
            assert!(
                encode_order_submission(fold.view(), &changed, &at).is_err(),
                "formatting must not change the certified native quantity or limit"
            );
        }

        let mut missing = intent.clone();
        missing.context.retain(|(key, _)| key != "native_intent");
        assert!(encode_order_submission(fold.view(), &missing, &at).is_err());
        let mut conflicting = intent.clone();
        conflicting.side = match intent.side {
            Side::Buy => Side::Sell,
            Side::Sell => Side::Buy,
        };
        assert!(encode_order_submission(fold.view(), &conflicting, &at).is_err());
        let mut duplicate = intent;
        duplicate
            .context
            .push(("native_intent".to_owned(), native_intent));
        assert!(encode_order_submission(fold.view(), &duplicate, &at).is_err());
        let mut missing_native = body;
        missing_native
            .as_object_mut()
            .expect("native order object")
            .remove("intent");
        assert!(
            decode_order_wire("polymarket-us", &missing_native, fold.view()).is_err(),
            "side alone cannot select a cash or prepaid-NO basis"
        );
    }
}

#[test]
fn original_kalshi_execution_coordinates_preserve_native_direction_and_precision() {
    let source_directory = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let terms =
        std::fs::read(source_directory.join("kalshi.json")).expect("retained source declarations");
    let (fold, account) = kalshi_capture::fold(&terms, &source_directory);
    let ledger = fold
        .view()
        .account("kalshi", &account, &codec::num::usd_asset())
        .expect("native account");
    let mut observed = 0;
    let mut directions = BTreeSet::new();
    for input in ledger.fee_posting_inputs.values() {
        let fill = &ledger.fills[&input.record_id];
        let contexts = outbound_order_contexts("kalshi", fill.side);
        assert_eq!(contexts.len(), 1);
        let intent = OutboundOrderIntent {
            origin: "kalshi".to_owned(),
            account: account.clone(),
            client_order_id: "unfunded-native-serialization-control".to_owned(),
            listing_code: String::from_utf8(input.listing.id().code().to_vec())
                .expect("native listing code"),
            side: fill.side,
            context: contexts[0].clone(),
            qty: input.quantity.clone(),
            limit_price: input.yes_price.clone(),
            worst_debit: Q::zero(),
            worst_loss: Q::zero(),
            time_in_force: TimeInForce::Day,
            post_only: false,
            deadline_monotonic_ns: 0,
        };
        let raw = encode_order_submission(fold.view(), &intent, &input.executed_at)
            .expect("original source-bound native coordinates");
        assert_roundtrip(fold.view(), &intent, &raw);
        for changed in precision_mutations(&intent) {
            assert!(encode_order_submission(fold.view(), &changed, &input.executed_at).is_err());
        }
        let mut contradictory = intent.clone();
        contradictory.side = match fill.side {
            Side::Buy => Side::Sell,
            Side::Sell => Side::Buy,
        };
        assert!(encode_order_submission(fold.view(), &contradictory, &input.executed_at).is_err());
        directions.insert(matches!(fill.side, Side::Buy));
        observed += 1;
    }
    assert_eq!(observed, 208);
    assert_eq!(directions.len(), 2);
}

#[test]
fn current_coinbase_native_wire_requires_its_exact_observed_cut_and_utc() {
    use view::terms::TermParameterQuery;

    let product: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/rest_product_spot.json"
    ))
    .expect("original native product");
    let fees: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/account/rest_transaction_summary.json"
    ))
    .expect("original fee observation");
    let trades: Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/ws_market_trades_snapshot.json"
    ))
    .expect("original native execution prices");
    let mut fold = intake::Fold::new();
    fold.load_default_venue_terms()
        .expect("retained publisher declarations");
    let account = "native-coinbase-observation-control";
    for (cut, channel, document) in [
        (1, "rest/product", &product),
        (2, "ws/market", &trades),
        (3, "rest/transaction_summary", &fees),
    ] {
        let wall_ns = intake::archive::observation_time_ns(
            document["captured_utc"]
                .as_str()
                .expect("original receipt UTC"),
        )
        .expect("native observation clock");
        let output = fold.take(&Envelope {
            seq: Seq(cut),
            stamp: tape::clock::Stamp {
                wall_ns,
                monotonic_ns: cut,
            },
            record: Record::Frame {
                stream_id: 0,
                origin: "coinbase".to_owned(),
                channel: channel.to_owned(),
                account: account.to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: serde_json::to_vec(&document["payload"])
                    .expect("original native response"),
            },
        });
        assert!(output.decode_error.is_none());
    }
    let wall_ns =
        intake::archive::observation_time_ns(fees["captured_utc"].as_str().expect("original UTC"))
            .expect("native observation clock");
    let at = view::terms::utc_from_wall_ns(wall_ns);
    let body = &product["payload"];
    let trade = &trades["payload"]["events"][0]["trades"][0];
    assert_eq!(trade["product_id"], body["product_id"]);
    // The native execution supplies its actual base quantity and traded price. Reusing
    // those coordinates tests serialization, not available depth or account authorization.
    let intent = OutboundOrderIntent {
        origin: "coinbase".to_owned(),
        account: account.to_owned(),
        client_order_id: "unfunded-native-serialization-control".to_owned(),
        listing_code: body["product_id"]
            .as_str()
            .expect("native product")
            .to_owned(),
        side: Side::Buy,
        context: outbound_order_contexts("coinbase", Side::Buy)[0].clone(),
        qty: decimal(trade["size"].as_str().expect("native base quantity")),
        limit_price: decimal(trade["price"].as_str().expect("native trade price")),
        worst_debit: Q::zero(),
        worst_loss: Q::zero(),
        time_in_force: TimeInForce::Day,
        post_only: false,
        deadline_monotonic_ns: 0,
    };
    let raw = intake::order_wire::encode_order_submission_query(
        fold.view(),
        &intent,
        TermParameterQuery::Observed { at: &at, cut: 3 },
    )
    .expect("native source at its original point");
    assert_roundtrip(fold.view(), &intent, &raw);
    assert!(
        encode_order_submission(fold.view(), &intent, &at).is_err(),
        "a current observation does not establish an issuer-effective interval"
    );
    for (instant, cut) in [
        (at.clone(), 4),
        (view::terms::utc_from_wall_ns(wall_ns - 1), 3),
        (view::terms::utc_from_wall_ns(wall_ns + 1), 3),
    ] {
        assert!(
            intake::order_wire::encode_order_submission_query(
                fold.view(),
                &intent,
                TermParameterQuery::Observed { at: &instant, cut }
            )
            .is_err()
        );
    }
    for changed in precision_mutations(&intent) {
        assert!(
            intake::order_wire::encode_order_submission_query(
                fold.view(),
                &changed,
                TermParameterQuery::Observed { at: &at, cut: 3 }
            )
            .is_err()
        );
    }
    let mut indicative = intent;
    indicative.limit_price = decimal(
        body["price"]
            .as_str()
            .expect("original indicative product price"),
    );
    assert!(
        intake::order_wire::encode_order_submission_query(
            fold.view(),
            &indicative,
            TermParameterQuery::Observed { at: &at, cut: 3 }
        )
        .is_err(),
        "the original product's off-tick indicative price cannot silently become another native limit"
    );
}
