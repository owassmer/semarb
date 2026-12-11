use exact::certificate::Verdict;
use exact::conservation::check_execution_quantity;
use view::{Event, Stamp, View};

const ORDERS: &[u8] = include_bytes!(
    "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_orders.json"
);
const FILLS: &[u8] = include_bytes!(
    "../../../rows/evidence/fixtures/kalshi/account/rest_portfolio_fills.json"
);

fn payload(fixture: &[u8]) -> serde_json::Value {
    serde_json::from_slice::<serde_json::Value>(fixture).expect("retained fixture")["payload"].clone()
}

fn fold(view: &mut View, cut: u64, channel: &str, value: &serde_json::Value) {
    let bytes = serde_json::to_vec(value).expect("native JSON");
    let events = codec::decode_frame("kalshi", channel, "native-statement-control", 1, &bytes)
        .expect("native account response");
    for event in events {
        view.apply(cut, Stamp { wall_ns: cut, monotonic_ns: cut }, &event);
    }
}

#[test]
fn native_canceled_order_closes_1037_executions_not_1100_initial_quantity() {
    let orders = payload(ORDERS);
    let fills = payload(FILLS);
    let raw = &orders["orders"][0];
    let order_id = raw["order_id"].as_str().expect("native order ID");
    let client_id = raw["client_order_id"].as_str().expect("native client ID");
    assert_ne!(order_id, client_id);
    let mut view = View::new();
    fold(&mut view, 1, "rest/orders", &orders);
    fold(&mut view, 2, "rest/fills", &fills);
    assert_eq!(view.exchange_order_id_for("kalshi", "native-statement-control", client_id)
        .as_deref(), Some(order_id));
    let ledger = view.account("kalshi", "native-statement-control", &codec::num::usd_asset())
        .expect("native account");
    let order = ledger.orders.get(order_id).expect("canceled order");
    assert!(order.terminal);
    let final_quantity = &order.filled.as_ref().expect("explicit cumulative fill quantity").amount;
    let quantities: Vec<_> = ledger.fills.values().filter(|fill| fill.order_id == order_id)
        .map(|fill| fill.qty.clone()).collect();
    assert_eq!(quantities.len(), 2);
    assert!(matches!(check_execution_quantity(final_quantity, &quantities), Verdict::Established { .. }));
    assert!(matches!(check_execution_quantity(&order.size.amount, &quantities), Verdict::Refuted { .. }));
    assert!(ledger.order_statements[order_id].iter().any(|statement| {
        statement.terminal && statement.executed_quantity.as_ref() == Some(final_quantity)
            && view.has_retained_source(&statement.source)
    }));
    // A final execution count is genuine source evidence, but cannot by itself release cash.
    assert!(view.reconciled_order_postings("kalshi", "native-statement-control",
        &codec::num::usd_asset(), client_id).is_none());

    fold(&mut view, 3, "rest/fills", &fills);
    assert_eq!(view.account("kalshi", "native-statement-control", &codec::num::usd_asset())
        .expect("account").fills.len(), 2, "redelivery preserves native execution identity");

    let mut changed = fills.clone();
    changed["fills"][0]["order_id"] = serde_json::json!("adverse-different-native-order");
    fold(&mut view, 4, "rest/fills", &changed);
    assert!(!view.account("kalshi", "native-statement-control", &codec::num::usd_asset())
        .expect("account").conflicts.is_empty(), "one execution ID cannot silently move to another order");
}

#[test]
fn another_native_fill_identity_is_a_separate_execution_not_a_replay() {
    let orders = payload(ORDERS);
    let mut fills = payload(FILLS);
    let mut additional = fills["fills"][0].clone();
    additional["fill_id"] = serde_json::json!("adverse-distinct-execution");
    additional["trade_id"] = serde_json::json!("adverse-distinct-execution");
    fills["fills"].as_array_mut().expect("fills array").push(additional);
    let order_id = orders["orders"][0]["order_id"].as_str().expect("order ID");
    let mut view = View::new();
    fold(&mut view, 1, "rest/orders", &orders);
    fold(&mut view, 2, "rest/fills", &fills);
    let ledger = view.account("kalshi", "native-statement-control", &codec::num::usd_asset()).expect("account");
    let quantities: Vec<_> = ledger.fills.values().filter(|fill| fill.order_id == order_id)
        .map(|fill| fill.qty.clone()).collect();
    assert_eq!(quantities.len(), 3);
    assert!(matches!(check_execution_quantity(&ledger.orders[order_id].filled.as_ref().expect("final quantity").amount,
        &quantities), Verdict::Refuted { .. }));
    assert!(ledger.orders[order_id].terminal);
    assert!(codec::accounting::compile_order_closures(&view).iter()
        .all(|event| !matches!(event, Event::AccountEvidence { fact: view::AccountFact::OrderPostingClosure { .. }, .. })));
}
#[test]
fn a_native_cancel_queue_is_not_a_terminal_cash_statement() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/coinbase/account/usd_order_settlement.json"
    )).expect("retained native order fixture");
    let body = fixture["exchanges"].as_array().expect("native exchanges").iter()
        .find_map(|exchange| exchange["body"].get("orders").map(|_| exchange["body"].clone()))
        .expect("native order response");
    let decode = |body: &serde_json::Value| codec::decode_frame("coinbase", "rest/orders", "order-control", 1,
        &serde_json::to_vec(body).expect("native JSON")).expect("native order decoder");
    let original = decode(&body);
    assert!(original.iter().any(|event| matches!(event,
        view::Event::AccountEvidence { fact: view::AccountFact::OrderStatement { terminal: true, .. }, .. })));
    let mut queued = body;
    queued["orders"][0]["status"] = serde_json::json!("CANCEL_QUEUED");
    queued["orders"][0]["pending_cancel"] = serde_json::json!(true);
    let changed = decode(&queued);
    assert!(changed.iter().any(|event| matches!(event,
        view::Event::AccountEvidence { fact: view::AccountFact::OrderStatement { terminal: false, .. }, .. })));
    assert!(!changed.iter().any(|event| matches!(event,
        view::Event::AccountEvidence { fact: view::AccountFact::OrderStatement { terminal: true, .. }, .. })));
}

#[test]
fn original_native_intent_survives_partial_order_updates_without_a_long_default() {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/ws_order_snapshot.json"
    )).expect("retained original issuer example");
    let body = fixture["payload"].clone();
    let native = &body["orderSubscriptionSnapshot"]["orders"][0];
    let native_id = native["id"].as_str().expect("original native order identity").to_owned();
    let apply = |view: &mut View, cut, body: &serde_json::Value| {
        let events = codec::decode_frame("polymarket-us", "ws/private", "native-context-control", 1,
            &serde_json::to_vec(body).expect("native source bytes"))
            .expect("native private order grammar");
        for event in events {
            view.apply(cut, Stamp { wall_ns: cut, monotonic_ns: cut }, &event);
        }
    };
    let expected = vec![
        ("native_intent".to_owned(), "ORDER_INTENT_BUY_LONG".to_owned()),
        ("native_price_field".to_owned(), "price".to_owned()),
    ];
    let mut view = View::new();
    apply(&mut view, 1, &body);
    let order = &view.account("polymarket-us", "native-context-control", &codec::num::usd_asset())
        .expect("native account").orders[&native_id];
    assert_eq!(order.context, expected);
    assert_eq!(order.context_cut, Some(1));

    // A deliberately reduced status message can carry the previous native identity forward,
    // but it cannot create that identity when the original order was not retained.
    let mut partial = body.clone();
    let row = &mut partial["orderSubscriptionSnapshot"]["orders"][0];
    row.as_object_mut().expect("native order object").remove("intent");
    row["state"] = serde_json::json!("ORDER_STATE_CANCELED");
    apply(&mut view, 2, &partial);
    let order = &view.account("polymarket-us", "native-context-control", &codec::num::usd_asset())
        .expect("native account").orders[&native_id];
    assert!(order.terminal);
    assert_eq!(order.context, expected);
    assert_eq!(order.context_cut, Some(1));
    assert_eq!(order.cut, 2);
    let mut only_partial = View::new();
    apply(&mut only_partial, 2, &partial);
    let order = &only_partial.account("polymarket-us", "native-context-control", &codec::num::usd_asset())
        .expect("native account").orders[&native_id];
    assert!(order.context.is_empty());
    assert_eq!(order.context_cut, None);

    // The other native intent with the same YES direction remains a different control.
    let mut short = body;
    short["orderSubscriptionSnapshot"]["orders"][0]["intent"] =
        serde_json::json!("ORDER_INTENT_SELL_SHORT");
    let mut different_intent = View::new();
    apply(&mut different_intent, 3, &short);
    let order = &different_intent.account("polymarket-us", "native-context-control", &codec::num::usd_asset())
        .expect("native account").orders[&native_id];
    assert!(order.side == exact::schema::Side::Buy);
    assert_ne!(order.context, expected);
    assert_eq!(order.context[0].1, "ORDER_INTENT_SELL_SHORT");
    assert_eq!(order.context_cut, Some(3));
}
