//! Real archived USD account, fill and transaction responses. Reconstruct
//! only the original request grammar. Never promote that cash tie-out to a
//! fee proof or an authenticated live account.
use super::*;
use serde_json::Value;
const ACCOUNTS: &str = "/api/v3/brokerage/accounts";
const FILLS: &str = "/api/v3/brokerage/orders/historical/fills";
const TX: &str = "/v2/accounts/{uuid}/transactions";
fn feed() -> Fold {
    let mut f = Fold::declared().expect("checked-in declarations");
    f.load_default_venue_terms().unwrap();
    // The archived response requested 10 per page. Restore that very
    // plan, not a purported 100-row request for the retained ten rows.
    let mut profile: Value =
        serde_json::from_slice(include_bytes!("../../../../rows/sources/coinbase.json")).unwrap();
    let manifest = profile["terms"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|t| t["rule"]["kind"] == "feed_manifest")
        .unwrap();
    let transactions = manifest["rule"]["rest_endpoints"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|e| e["channel"] == "rest/transactions")
        .unwrap();
    transactions["pagination"]["limit"] = json!(10);
    f.load_venue_terms_bytes(&serde_json::to_vec(&profile).unwrap())
        .unwrap();
    f
}
fn req(cut: u64, channel: &str, path: &str, walk: &str, limit: u32) -> Envelope {
    frame(
        cut,
        "capture",
        "history/request",
        Direction::Out,
        json!({"schema":1,"origin":"coinbase","channel":channel,"base_path":path,"target":format!("{path}?limit={limit}"),"cursor":null,"cursor_param":"cursor","limit":limit,"walk_id":walk,"page":1}),
    )
}
fn body(cut: u64, channel: &str, v: &Value) -> Envelope {
    frame(cut, "coinbase", channel, Direction::In, v.clone())
}
fn send(f: &mut Fold, env: Envelope) {
    let seq = env.seq.0;
    let o = f.take(&env);
    assert!(
        o.decode_error.is_none(),
        "unreadable account evidence at {seq}"
    );
}
fn fixture() -> Vec<Value> {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures/coinbase/account/usd_order_settlement.json");
    let value: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    value["exchanges"].as_array().unwrap().clone()
}
fn start(f: &mut Fold, accounts: &Value) {
    send(f, req(1, "rest/accounts", ACCOUNTS, "roster", 250));
    send(f, body(2, "rest/accounts", accounts));
}
fn page(cut: u64, id: &str, i: usize, row: &Value) -> Envelope {
    frame(
        cut,
        "capture",
        "history/request",
        Direction::Out,
        json!({"schema":1,"origin":"coinbase","channel":"rest/transactions","base_path":TX,
    "target":row["target"],"cursor":row["body"]["pagination"]["starting_after"],"cursor_param":"starting_after","limit":10,"walk_id":"history","page":i,"roster":"roster","wallet":id}),
    )
}
fn ledger(f: &Fold) -> &view::AccountLedger {
    f.view()
        .account("coinbase", "coverage-control", &codec::num::usd_asset())
        .unwrap()
}
#[test]
fn delivered_assets_follow_the_wallet_and_the_native_order_total() {
    let x = fixture();
    let mut f = feed();
    let word = Envelope {
        seq: Seq(0),
        stamp: balance(0).stamp,
        record: Record::Word {
            said: "control".into(),
            at: "control".into(),
            given_in: "control".into(),
            acting: vec!["kalshi".into()],
            withdrawn_bound: None,
        },
    };
    send(&mut f, word);
    let mut accounts = x[1]["body"].clone();
    let wallet = accounts["accounts"][0]["uuid"].as_str().unwrap().to_owned();
    accounts["accounts"].as_array_mut().unwrap().push(json!({
        "uuid":"zz-usdt","currency":"USDT",
        "available_balance":{"value":"0.0000007087960663","currency":"USDT"},
        "hold":{"value":"0","currency":"USDT"}
    }));
    start(&mut f, &accounts);
    let mut transfers = Vec::new();
    for (i, row) in x[4..].iter().enumerate() {
        let n = u64::try_from(i).unwrap() * 2 + 3;
        send(&mut f, page(n, &wallet, i + 1, row));
        send(&mut f, body(n + 1, "rest/transactions", &row["body"]));
        for tx in row["body"]["data"].as_array().unwrap() {
            if tx["type"] != "advanced_trade_fill" {
                continue;
            }
            // Native USDT amounts from the two matching Ashburn wallet
            // records, with local transaction identities for this control.
            let (id, amount) = match tx["amount"]["amount"].as_str().unwrap() {
                "-0.010012911902881" => ("base-small", "0.0100097087960663"),
                "-90.0187968" => ("base-large", "89.99"),
                _ => panic!("unexpected native quote transfer"),
            };
            let mut base = tx.clone();
            base["id"] = json!(id);
            base["amount"] = json!({"currency":"USDT","amount":amount});
            transfers.push(base);
        }
    }
    transfers.push(json!({
        "id":"base-disposal","type":"trade","status":"completed",
        "amount":{"currency":"USDT","amount":"-90.000009"},
        "created_at":"2024-12-08T00:00:00Z"
    }));
    let posted = json!({"target":"/v2/accounts/zz-usdt/transactions?limit=10","body":{
        "data":transfers,"pagination":{"limit":10,"starting_after":null,
        "next_starting_after":null,"next_uri":null}}});
    send(&mut f, page(9, "zz-usdt", 4, &posted));
    send(&mut f, body(10, "rest/transactions", &posted["body"]));
    send(&mut f, req(11, "rest/fills", FILLS, "fills", 100));
    send(&mut f, body(12, "rest/fills", &x[3]["body"]));
    assert!(f.view().physical_delivery(ledger(&f)).is_err());
    send(&mut f, body(13, "rest/orders", &x[2]["body"]));
    send(&mut f, body(14, "rest/orders", &x[2]["body"]));
    use view::encoding::{decode_all, Encoded};
    let deliveries = |state: &view::View| {
        let quote = state.account("coinbase", "coverage-control", &codec::num::usd_asset()).unwrap();
        state.physical_delivery(quote)
    };
    let warm = deliveries(f.view()).unwrap();
    assert_eq!(warm.len(), 2);
    let mut checkpoint = Vec::new();
    f.view().encode(&mut checkpoint);
    let restored: view::View = decode_all(&checkpoint).unwrap();
    assert_eq!(deliveries(&restored).unwrap(), warm);
    assert!(!matches!(
        f.view().check_funded(
            "coinbase",
            "coverage-control",
            &codec::num::usd_asset(),
            &exact::num::Q::zero()
        ),
        exact::funding::Funded::Admits { .. }
    ));
    let mut changed = x[2]["body"].clone();
    changed["orders"][0]["filled_size"] = json!("90.0000097087960664");
    send(&mut f, body(15, "rest/orders", &changed));
    assert!(deliveries(f.view()).is_err());
    checkpoint.clear();
    f.view().encode(&mut checkpoint);
    assert_eq!(deliveries(&decode_all(&checkpoint).unwrap()), deliveries(f.view()));
}

#[test]
fn all_wallet_pages_and_fills_bind_the_account_snapshot() {
    let x = fixture();
    let accounts = &x[1]["body"];
    let wallet = accounts["accounts"][0]["uuid"].as_str().unwrap();
    let mut f = feed();
    // The product the fills trade, as the venue lists it.
    send(&mut f, body(0, "rest/product", &x[0]["body"]));
    start(&mut f, accounts);
    for (i, tx) in x[4..].iter().enumerate() {
        let n = u64::try_from(i).unwrap() * 2 + 3;
        send(&mut f, page(n, wallet, i + 1, tx));
        send(&mut f, body(n + 1, "rest/transactions", &tx["body"]));
    }
    send(&mut f, req(9, "rest/fills", FILLS, "fills", 100));
    send(&mut f, body(10, "rest/fills", &x[3]["body"]));
    let l = ledger(&f);
    assert_eq!(l.postings.len(), 23);
    let report = intake::admission::keeper_receipt(f.view(), l);
    // Each commission carries the role the venue states (liquidity_indicator) in its fee inputs,
    // so no role is assumed and the report lists no conditional fill fee; the fee is held to its
    // declared term on those inputs.
    assert_eq!(
        report["reported_not_coverage"]["conditional_fill_fees"]
            .as_array()
            .map(Vec::len),
        Some(0)
    );
    let commissions: Vec<_> = l.postings.iter().filter(|(_, p)| p.kind == "commission").collect();
    assert_eq!(commissions.len(), 2);
    let mut roles = Vec::new();
    for (id, _) in &commissions {
        let inputs = &l.order_fee_inputs[*id];
        let fill = &l.fills[&inputs.record_id];
        assert!(fill.order_id == inputs.order_id);
        assert!(fill.qty == inputs.quantity && fill.price == inputs.outlay_price);
        roles.push((inputs.record_id.clone(), inputs.role, inputs.context.clone()));
    }
    roles.sort_by(|a, b| a.0.cmp(&b.0));
    // The recorded fills state UNKNOWN_LIQUIDITY_INDICATOR for trade 6 and TAKER for trade 8:
    // the first states no role and keeps the token it wrote; the second is the taker's.
    assert!(matches!(&roles[0], (_, None, context)
        if context == &vec![("liquidity_indicator".to_owned(), "UNKNOWN_LIQUIDITY_INDICATOR".to_owned())]));
    assert!(matches!(&roles[1], (_, Some(view::TermRole::Taker), context) if context.is_empty()));
    // Declared the desk's own, the order's two commissions are held to Coinbase's declared fee
    // terms for each fill: the TAKER fill to the taker's schedule, and the fill that states no
    // role to whichever schedule gives the fee it states (ACCEPTANCE B2).
    let first = &l.order_fee_inputs[commissions[0].0];
    let order = first.order_id.clone();
    let client = "desk-usdt".to_owned();
    let mut desk = f.folded().clone();
    let stamp = view::Stamp { wall_ns: 1, monotonic_ns: 1 };
    for event in [
        view::Event::OrderState {
            origin: "coinbase".to_owned(),
            account: "coverage-control".to_owned(),
            asset: codec::num::usd_asset(),
            listing: first.listing.clone(),
            order_id: order.clone(),
            client_order_id: client.clone(),
            side: exact::schema::Side::Buy,
            intent: view::OrderIntent::BuyLong,
            limit: first.outlay_price.clone(),
            qty: first.quantity.clone(),
            filled: Some(first.quantity.clone()),
            terminal: true,
            status: "FILLED".to_owned(),
        },
        view::Event::OrderSubmitted {
            client_order_id: client.clone(),
            origin: "coinbase".to_owned(),
            account: "coverage-control".to_owned(),
            asset: codec::num::usd_asset(),
            worst_debit: exact::num::Q::from_u64(91),
            worst_loss: exact::num::Q::from_u64(91),
            order_intent: None,
            listing: None,
            body_sha256: None,
            body_bytes: 0,
            governing_term_sources: Vec::new(),
        },
        view::Event::OrderDispatched {
            client_order_id: client.clone(),
            origin: "coinbase".to_owned(),
            account: "coverage-control".to_owned(),
            outcome: view::DispatchOutcome::Accepted,
        },
    ] {
        let at = desk.cut_u64();
        desk.apply(at, stamp, &event);
    }
    let desk_ledger = desk
        .account("coinbase", "coverage-control", &codec::num::usd_asset())
        .expect("ledger");
    assert!(desk.desk_submitted(desk_ledger, &order));
    for (id, posting) in &commissions {
        let verdict =
            desk.check_cash_posting("coinbase", "coverage-control", &codec::num::usd_asset(), id);
        let inputs = &desk_ledger.order_fee_inputs[*id];
        let fmt = intake::order_wire::format_ratio;
        let code = std::str::from_utf8(inputs.listing.id().code()).expect("code");
        let at = inputs.effective_at.as_ref().expect("instant");
        let terms = match desk.resolve_venue_terms("coinbase", "coverage-control", code, None, &inputs.context, at) {
            Ok(t) => format!(
                "taker {} maker {:?} fold {}",
                match t.taker_fee {
                    Ok(_) => fmt(&t.taker_rate),
                    Err(reason) => reason.to_owned(),
                },
                t.maker_rate.as_ref().map(fmt),
                match t.order_fold {
                    view::OrderFeeFoldSpec::PerFill => "per fill",
                    view::OrderFeeFoldSpec::PerFillNetted => "per fill netted",
                    view::OrderFeeFoldSpec::CumulativeCap { .. } => "cumulative cap",
                    view::OrderFeeFoldSpec::FeeAccumulator => "accumulator",
                }
            ),
            Err(reason) => reason.to_owned(),
        };
        assert!(
            matches!(&verdict, Verdict::Established { checked } if *checked == posting.amount),
            "commission {id}: {} amount {} qty {} price {} role {:?} terms {terms}",
            match &verdict {
                Verdict::Established { .. } => "established".to_owned(),
                Verdict::Refuted { violation, .. } => format!("refuted by {}", fmt(violation)),
                Verdict::Rejected { reason } => format!(
                    "rejected (term missing {}, incomplete {})",
                    matches!(reason, exact::certificate::RejectReason::PostingTermMissing),
                    matches!(reason, exact::certificate::RejectReason::IncompleteHistory)
                ),
            },
            fmt(&posting.amount), fmt(&inputs.quantity), fmt(&inputs.outlay_price), inputs.role
        );
    }
    assert!(!matches!(
        f.view()
            .check_account_conservation("coinbase", "coverage-control"),
        Verdict::Established { .. }
    ));
}
#[test]
fn no_partial_foreign_or_repeated_wallet_closes_the_roster() {
    let x = fixture();
    let mut accounts = x[1]["body"].clone();
    let wallet = accounts["accounts"][0]["uuid"].as_str().unwrap().to_owned();
    let mut other = accounts["accounts"][0].clone();
    other["uuid"] = json!("zzzz");
    other["currency"] = json!("EUR");
    accounts["accounts"].as_array_mut().unwrap().push(other);
    let mut f = feed();
    start(&mut f, &accounts);
    for (i, tx) in x[4..].iter().enumerate() {
        let n = u64::try_from(i).unwrap() * 2 + 3;
        send(&mut f, page(n, &wallet, i + 1, tx));
        send(&mut f, body(n + 1, "rest/transactions", &tx["body"]));
    }
    send(&mut f, req(9, "rest/fills", FILLS, "fills", 100));
    send(&mut f, body(10, "rest/fills", &x[3]["body"]));
    assert!(f.take(&page(11, &wallet, 4, &x[4])).decode_error.is_some());
    let mut f = feed();
    start(&mut f, &accounts);
    assert!(f.take(&page(3, "other", 1, &x[4])).decode_error.is_some());
    let mut f = feed();
    start(&mut f, &accounts);
    send(&mut f, page(3, &wallet, 1, &x[4]));
    assert!(f
        .take(&body(4, "rest/transactions", &x[5]["body"]))
        .decode_error
        .is_some());
}
