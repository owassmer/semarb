//! The original full sealed tape establishes which native order pages preceded its complete
//! response. The scoped replay preserves all of those pages and the original producer grammar.

use exact::num::Q;
use intake::Fold;
use serde_json::{Value, json};
use tape::record::{Direction, Envelope, Record, Seq};

fn original_prefix() -> (Vec<Envelope>, String, u64) {
    let receipt: Value =
        serde_json::from_slice(&evidence::read("native-account-sources/receipt.json"))
            .expect("original segment inventory");
    for segment in receipt["original_segments"]
        .as_array()
        .expect("complete original file inventory")
    {
        let file = segment["file"].as_str().expect("original segment name");
        evidence::read(&format!("native-account-sources/original_tape/{file}"));
    }
    let target = evidence::read("native-history-index/00005258.raw");
    let mut reader = tape::store::TapeReader::open(
        &evidence::root().join("native-account-sources/original_tape"),
    )
    .expect("original complete sealed tape");
    let mut records = Vec::new();
    let mut pages = 0;
    while let Some(record) = reader
        .read_next()
        .expect("original contiguous tape or committed retention receipt")
    {
        let mut target_account = None;
        let mut retain = matches!(record.record, Record::Began { .. });
        if let Record::Frame {
            origin,
            channel,
            account,
            payload,
            ..
        } = &record.record
        {
            if origin == "capture" && channel == "runtime/streams" {
                retain = true;
            }
            if origin == "kalshi" && channel == "venue/terms" {
                retain = true;
            }
            if origin == "kalshi" && channel == "rest/orders" {
                retain = true;
                pages += 1;
                if payload == &target {
                    target_account = Some(account.clone());
                }
            }
        }
        if let Some(account) = target_account {
            let cut = record.seq.0;
            records.push(record);
            assert_eq!(
                pages, 1,
                "the complete original tape establishes a single native page"
            );
            return (records, account, cut);
        }
        if retain {
            records.push(record);
        }
    }
    panic!("the original source inventory must contain its selected native response");
}

fn replay(records: &[Envelope]) -> Fold {
    let mut fold = Fold::new();
    fold.load_default_venue_terms()
        .expect("original publisher sources");
    for record in records {
        let result = fold.take(record);
        assert!(
            result.decode_error.is_none(),
            "original native record: {:?}",
            result.decode_error
        );
    }
    // The original producer grammar remains original. The source-owned current inventory
    // declaration is acquired later, retaining the old receipt's cut and native clock.
    let last = records.last().expect("original prefix");
    let payload = std::fs::read(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources/kalshi.json"),
    )
    .expect("source declaration");
    let result = fold.take(&Envelope {
        seq: Seq(last.seq.0 + 1),
        stamp: tape::clock::now(),
        record: Record::Frame {
            stream_id: 0,
            origin: "kalshi".to_owned(),
            channel: "venue/terms".to_owned(),
            account: String::new(),
            direction: Direction::In,
            kind: 200,
            payload,
        },
    });
    assert!(result.decode_error.is_none());
    fold
}

#[test]
fn original_current_order_inventory_keeps_native_members_scope_cut_and_pending_wires() {
    let (records, account, original_cut) = original_prefix();
    let fold = replay(&records);
    let inventory = fold
        .view()
        .order_inventory_at("kalshi", &account, original_cut)
        .expect("original complete single-page observation");
    assert_eq!(inventory.members.len(), 179);
    assert_eq!(inventory.first_page_cut, original_cut);
    assert!(
        inventory
            .sources
            .iter()
            .all(|source| fold.view().has_retained_source(source))
    );
    assert!(
        inventory
            .members
            .iter()
            .all(|member| member.account == account && member.source_cut == original_cut)
    );
    let ledger = fold
        .view()
        .account("kalshi", &account, &codec::num::usd_asset())
        .expect("native order account");
    assert!(
        inventory
            .members
            .iter()
            .all(|member| ledger.orders[&member.order_id].terminal)
    );
    assert!(
        fold.view()
            .order_inventory_at("kalshi", &account, original_cut + 1)
            .is_none()
    );
    assert!(
        fold.view()
            .order_inventory_at("kalshi", "foreign-account-control", original_cut)
            .is_none()
    );
    assert!(
        fold.view()
            .order_inventories("kalshi", &account)
            .iter()
            .all(|record| record.received_cut > record.inventory.source_cut)
    );

    let mut view = fold.view().clone();
    let receipt = inventory.clone();
    let stamp = view.last_stamp().expect("source observation clock");
    let local_id = "not-sent-order-inventory-control";
    view.apply(
        original_cut + 2,
        stamp,
        &view::Event::OrderSubmitted {
            client_order_id: local_id.to_owned(),
            origin: "kalshi".to_owned(),
            account: account.clone(),
            asset: codec::num::usd_asset(),
            worst_debit: Q::one(),
            worst_loss: Q::one(),
        },
    );
    view.apply(
        original_cut + 3,
        stamp,
        &view::Event::OrderInventory {
            origin: "kalshi".to_owned(),
            account: account.clone(),
            inventory: Box::new(receipt.clone()),
        },
    );
    assert!(
        view.open_reserves().contains_key(&(
            "kalshi".to_owned(),
            account.clone(),
            local_id.to_owned()
        )),
        "native absence cannot release a local pending submission"
    );
    let mut conflicting = receipt;
    conflicting.members.pop();
    view.apply(
        original_cut + 4,
        stamp,
        &view::Event::OrderInventory {
            origin: "kalshi".to_owned(),
            account: account.clone(),
            inventory: Box::new(conflicting),
        },
    );
    assert!(
        view.order_inventory_at("kalshi", &account, original_cut)
            .is_none(),
        "a conflicting membership statement must not overwrite the original"
    );
    drop(view);
    drop(fold);

    let without_producer: Vec<_> = records
        .iter()
        .filter(|record| !matches!(record.record, Record::Began { .. }))
        .cloned()
        .collect();
    assert!(
        replay(&without_producer)
            .view()
            .order_inventories("kalshi", &account)
            .is_empty()
    );
    let without_page: Vec<_> = records
        .iter()
        .filter(|record| record.seq.0 != original_cut)
        .cloned()
        .collect();
    assert!(
        replay(&without_page)
            .view()
            .order_inventories("kalshi", &account)
            .is_empty()
    );

    let mut filtered_scope = records.clone();
    let mut changed = false;
    for record in &mut filtered_scope {
        if let Record::Frame {
            origin,
            channel,
            payload,
            ..
        } = &mut record.record
        {
            if origin != "kalshi" || channel != "venue/terms" {
                continue;
            }
            let mut terms: Value =
                serde_json::from_slice(payload).expect("original producer grammar");
            for term in terms["terms"]
                .as_array_mut()
                .expect("recorded declaration inventory")
            {
                if term["rule"]["kind"] != "feed_manifest" {
                    continue;
                }
                for endpoint in term["rule"]["rest_endpoints"]
                    .as_array_mut()
                    .expect("native endpoints")
                {
                    if endpoint["channel"] == "rest/orders" {
                        endpoint["path"] = json!("/trade-api/v2/portfolio/orders?status=executed");
                        changed = true;
                    }
                }
            }
            *payload = serde_json::to_vec(&terms).expect("adverse scope control");
        }
    }
    assert!(changed, "the mutation must touch the original native scope");
    assert!(
        replay(&filtered_scope)
            .view()
            .order_inventories("kalshi", &account)
            .is_empty(),
        "a terminal-only query does not cover current working orders"
    );

    let mut split_pages = records;
    let mut second = split_pages.last().expect("original native page").clone();
    second.seq.0 += 1;
    second.stamp.wall_ns += 1;
    let first = split_pages.last_mut().expect("original native page");
    let Record::Frame { payload, .. } = &mut first.record else {
        panic!("native order frame");
    };
    let mut body: Value = serde_json::from_slice(payload).expect("original native response");
    let remainder = body["orders"]
        .as_array_mut()
        .expect("native order rows")
        .split_off(89);
    body["cursor"] = json!("adverse-second-page-control");
    *payload = serde_json::to_vec(&body).expect("first adverse page");
    let Record::Frame { payload, .. } = &mut second.record else {
        panic!("native order frame");
    };
    body["orders"] = Value::Array(remainder);
    body["cursor"] = json!("");
    *payload = serde_json::to_vec(&body).expect("second adverse page");
    split_pages.push(second);
    let split = replay(&split_pages);
    assert_eq!(split.view().order_inventories("kalshi", &account).len(), 1);
    assert_eq!(
        split.view().order_inventories("kalshi", &account)[0]
            .inventory
            .members
            .len(),
        179
    );
    assert!(
        split
            .view()
            .order_inventory_at("kalshi", &account, original_cut + 1)
            .is_none(),
        "separate native pages do not become an atomic end-of-walk observation"
    );
}
