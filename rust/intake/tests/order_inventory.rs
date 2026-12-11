//! Original complete PMUS order response and request lineage. Perturbations are adapter
//! fault controls; they do not replace the original native inventory with a fixture model.

use intake::Fold;
use serde_json::{Value, json};
use tape::record::{Direction, Envelope, Record, Seq};

const ACCOUNT: &str = "single-inventory-original-account";
const MANIFEST: &str = "20261205T073848Z/manifest.json";
const RESPONSE: &str = "20261205T073848Z/pmus/orders_open_v2.json";

fn source_fold() -> Fold {
    let mut fold = Fold::new();
    fold.load_default_venue_terms()
        .expect("original declarations and pinned passages");
    fold
}

fn original_receipt() -> Envelope {
    let _ = evidence::read(MANIFEST);
    let response = evidence::read(RESPONSE);
    let body: Value = serde_json::from_slice(&response).expect("original response");
    assert_eq!(body, json!({"orders":[]}));
    let mut records = intake::archive::load_capture_manifest(
        &evidence::root().join(MANIFEST),
        "polymarket-us",
        ACCOUNT,
        &[("/v2/orders/open".to_owned(), "rest/orders".to_owned())],
    )
    .expect("actual original GET metadata");
    assert_eq!(records.len(), 1);
    Envelope {
        seq: Seq(10),
        stamp: tape::clock::Stamp {
            wall_ns: 1_797_034_000_000_000_000,
            monotonic_ns: 10,
        },
        record: records.remove(0),
    }
}

fn mutate_receipt(record: &mut Envelope, change: impl FnOnce(&mut Value, &mut Value, usize)) {
    let Record::Frame { payload, .. } = &mut record.record else {
        panic!("original receipt");
    };
    let mut receipt: Value = serde_json::from_slice(payload).expect("receipt");
    let index =
        usize::try_from(receipt["entry_index"].as_u64().expect("entry")).expect("entry fits");
    let mut manifest: Value = serde_json::from_str(receipt["manifest"].as_str().expect("manifest"))
        .expect("original manifest");
    change(&mut receipt, &mut manifest, index);
    receipt["manifest"] = json!(serde_json::to_string(&manifest).expect("fault manifest"));
    *payload = serde_json::to_vec(&receipt).expect("fault receipt");
}

#[test]
fn original_single_response_inventory_retains_its_observation_and_cold_replay() {
    let record = original_receipt();
    let mut first = source_fold();
    assert!(first.take(&record).decode_error.is_none());
    let inventory = first
        .view()
        .order_inventory_at("polymarket-us", ACCOUNT, 10)
        .expect("complete original request plus source single-response schema");
    assert!(inventory.members.is_empty());
    assert_eq!(inventory.source_cut, 10);
    assert_eq!(inventory.first_page_cut, 10);
    assert_eq!(
        inventory.source_stamp.wall_ns,
        intake::archive::observation_time_ns("2026-12-05T07:38:52Z").expect("original time")
    );
    assert_ne!(inventory.source_stamp.wall_ns, record.stamp.wall_ns);
    assert!(
        inventory
            .sources
            .iter()
            .all(|source| first.view().has_retained_source(source))
    );
    let mut cold = source_fold();
    assert!(cold.take(&record).decode_error.is_none());
    assert!(Some(inventory) == cold.view().order_inventory_at("polymarket-us", ACCOUNT, 10));
}

#[test]
fn empty_response_cannot_supply_missing_filtered_changed_or_wrong_request_authority() {
    for fault in 0..6 {
        let mut record = original_receipt();
        if fault == 0 {
            record.record = Record::Frame {
                stream_id: 0,
                origin: "polymarket-us".to_owned(),
                channel: "rest/orders".to_owned(),
                account: ACCOUNT.to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: evidence::read(RESPONSE),
            };
        } else {
            mutate_receipt(&mut record, |receipt, manifest, index| match fault {
                1 => receipt["channel"] = json!("rest/order"),
                2 => manifest["entries"][index]["params"] = json!({"slugs":"one-instrument"}),
                3 => {
                    receipt["response"] = json!("{\"order\":{}}");
                    manifest["entries"][index]["bytes"] = json!(12);
                }
                4 => {
                    manifest["entries"][index]
                        .as_object_mut()
                        .expect("entry")
                        .remove("params");
                }
                5 => manifest["entries"][index]["http_status"] = json!(503),
                _ => unreachable!(),
            });
        }
        let mut fold = source_fold();
        let _ = fold.take(&record);
        assert!(
            fold.view()
                .order_inventory_at("polymarket-us", ACCOUNT, 10)
                .is_none(),
            "fault {fault}"
        );
    }
}

#[test]
fn completed_inventory_does_not_survive_a_changed_source_scope() {
    let record = original_receipt();
    let mut fold = source_fold();
    assert!(fold.take(&record).decode_error.is_none());
    assert!(
        fold.view()
            .order_inventory_at("polymarket-us", ACCOUNT, 10)
            .is_some()
    );
    let mut declaration = fold
        .view()
        .venue_terms()
        .values()
        .find(|term| term.id == "pmus.cash_history_streams")
        .expect("original inventory declaration")
        .clone();
    let view::VenueTermRule::CashHistoryStreams(spec) = &mut declaration.rule else {
        panic!("inventory rule");
    };
    spec.order_inventory_path = Some("/v2/orders/open?slugs=one-instrument".to_owned());
    fold.view_mut().apply(
        11,
        view::Stamp {
            wall_ns: record.stamp.wall_ns + 1,
            monotonic_ns: 11,
        },
        &view::Event::VenueTermDeclared(declaration),
    );
    assert!(
        fold.view()
            .order_inventory_at("polymarket-us", ACCOUNT, 10)
            .is_none()
    );
}
