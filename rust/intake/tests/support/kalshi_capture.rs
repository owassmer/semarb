//! Shared original-source fixture for historical fee and current term-consumer controls.
//! The complete public series and fee-change responses retain their actual query/receipt;
//! original terminal order statements close membership independently of execution charges.

use std::path::Path;

use intake::Fold;
use serde_json::{Value, json};
use tape::record::{Direction, Envelope, Record, Seq};

pub const ACCOUNT_CAPTURE_DIR: &str = "20261205T0700Z/kalshi";

fn take(fold: &mut Fold, cut: &mut u64, stamp: tape::clock::Stamp, record: Record) {
    *cut += 1;
    let output = fold.take(&Envelope {
        seq: Seq(*cut),
        stamp,
        record,
    });
    assert!(
        output.decode_error.is_none(),
        "original native source refused: {:?}",
        output.decode_error
    );
}

fn native(
    fold: &mut Fold,
    cut: &mut u64,
    account: &str,
    channel: &str,
    payload: Vec<u8>,
    stamp: tape::clock::Stamp,
) {
    take(
        fold,
        cut,
        stamp,
        Record::Frame {
            stream_id: 1,
            origin: "kalshi".to_owned(),
            channel: channel.to_owned(),
            account: account.to_owned(),
            direction: Direction::In,
            kind: 200,
            payload,
        },
    );
}

pub fn fold(terms: &[u8], source_directory: &Path) -> (Fold, String) {
    let receipt_stamp = tape::clock::now();
    let index: Value = serde_json::from_slice(&evidence::read("native-history-index/index.json"))
        .expect("original TapeReader occurrence index");
    let original = index
        .as_array()
        .expect("original occurrence inventory")
        .iter()
        .find(|entry| entry["file"] == "00005258.raw")
        .expect("complete original native order page");
    assert_eq!(original["origin"], "kalshi");
    assert_eq!(original["channel"], "rest/orders");
    let account = original["account"]
        .as_str()
        .expect("original account scope")
        .to_owned();
    let mut fold = Fold::new();
    fold.load_venue_terms_bytes(terms)
        .expect("supplied source declarations");
    let mut cut = 0;
    let bundle = intake::provenance::load_source_bundle(source_directory)
        .expect("retained governing sources");
    for frame in bundle
        .frames
        .into_iter()
        .filter(|frame| frame.origin == intake::provenance::DOCUMENT_ORIGIN)
    {
        take(
            &mut fold,
            &mut cut,
            receipt_stamp,
            Record::Frame {
                stream_id: 0,
                origin: frame.origin,
                channel: frame.channel,
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: frame.payload,
            },
        );
    }
    fold.prepare_source_texts()
        .expect("original governing PDF text");

    // These immutable ancestry rows are observations received now, not backdated revisions.
    for (channel, filename) in [
        ("rest/events", "catalog_events.json"),
        ("rest/markets", "catalog_markets.json"),
    ] {
        native(
            &mut fold,
            &mut cut,
            &account,
            channel,
            evidence::read(&format!("{ACCOUNT_CAPTURE_DIR}/{filename}")),
            receipt_stamp,
        );
    }
    let manifest_name = "public-kalshi-series-universe/manifest.json";
    let manifest: Value = serde_json::from_slice(&evidence::read(manifest_name))
        .expect("original public request manifest");
    for entry in manifest["entries"]
        .as_array()
        .expect("original public receipt inventory")
    {
        let file = entry["file"]
            .as_str()
            .expect("original public response filename");
        // Verify the same pin mechanism as the private captures before the normal archive loader reads it.
        let _original = evidence::read(&format!("public-kalshi-series-universe/{file}"));
    }
    let records = intake::archive::load_capture_manifest(
        &evidence::root().join(manifest_name),
        "kalshi",
        &account,
        &[("/trade-api/v2/series".to_owned(), "rest/series".to_owned())],
    )
    .expect("complete original public series capture");
    for record in records {
        take(&mut fold, &mut cut, receipt_stamp, record);
    }

    let entry: Value = serde_json::from_slice(include_bytes!(
        "../../../../rows/evidence/fixtures/kalshi/catalog/rest_series_fee_changes.receipt.json"
    ))
    .expect("original complete fee-change request receipt");
    let body = std::str::from_utf8(include_bytes!(
        "../../../../rows/evidence/fixtures/kalshi/catalog/rest_series_fee_changes.raw.json"
    ))
    .expect("original complete fee-change response");
    let manifest = json!({"captured_by":entry["source"], "entries":[entry]});
    take(
        &mut fold,
        &mut cut,
        receipt_stamp,
        Record::Frame {
            stream_id: 0,
            origin: "capture".to_owned(),
            channel: "archive/entry".to_owned(),
            account: account.clone(),
            direction: Direction::In,
            kind: 200,
            payload: serde_json::to_vec(
                &json!({"schema":1,"origin":"kalshi","channel":"rest/series_fee_changes",
            "manifest":serde_json::to_string(&manifest).expect("original query metadata"),
            "entry_index":0,"response":body}),
            )
            .expect("original receipt container"),
        },
    );

    // All original statements, including the separately retained terminal page covering the
    // ten orders absent from the earlier paginated order capture, preserve their own clocks.
    let original_manifest: Value =
        serde_json::from_slice(&evidence::read("20261205T0700Z/manifest.json"))
            .expect("original account endpoint receipts");
    for entry in original_manifest["entries"]
        .as_array()
        .expect("original receipt inventory")
    {
        if entry["venue"] != "kalshi" {
            continue;
        }
        let path = entry["path"].as_str().expect("original native endpoint");
        let segments: Vec<_> = path.split('/').collect();
        let is_order_response = match segments.as_slice() {
            ["", "trade-api", "v2", "portfolio", "orders"] => true,
            ["", "trade-api", "v2", "portfolio", "orders", order_id] => !order_id.is_empty(),
            _ => false,
        };
        if !is_order_response {
            continue;
        }
        assert_eq!(entry["method"], "GET");
        assert_eq!(entry["http_status"], 200);
        let file = entry["file"].as_str().expect("original response key");
        native(
            &mut fold,
            &mut cut,
            &account,
            "rest/orders",
            evidence::read(&format!("20261205T0700Z/{file}")),
            tape::clock::Stamp {
                wall_ns: intake::archive::observation_time_ns(
                    entry["fetched_at_utc"]
                        .as_str()
                        .expect("original native observation clock"),
                )
                .expect("original UTC receipt"),
                monotonic_ns: receipt_stamp.monotonic_ns,
            },
        );
    }

    native(
        &mut fold,
        &mut cut,
        &account,
        "rest/orders",
        evidence::read("native-history-index/00005258.raw"),
        tape::clock::Stamp {
            wall_ns: original["wall_ns"]
                .as_u64()
                .expect("original native wall clock"),
            monotonic_ns: original["monotonic_ns"]
                .as_u64()
                .expect("original native monotonic clock"),
        },
    );
    for filename in ["portfolio_fills_p1.json", "portfolio_fills_p2.json"] {
        native(
            &mut fold,
            &mut cut,
            &account,
            "rest/fills",
            evidence::read(&format!("{ACCOUNT_CAPTURE_DIR}/{filename}")),
            receipt_stamp,
        );
    }
    let usd = exact::name::Asset::of(exact::name::Scoped::of(b"asset", b"USD"));
    let ledger = fold
        .view()
        .account("kalshi", &account, &usd)
        .expect("original native account");
    assert!(
        ledger.conflicts.is_empty(),
        "original native account sources disagree"
    );
    assert_eq!(ledger.fills.len(), 208);
    (fold, account)
}
