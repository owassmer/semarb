use exact::certificate::{RejectReason, Verdict};
use intake::Fold;
use tape::record::{Direction, Envelope, Record, Seq};

fn receipt(index: u64, record: Record) -> Envelope {
    Envelope { seq: Seq(index), stamp: tape::clock::Stamp {
        wall_ns: 1_797_000_000_000_000_000 + index, monotonic_ns: index,
    }, record }
}

fn sourced_fold() -> Fold {
    let mut fold = Fold::new();
    fold.load_default_venue_terms().expect("retained governing sources");
    fold
}

// The public fixture records the native response and its actual HTTP observation metadata.
// It is one balance observation; neither this receipt nor its later import asserts history.
fn public_balance() -> (Record, Record) {
    let fixture: serde_json::Value = serde_json::from_slice(include_bytes!(
        "../../../rows/evidence/fixtures/polymarket-us/account/rest_account_balances.json"
    )).expect("public native balance fixture");
    let response = serde_json::to_string(&fixture["payload"]).expect("native JSON");
    let manifest = serde_json::to_string(&serde_json::json!({
        "captured_by": fixture["source_ref"], "entries": [{
            "file":"rest_account_balances.json", "method":fixture["http_exchange"]["method"],
            "path":fixture["http_exchange"]["target"], "params":{},
            "http_status":fixture["http_exchange"]["status"],
            "fetched_at_utc":fixture["captured_utc"], "bytes":response.len(),
        }]
    })).expect("recorded fixture metadata");
    let archive = Record::Frame {
        stream_id:0, origin:"capture".to_owned(), channel:"archive/entry".to_owned(),
        account:"public-native-account".to_owned(), direction:Direction::In, kind:200,
        payload:serde_json::to_vec(&serde_json::json!({"schema":1,"origin":"polymarket-us",
            "channel":"rest/balances","manifest":manifest,"entry_index":0,"response":response,
        })).expect("archive receipt"),
    };
    let native = Record::Frame {
        stream_id:1, origin:"polymarket-us".to_owned(), channel:"rest/balances".to_owned(),
        account:"public-native-account".to_owned(), direction:Direction::In, kind:200,
        payload:response.into_bytes(),
    };
    (archive, native)
}

#[test]
fn public_native_snapshot_keeps_observation_and_receipt_distinct() {
    let (archive, _) = public_balance();
    let mut fold = sourced_fold();
    assert!(fold.take(&receipt(1, archive)).decode_error.is_none());
    let ledger = fold.view().account("polymarket-us", "public-native-account", &codec::num::usd_asset())
        .expect("native balance");
    assert_eq!(ledger.attested_cut, Some(1));
    assert!(ledger.attested_stamp.expect("original observation").wall_ns < 1_797_000_000_000_000_000);
    assert!(!ledger.attestation_sources.is_empty());
    assert!(matches!(ledger.check_inception_cash(), Verdict::Rejected { reason:RejectReason::IncompleteHistory }));
}

#[test]
fn older_archive_cannot_replace_current_observation_and_changed_bytes_are_rejected() {
    let (mut archive, native) = public_balance();
    let mut fold = sourced_fold();
    assert!(fold.take(&receipt(1, native)).decode_error.is_none());
    assert!(fold.take(&receipt(2, archive.clone())).decode_error.is_none());
    let ledger = fold.view().account("polymarket-us", "public-native-account", &codec::num::usd_asset())
        .expect("native balance");
    assert_eq!(ledger.attested_cut, Some(1));
    assert_eq!(ledger.attested_stamp.expect("later observation").wall_ns, 1_797_000_000_000_000_001);
    let Record::Frame { payload, .. } = &mut archive else { panic!("archive frame"); };
    let mut wrapper:serde_json::Value = serde_json::from_slice(payload).expect("receipt");
    wrapper["response"] = serde_json::json!("{}");
    *payload = serde_json::to_vec(&wrapper).expect("changed receipt");
    let mut adverse = sourced_fold();
    assert!(adverse.take(&receipt(1, archive)).decode_error.is_some());
    assert!(adverse.view().accounts().is_empty());
}
