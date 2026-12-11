//! A real retained PMUS book/catalog and pinned account capture through the durable decision
//! record, a fresh production fold/compiler/checker, and deliberate exact-payload forgeries.

use std::fs;
use std::path::Path;

use desk::persistence::{compare_record, prepare, recompute, verify_tape};
use desk::Desk;
use serde_json::{json, Value};
use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter};

fn public_payload(path: &str) -> Vec<u8> {
    let full = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures")
        .join(path);
    let document: Value =
        serde_json::from_slice(&fs::read(full).expect("retained fixture")).expect("json");
    serde_json::to_vec(&document["payload"]).expect("payload")
}

#[test]
fn recorded_native_decision_replays_exactly_and_rejects_changed_sources_and_claims() {
    let directory = std::env::temp_dir().join(format!(
        "semarb-economic-replay-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&directory, TapeConfig::unbounded()).expect("writer");
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for source in intake::provenance::load_source_bundle(&sources)
        .expect("recordable source bundle")
        .frames
    {
        let seq = writer.next_seq().0;
        writer
            .append_batch_stamped(vec![(
                Stamp {
                    wall_ns: 1_796_835_491_000_000_000 + seq,
                    monotonic_ns: seq + 1,
                },
                Record::Frame {
                    stream_id: 1,
                    origin: source.origin,
                    channel: source.channel,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: source.payload,
                },
                StorageClass::Permanent,
            )])
            .expect("record declarations and original source bytes");
    }
    let frames = [
        (
            "rest/events",
            public_payload("polymarket-us/catalog/rest_events_price_range.json"),
        ),
        (
            "rest/book",
            public_payload("polymarket-us/catalog/rest_market_book.json"),
        ),
        (
            "rest/balances",
            evidence::read("20261205T0700Z/pmus/account_balances.json"),
        ),
    ];
    for (channel, payload) in frames {
        let index = writer.next_seq().0;
        writer
            .append_batch_stamped(vec![(
                Stamp {
                    wall_ns: 1_796_835_491_000_000_000 + index,
                    monotonic_ns: index + 1,
                },
                Record::Frame {
                    stream_id: index + 1,
                    origin: "polymarket-us".to_owned(),
                    channel: channel.to_owned(),
                    account: "recorded-account".to_owned(),
                    direction: Direction::In,
                    kind: 200,
                    payload,
                },
                StorageClass::Permanent,
            )])
            .expect("append original evidence");
    }
    writer.flush().expect("flush");
    let mut live = Desk::open_view_only(&directory).expect("desk");
    live.catch_up().expect("live fold");
    assert_eq!(live.counts().decode_errors, 0);
    assert!(
        !live.view().books().is_empty(),
        "the real depth must reach View"
    );
    assert!(
        !live.view().accounts().is_empty(),
        "the real native cash must reach View"
    );
    let decision = recompute(live.view()).expect("compile and independently check");
    assert!(
        decision.input_identity["native_domain"]["orders"]
            .as_u64()
            .is_some_and(|count| count > 0),
        "the recorded book and contract must compile to native order alternatives"
    );
    assert!(
        decision.portfolio.is_some(),
        "the replay control must exercise an actual checked portfolio: {:?}",
        decision.failure
    );
    let prepared = prepare(live.view(), &decision).expect("prepare exact-cut record");
    compare_record(&prepared.record, live.view()).expect("same source and claim");
    let receipt = writer
        .append_durable_with_deps(prepared.record.clone(), &prepared.dependencies)
        .expect("durable record");
    assert_eq!(
        receipt.seq.0, decision.cut,
        "exclusive evidence prefix permits adjacent record"
    );
    let report = verify_tape(&directory, None).expect("cold independent production replay");
    assert_eq!((report.decisions, report.matched), (1, 1));

    for field in ["input_sha256", "admitted"] {
        let mut forged = prepared.record.clone();
        let Record::EconomicDecision { payload, .. } = &mut forged else {
            unreachable!()
        };
        let mut value: Value = serde_json::from_slice(payload).expect("record");
        value[field] = if field == "admitted" {
            json!(!value[field].as_bool().expect("bool"))
        } else {
            json!(vec![0u8; 32])
        };
        *payload = serde_json::to_vec(&value).expect("forgery");
        assert!(
            compare_record(&forged, live.view()).is_err(),
            "changed {field}"
        );
    }
    let mut forged = prepared.record.clone();
    let Record::EconomicDecision { payload, .. } = &mut forged else {
        unreachable!()
    };
    let original_payload = payload.clone();
    let mut value: Value = serde_json::from_slice(payload).expect("record");
    value["admitted"] = json!(!value["admitted"].as_bool().expect("bool"));
    *payload = serde_json::to_vec(&value).expect("forgery");
    let changed_byte = original_payload
        .iter()
        .zip(payload.iter())
        .position(|(expected, actual)| expected != actual)
        .expect("the recorded admission claim changed");
    let forged_receipt = writer
        .append_durable(forged)
        .expect("record adversarial claim");
    assert_eq!(
        verify_tape(&directory, None).expect_err("forgery must not replay"),
        format!(
            "decision {}: economic replay mismatch at byte {changed_byte}",
            forged_receipt.seq.0
        )
    );
    drop(live);
    drop(writer);
    fs::remove_dir_all(directory).expect("remove test tape");
}
