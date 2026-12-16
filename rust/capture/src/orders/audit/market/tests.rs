use super::*;
use exact::name::{Agreement, Scoped};
use tape::{
    record::Direction,
    store::{TapeConfig, TapeWriter},
};

fn payload(fixture: &[u8]) -> serde_json::Value {
    let mut row: serde_json::Value = serde_json::from_slice(fixture).unwrap();
    row["payload"].take()
}

#[test]
fn historical_ending_retires_the_later_source_for_audit() {
    let dir = std::env::temp_dir().join(format!(
        "capture-audit-end-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).unwrap();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    let begin = |run_id| {
        writer
            .append(Record::Began {
                run_id,
                monotonic_clock: tape::clock::MONOTONIC_CLOCK.into(),
                binary_sha256: [0; 32],
            })
            .unwrap();
        for f in codec::provenance::load_source_bundle(&root).unwrap().frames {
            writer
                .append(Record::Frame {
                    stream_id: 0,
                    origin: f.origin,
                    channel: f.channel,
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: f.payload,
                })
                .unwrap();
        }
    };
    let frame = |stream_id, body: &serde_json::Value| {
        writer
            .append(Record::Frame {
                stream_id,
                origin: "kalshi".into(),
                channel: "ws/v2".into(),
                account: "control".into(),
                direction: Direction::In,
                kind: 1,
                payload: serde_json::to_vec(body).unwrap(),
            })
            .unwrap()
            .seq
            .0
    };

    let snapshot = payload(include_bytes!(
        "../../../../../../rows/evidence/fixtures/kalshi/orderbook_snapshot_populated.json"
    ));
    let mut determined = payload(include_bytes!(
        "../../../../../../rows/evidence/fixtures/kalshi/lifecycle_determined_binary.json"
    ));
    let mut settled = payload(include_bytes!(
        "../../../../../../rows/evidence/fixtures/kalshi/lifecycle_settled.json"
    ));
    // Use the same scoped ticker for the recorded ladder and lifecycle messages.
    let ticker = snapshot["msg"]["market_ticker"].clone();
    determined["msg"]["market_ticker"] = ticker.clone();
    settled["msg"]["market_ticker"] = ticker.clone();
    let listing = Agreement::of(Scoped::of(
        b"kalshi market",
        ticker.as_str().unwrap().as_bytes(),
    ));
    begin(41);
    let before = frame(1, &snapshot);
    frame(2, &determined);
    let preliminary = frame(3, &snapshot);
    let ended = frame(4, &settled);
    begin(42);
    let later = frame(5, &snapshot);
    writer.close("end").unwrap();

    let blobs = BlobStore::for_tape_dir(&dir);
    let mut cold = Fold::with_blob_store(blobs.clone());
    let mut reader = TapeReader::open(&dir).unwrap();
    while reader.next_seq().0 <= later {
        let env = reader.read_next().unwrap().unwrap();
        cold.take(&env);
        if [before, preliminary].contains(&env.seq.0) {
            assert!(cold.market().book("kalshi", &listing).is_some());
        }
        if env.seq.0 == ended {
            assert!(cold
                .view()
                .ended_listings()
                .any(|key| *key == view::scoped_key(listing.id())));
        }
    }
    assert!(cold.market().book("kalshi", &listing).is_none());
    let mut audit = Replay::default();
    for (receipt, live) in [
        (before, true),
        (preliminary, true),
        (later, false),
        (before, true),
        (later, false),
    ] {
        let book = audit
            .book(&dir, None, &blobs, "kalshi", &listing, receipt)
            .unwrap();
        assert_eq!(book.is_some(), live, "at receipt {receipt}");
    }
    std::fs::remove_dir_all(dir).unwrap();
}
