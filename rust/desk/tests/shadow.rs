//! Recorded TWS v228 frames through the production stateful decoder, View, exact
//! conservation check, durable economic decision, and a second independent fold.
use desk::shadow::ShadowReplay;
use exact::certificate::Verdict;
use exact::funding::{Funded, FundingInvalid};
use serde_json::Value;
use std::fs;
use std::path::PathBuf;
use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter};

fn history() -> Vec<Vec<u8>> {
    let raw: Value = serde_json::from_str(include_str!(
        "../../../rows/evidence/fixtures/ibkr/account/tws_v228_history_window.json"
    ))
    .expect("recorded TWS history");
    raw["frames"]
        .as_array()
        .expect("frames")
        .iter()
        .filter(|f| f["kind"] == "received")
        .map(|f| {
            let data = f["hex"].as_str().expect("wire bytes");
            (0..data.len())
                .step_by(2)
                .map(|i| u8::from_str_radix(&data[i..i + 2], 16).expect("hex"))
                .collect()
        })
        .collect()
}

fn tape() -> (PathBuf, TapeWriter) {
    let dir = std::env::temp_dir().join(format!(
        "shadow-cut-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let writer = TapeWriter::open(&dir, TapeConfig::unbounded()).expect("writer");
    intake::fixture::declare(&writer, &["ibkr", "polymarket-us"]);
    (dir, writer)
}

fn append(writer: &TapeWriter, origin: &str, bytes: &[u8]) -> u64 {
    let seq = writer.next_seq().0;
    writer
        .append_batch_stamped(vec![(
            Stamp {
                wall_ns: 1_796_663_400_341_863_000 + seq,
                monotonic_ns: seq + 1,
            },
            Record::Frame {
                stream_id: 1,
                origin: origin.to_owned(),
                channel: "tws/v228".to_owned(),
                account: String::new(),
                direction: Direction::In,
                kind: 200,
                payload: bytes.to_vec(),
            },
            StorageClass::Permanent,
        )])
        .expect("append frame");
    seq
}

#[test]
fn separate_keeper_receipts_are_not_one_cash_snapshot() {
    let frames = history();
    let (dir, writer) = tape();
    let available = append(&writer, "ibkr", &frames[9]);
    let nav = append(&writer, "ibkr", &frames[11]);
    let total = append(&writer, "ibkr", &frames[12]);
    // A repeated receipt changes only the coordinate it actually witnesses.
    let latest_nav = append(&writer, "ibkr", &frames[11]);
    writer.flush().expect("flush");
    let mut replay = ShadowReplay::open(&dir, None, None).expect("open");
    assert!(replay.evaluate().is_err());
    replay.advance_to(total).expect("two native receipts");
    {
        let cut = replay.evaluate().expect("decision");
        let row = cut.cash().next().expect("account");
        assert!(row.total.is_none() && row.hold.is_none());
        assert_eq!(row.ledger.attested_cut, None);
        assert_eq!(row.net_liquidation.expect("nav").sequence, nav);
        assert!(cut.view().source_lineages().is_empty());
        assert_eq!(cut.view().account_evidence_lineages().len(), 2);
        assert!(!cut.decision().admitted);
    }
    let end = latest_nav + 1;
    let cut = replay.poll().expect("live poll").expect("decision");
    assert_eq!(cut.decision().cut, end);
    let row = cut.cash().next().expect("account");
    for (obs, seq, payload) in [
        (row.total, total, frames[12].as_slice()),
        (row.available, available, frames[9].as_slice()),
        (row.net_liquidation, latest_nav, frames[11].as_slice()),
    ] {
        let obs = obs.expect("keeper coordinate");
        assert_eq!(obs.sequence, seq);
        assert_eq!(obs.stamp.monotonic_ns, seq + 1);
        let source = obs.retained_source.expect("retained version");
        let doc = cut
            .view()
            .retained_account_evidence(source)
            .expect("original");
        assert_eq!(doc.bytes(), payload);
        assert!(cut.view().retained_governing_document(source).is_none());
    }
    assert!(matches!(
        row.headroom,
        Funded::Invalid {
            reason: FundingInvalid::ConservationRefused
        }
    ));
    assert_eq!(cut.view().account_evidence_lineages().len(), 3);
    assert!(matches!(
        cut.conservation().next().expect("proof").verdict,
        Verdict::Rejected { .. }
    ));
    assert!(!cut.decision().admitted);
    let prepared = cut.prepare().expect("economic record");
    let receipt = writer
        .append_durable_with_deps(prepared.record.clone(), &prepared.dependencies)
        .expect("persist");
    assert_eq!(receipt.seq.0, end);
    assert!(replay.poll().expect("self receipt").is_none());
    assert_eq!(replay.next_sequence(), end + 1);
    let mut cold = ShadowReplay::open(&dir, None, None).expect("cold");
    cold.advance_to(end - 1).expect("earlier cut");
    assert!(cold.verify(&prepared.record).is_err());
    cold.advance_to(end).expect("decision cut");
    cold.verify(&prepared.record).expect("cold equality");
    assert!(cold.advance_to(total).is_err());
    let report = desk::persistence::verify_tape(&dir, None).expect("recorded decision");
    assert_eq!((report.decisions, report.matched), (1, 1));
    drop(writer);
    fs::remove_dir_all(dir).expect("remove test tape");
}

#[test]
fn cannot_route_another_origin_into_a_keeper_session_or_resume_after_failure() {
    let (dir, writer) = tape();
    let frames = history();
    let bad = append(&writer, "other-keeper", &frames[9]);
    append(&writer, "ibkr", &frames[11]);
    writer.flush().expect("flush");
    let mut replay = ShadowReplay::open(&dir, None, None).expect("open");
    replay.advance_to(bad).expect("prior prefix");
    assert!(replay.step().is_err());
    assert!(replay.step().is_err());
    assert!(replay.evaluate().is_err());
    drop(writer);
    fs::remove_dir_all(dir).expect("remove test tape");
}

#[test]
fn retention_receipts_do_not_replace_the_market_path() {
    let dir = std::env::temp_dir().join(format!(
        "shadow-archive-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns
    ));
    let archive = dir.join("archive");
    fs::create_dir_all(&archive).expect("archive");
    let mut config = TapeConfig::unbounded();
    config.rolling_segment_bytes = Some(1);
    config.compact_rolling = false;
    let writer = TapeWriter::open(&dir, config).expect("writer");
    intake::fixture::declare(&writer, &["ibkr", "polymarket-us"]);
    let frames = history();
    append(&writer, "ibkr", &frames[9]);
    let book: Value = serde_json::from_str(include_str!(
        "../../../rows/evidence/fixtures/polymarket-us/catalog/rest_market_book.json"
    ))
    .expect("recorded depth");
    for _ in 0..3 {
        writer
            .append_with_class(
                Record::Frame {
                    stream_id: 2,
                    origin: "polymarket-us".into(),
                    channel: "rest/book".into(),
                    account: String::new(),
                    direction: Direction::In,
                    kind: 200,
                    payload: serde_json::to_vec(&book["payload"]).expect("book"),
                },
                StorageClass::Rolling,
            )
            .expect("rolling quote");
    }
    let cut = append(&writer, "ibkr", &frames[12]) + 1;
    // The closed market segments go to the archive and, on their receipts, off local disk.
    assert!(!writer.archive_closed_to(&archive).expect("archive").is_empty());
    assert!(!writer.prune_archived(writer.next_seq()).expect("prune").is_empty());
    writer.close("test").expect("close");
    drop(writer);
    let mut local = ShadowReplay::open(&dir, None, None).expect("local");
    assert_eq!(
        local.advance_to(cut).expect_err("missing market path"),
        "expected sequence 3, received 6"
    );
    assert!(local.evaluate().is_err());
    let mut restored = ShadowReplay::open(&dir, Some(&archive), None).expect("archive");
    restored.advance_to(cut).expect("complete prefix");
    let snapshot = restored.evaluate().expect("decision");
    assert_eq!(snapshot.decision().cut, cut);
    assert!(!snapshot.view().books().is_empty());
    assert!(snapshot.cash().next().expect("ledger").total.is_some());
    fs::remove_dir_all(dir).expect("remove test tape");
}
