//! The asynchronous boundary uses retained live PMUS catalog, depth, cash and position bytes.
//! A barrier delays the actual production solve while another reader advances. No successful
//! economic verdict, transition law, account history or fill is invented for the control.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc};
use std::time::{Duration, Instant};

use desk::persistence::{compare_record, prepare, recompute, verify_tape};
use desk::shadow::{ShadowSource, ShadowWorker};
use desk::Desk;
use serde_json::Value;
use tape::clock::Stamp;
use tape::record::{Direction, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeWriter};

struct Scratch(PathBuf);

impl Scratch {
    fn new(label: &str) -> Self {
        Self(std::env::temp_dir().join(format!(
            "semarb-shadow-{label}-{}-{}",
            std::process::id(),
            tape::clock::now().monotonic_ns
        )))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn payload(path: &str) -> Vec<u8> {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../rows/evidence/fixtures")
        .join(path);
    let document: Value =
        serde_json::from_slice(&fs::read(path).expect("retained live frame")).expect("JSON");
    let (authority, _) = document["channel"]
        .as_str()
        .expect("publisher channel")
        .split_once('/')
        .expect("publisher authority and resource");
    let target = document["http_exchange"]["target"]
        .as_str()
        .expect("recorded request target");
    assert_eq!(document["origin"], "polymarket-us");
    assert_eq!(document["http_exchange"]["method"], "GET");
    assert_eq!(document["http_exchange"]["status"], 200);
    assert_eq!(
        document["source_ref"],
        format!("GET https://{authority}{target} (live read-only capture)")
    );
    serde_json::to_vec(&document["payload"]).expect("original publisher payload")
}

fn append(writer: &TapeWriter, origin: &str, channel: &str, bytes: Vec<u8>) {
    let seq = writer.next_seq().0;
    writer
        .append_batch_stamped(vec![(
            Stamp {
                wall_ns: 1_796_835_491_000_000_000 + seq,
                monotonic_ns: seq + 1,
            },
            Record::Frame {
                stream_id: 1,
                origin: origin.to_owned(),
                channel: channel.to_owned(),
                account: "recorded-account".to_owned(),
                direction: Direction::In,
                kind: 200,
                payload: bytes,
            },
            StorageClass::Permanent,
        )])
        .expect("append recorded source bytes");
}

fn recorded_tape(path: &Path) -> Arc<TapeWriter> {
    let writer = Arc::new(TapeWriter::open(path, TapeConfig::unbounded()).expect("writer"));
    let sources = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rows/sources");
    for source in intake::provenance::load_source_bundle(&sources)
        .expect("retained governing sources")
        .frames
    {
        append(&writer, &source.origin, &source.channel, source.payload);
    }
    for (channel, file) in [
        (
            "rest/events",
            "polymarket-us/catalog/rest_events_price_range.json",
        ),
        ("rest/book", "polymarket-us/catalog/rest_market_book.json"),
        (
            "rest/balances",
            "polymarket-us/account/rest_account_balances.json",
        ),
    ] {
        append(&writer, "polymarket-us", channel, payload(file));
    }
    writer.flush().expect("publish source prefix");
    writer
}

fn source(path: &Path) -> ShadowSource {
    ShadowSource {
        tape_dir: path.to_path_buf(),
        archive_dir: None,
        blob_dir: None,
    }
}

#[test]
fn recorded_ingestion_advances_during_solve_and_coalesced_results_replay_at_their_cuts() {
    let directory = Scratch::new("isolation");
    let writer = recorded_tape(&directory.0);
    let first_cut = writer.next_seq().0;
    let mut live = Desk::open_view_only(&directory.0).expect("live reader");
    live.catch_up_to_cut(first_cut)
        .expect("complete initial cut");
    assert_eq!(live.counts().decode_errors, 0);
    assert!(!live.view().books().is_empty());
    assert!(!live.view().accounts().is_empty());

    let (entered_tx, entered_rx) = mpsc::sync_channel(1);
    let (release_tx, release_rx) = mpsc::sync_channel(1);
    let (result_tx, result_rx) = mpsc::sync_channel(2);
    let output = writer.clone();
    let mut first = true;
    let worker = ShadowWorker::spawn(source(&directory.0), move |frozen, progress| {
        if first {
            first = false;
            entered_tx
                .send(frozen.view().cut_u64())
                .map_err(|error| error.to_string())?;
            release_rx.recv().map_err(|error| error.to_string())?;
        }
        let decision = recompute(frozen.view())?;
        let prepared = prepare(frozen.view(), &decision)?;
        compare_record(&prepared.record, frozen.view())?;
        let late_by = progress.lag_after(decision.cut)?;
        let receipt = output
            .append_durable_with_deps(prepared.record.clone(), &prepared.dependencies)
            .map_err(|error| error.to_string())?;
        result_tx
            .send((decision.cut, late_by, receipt.seq.0, prepared.record))
            .map_err(|error| error.to_string())?;
        Ok(())
    })
    .expect("optimizer worker");
    assert!(worker.request(first_cut).expect("initial cut"));
    assert_eq!(
        entered_rx
            .recv_timeout(Duration::from_secs(20))
            .expect("worker reached frozen cut"),
        first_cut
    );
    assert!(!worker
        .request(first_cut)
        .expect("duplicate request is idempotent"));
    assert!(worker.request(first_cut - 1).is_err());

    // Original position bytes and a repeated delivery of the original depth snapshot enter
    // the live fold while the worker is held before optimization. Only solve requests coalesce.
    append(
        &writer,
        "polymarket-us",
        "rest/positions",
        payload("polymarket-us/account/rest_portfolio_positions.json"),
    );
    writer.flush().expect("publish inventory");
    let intervening_cut = writer.next_seq().0;
    live.catch_up_to_cut(intervening_cut)
        .expect("live inventory fold");
    worker
        .request(intervening_cut)
        .expect("pending inventory cut");
    append(
        &writer,
        "polymarket-us",
        "rest/book",
        payload("polymarket-us/catalog/rest_market_book.json"),
    );
    writer.flush().expect("publish repeated original book");
    let latest_cut = writer.next_seq().0;
    live.catch_up_to_cut(latest_cut).expect("live book fold");
    worker.request(latest_cut).expect("coalesced newer cut");
    assert_eq!(live.counts().decode_errors, 0);
    assert_eq!(live.view().cut_u64(), latest_cut);
    let waiting = worker.progress().status();
    assert_eq!(waiting.active_cut, first_cut);
    assert_eq!(waiting.completed_cut, 0);
    assert_eq!(waiting.requested_cut, latest_cut);
    assert_eq!(waiting.observed_cut, latest_cut);
    assert!(result_rx.try_recv().is_err(), "the optimizer is still held");

    release_tx.send(()).expect("release production solve");
    let first = result_rx
        .recv_timeout(Duration::from_secs(30))
        .expect("original-cut economic result");
    let second = result_rx
        .recv_timeout(Duration::from_secs(30))
        .expect("coalesced latest-cut economic result");
    assert_eq!(first.0, first_cut);
    assert_eq!(first.1, latest_cut - first_cut);
    assert!(
        first.2 >= latest_cut,
        "an old cut is durably recorded after newer evidence"
    );
    assert_eq!(second.0, latest_cut);
    assert_eq!(second.1, 0);
    assert!(
        compare_record(&first.3, live.view()).is_err(),
        "a stale cut is not the live cut"
    );
    compare_record(&second.3, live.view()).expect("latest source cut reproduces exactly");
    while live
        .step_one_contiguous()
        .expect("ingest derived records")
        .is_some()
    {
        worker.observe(live.view().cut_u64());
    }
    assert_eq!(live.counts().economic_decisions, 2);
    assert_eq!(
        worker
            .progress()
            .lag_after(latest_cut)
            .expect("observed lag"),
        2
    );
    assert_eq!(worker.progress().status().requested_cut, latest_cut);
    worker.finish().expect("finish worker after both writes");
    let replay = verify_tape(&directory.0, None).expect("independent source-cut replay");
    assert_eq!((replay.decisions, replay.matched), (2, 2));
    assert_eq!(replay.last_evidence_cut, Some(latest_cut));
    assert_eq!(replay.last_decision_seq, Some(second.2));
}

#[test]
fn unavailable_recorded_prefix_stops_worker_before_economic_processing() {
    let directory = Scratch::new("missing-prefix");
    let writer = recorded_tape(&directory.0);
    let source_cut = writer.next_seq().0;
    let mut worker = ShadowWorker::spawn(source(&directory.0), |_, _| {
        panic!("an unavailable source record must not reach economic processing")
    })
    .expect("optimizer worker");
    worker
        .request(source_cut + 1)
        .expect("request a genuinely unavailable record");
    let deadline = Instant::now() + Duration::from_secs(20);
    let error = loop {
        if let Err(error) = worker.check() {
            break error;
        }
        assert!(
            Instant::now() < deadline,
            "worker did not surface the missing prefix"
        );
        std::thread::sleep(Duration::from_millis(1));
    };
    assert_eq!(
        error,
        format!(
            "shadow cut {}: tape read error: evidence ends at {source_cut} before requested cut {}",
            source_cut + 1,
            source_cut + 1
        )
    );
    assert_eq!(worker.progress().status().completed_decisions, 0);
}
