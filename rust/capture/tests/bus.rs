//! Capture folds its tape once and publishes what each receipt did. A follower of the ring, which
//! never decodes a frame, holds the state a decoding fold of the same tape holds.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use capture::applier::{self, Bus, Ended};
use capture::{run, CaptureConfig, StopSignal};
use intake::bus::{Followed, Follower, Replica};
use intake::Fold;
use tape::clock;
use tape::record::{Direction, Record, Seq};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter};
use wire::credentials::Credentials;
use wire::tls::TrustStore;

fn scratch(label: &str) -> PathBuf {
    PathBuf::from("/tmp").join(format!(
        "sa-cap-bus-{label}-{}-{}",
        std::process::id(),
        tape::clock::now().monotonic_ns % 1_000_000
    ))
}

/// One run of capture with no feeds: it records the run's beginning, the declared sources, the
/// accounts it keeps and its end, and stops at once because its stop file already exists.
fn run_once(dir: &Path, ring: &Path, stop_file: &Path) -> String {
    let config = CaptureConfig {
        directory: dir.to_owned(),
        public_origins: Vec::new(),
        credentials: Arc::new(Credentials::new()),
        host_overrides: BTreeMap::new(),
        server_overrides: BTreeMap::new(),
        tws: None,
        stop_file: Some(stop_file.to_owned()),
        disk_floor_bytes: 1_024,
        retain_closed_segments: None,
        archive_dir: None,
        blob_dir: None,
        word_path: None,
        bus: Some(Bus {
            ring: ring.to_owned(),
            bytes: 256 << 20,
        }),
        trust: Arc::new(TrustStore::webpki_mozilla()),
        enable_feeds: false,
    };
    run(config, StopSignal::new()).expect("capture runs and stops")
}

/// Everything the ring holds past what `follower` has, applied; the number of steps taken.
fn drain(follower: &mut Follower) -> u64 {
    let mut taken = 0;
    loop {
        match follower.poll() {
            Ok(Followed::Step(outcome)) => {
                assert!(
                    outcome.decode_error.is_none(),
                    "step {}: {:?}",
                    outcome.cut,
                    outcome.decode_error
                );
                taken += 1;
            }
            Ok(Followed::Level) => return taken,
            Ok(Followed::Gap { from, to }) => panic!("gap {from}..{to}"),
            Err(stopped) => panic!("follower stopped: {stopped:?}"),
        }
    }
}

/// A fold that decoded every record of the tape, and how many records it took.
fn decoded(dir: &Path) -> (Fold, u64) {
    let mut reader = TapeReader::open(dir).expect("open the tape");
    let mut fold = Fold::with_blob_store(reader.blob_store());
    let mut records = 0;
    while let Some(env) = reader.read_next().expect("read the tape") {
        let outcome = fold.take(&env);
        assert!(outcome.decode_error.is_none(), "{:?}", outcome.decode_error);
        records += 1;
    }
    (fold, records)
}

fn same_state(follower: &Follower, cold: &Fold) {
    let (followed, decoded) = (follower.view(), cold.view());
    assert_eq!(followed.cut_u64(), decoded.cut_u64());
    assert!(
        followed.venue_terms() == decoded.venue_terms(),
        "the follower's declared venue terms differ from a decoding fold's"
    );
    assert!(!decoded.venue_terms().is_empty(), "the control folded no declared term");
    assert_eq!(followed.listings().len(), decoded.listings().len());
    assert!(followed.accounts().keys().eq(decoded.accounts().keys()));
    assert!(followed.word().is_some() == decoded.word().is_some());
}

#[test]
fn a_follower_of_captures_ring_holds_the_state_a_decoding_fold_of_the_tape_holds() {
    let dir = scratch("tape");
    let ring = scratch("ring");
    let stop_file = scratch("stop");
    fs::write(&stop_file, b"").expect("stop file");

    // First run, on an empty tape. The follower attaches after capture has gone: the ring is
    // read from the oldest step it holds, which here is the run's first.
    run_once(&dir, &ring, &stop_file);
    let blobs = TapeReader::open(&dir).expect("open the tape").blob_store();
    let mut follower =
        Follower::attach(&ring, Replica::new(Some(blobs.clone()))).expect("attach to the ring");
    let first_run = drain(&mut follower);
    let (cold, records) = decoded(&dir);
    assert_eq!(first_run, records, "one step for each record of the run");
    assert!(first_run >= 3, "a run is at least its beginning, a declared source and its end");
    same_state(&follower, &cold);
    let after_first = follower.published();
    assert_eq!(after_first, cold.view().cut_u64());

    // Second run, on the same tape. Capture's fold reads the first run back from the tape and
    // puts only the second on a new ring. A follower that holds the first run's state continues
    // from the new ring's first step with nothing missing between them.
    let held = follower.view().clone();
    drop(follower);
    run_once(&dir, &ring, &stop_file);
    let mut follower = Follower::attach(&ring, Replica::of(held, Some(blobs.clone()), after_first))
        .expect("attach to the second run's ring");
    assert_eq!(follower.resumes_at(), after_first);
    let second_run = drain(&mut follower);
    let (cold, records) = decoded(&dir);
    assert_eq!(first_run + second_run, records);
    same_state(&follower, &cold);

    // A follower with nothing, attached to the second run's ring, is told what it lacks and is
    // not handed a step to apply on top of a state it does not have.
    let mut empty = Follower::attach(&ring, Replica::new(Some(blobs))).expect("attach");
    assert!(matches!(
        empty.poll(),
        Ok(Followed::Gap { from: 0, to }) if to == after_first
    ));
    assert!(matches!(
        empty.poll(),
        Err(intake::bus::Stopped::Gapped { from: 0, to }) if to == after_first
    ));

    let _ = fs::remove_dir_all(&dir);
    let _ = fs::remove_file(&ring);
    let _ = fs::remove_file(&stop_file);
}

/// A frame capture itself writes and the fold reads without a venue: its latency report.
fn report() -> Record {
    Record::Frame {
        stream_id: 0,
        origin: "capture".to_owned(),
        channel: "runtime/latency".to_owned(),
        account: String::new(),
        direction: Direction::In,
        kind: 1,
        payload: br#"{"schema":1,"series":[]}"#.to_vec(),
    }
}

#[test]
fn a_read_of_the_one_state_runs_when_the_fold_has_reached_its_cut_and_not_before() {
    let dir = scratch("ledger");
    let writer = Arc::new(TapeWriter::open_live(&dir, TapeConfig::unbounded()).expect("open"));
    let tap = writer.tap().expect("tap");
    let (fold, ledger) =
        applier::spawn(Arc::clone(&writer), tap, None, 7, StopSignal::new()).expect("spawn");
    writer
        .append_durable(Record::Began {
            run_id: 7,
            monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: [0; 32],
        })
        .expect("began");

    // Everything sequenced so far is one record: a read of now sees exactly it.
    assert_eq!(ledger.now(|view| view.cut_u64()), Ok(1));

    // A read at a cut the fold has not reached is held. The read of now asked after it is
    // answered at cut 1 while it waits, which it could not be had the first been run on asking.
    let later = ledger.ask(Seq(3), |view| view.cut_u64()).expect("ask");
    let beyond = ledger.ask(Seq(1_000), |view| view.cut_u64()).expect("ask");
    assert_eq!(ledger.now(|view| view.cut_u64()), Ok(1));
    writer
        .ingest(clock::now(), report(), StorageClass::Permanent)
        .expect("ingest");
    writer
        .ingest(clock::now(), report(), StorageClass::Permanent)
        .expect("ingest");
    // It runs once the receipts before its cut are folded, and it saw them.
    assert_eq!(later.wait(), Ok(3));
    assert_eq!(ledger.at(Seq(3), |view| view.cut_u64()), Ok(3));

    // The tape closes at its fourth record. A read at a cut the tape never reached is told the
    // fold ended, whether it was asked before the close or after; it is not run on a state
    // short of what it asked for.
    assert_eq!(writer.close("sealed").expect("close"), Seq(3));
    fold.join().expect("the fold's thread");
    assert_eq!(beyond.wait(), Err(Ended));
    assert_eq!(ledger.at(Seq(1_000), |view| view.cut_u64()), Err(Ended));
    assert_eq!(ledger.now(|view| view.cut_u64()), Err(Ended));
    let _ = fs::remove_dir_all(&dir);
}
