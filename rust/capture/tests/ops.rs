//! Capture's fold keeps its ops store and restarts from it. On a tape of recorded receipts (the
//! pinned prefix of the Ashburn operating tape, as `intake/tests/ops.rs` reads it), a capture fold
//! with an ops store stores every step it publishes and writes checkpoints from its follower; a
//! fold started again on the same tape begins at the newest checkpoint and reads only what the
//! store does not hold. Each time, the store holds the steps and chains of a fold that reads the
//! whole tape from its first record and never stops, and its last checkpoint is that fold's own
//! snapshot, byte for byte. That holds after a clean stop and after a crash, taken here as a copy
//! of the tape's directory made while capture runs, after a checkpoint inside the run.
use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use capture::applier::{self, Ops, Restart, Stored};
use capture::latency::LatencyRegistry;
use capture::StopSignal;
use intake::bus::Publisher;
use intake::ops::{store_dir, LedgerReader};
use intake::Fold;
use tape::clock;
use tape::record::Record;
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter};

const PREFIX: &str = "operating-20261213T0105Z-prefix";
/// The first run's receipts recorded before the second run's.
const FIRST_RUN: usize = 2_000;
const BUILD: [u8; 32] = [9; 32];

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("semarb-capture-ops-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    dir
}

/// The recorded receipts: the start of the prefix's first run, which ends there as a crash
/// would, then its second run to the prefix's end.
fn recorded() -> Vec<Record> {
    let dir = evidence::root().join(PREFIX);
    let mut names: Vec<String> = fs::read_dir(&dir)
        .expect("the pinned operating-tape prefix is in the private store")
        .map(|entry| entry.expect("a directory entry").file_name().into_string().expect("a UTF-8 name"))
        .collect();
    names.sort();
    for name in &names {
        let _ = evidence::read(&format!("{PREFIX}/{name}"));
    }
    let mut reader = TapeReader::open_with_rolling_limit(&dir, 0).expect("open the prefix");
    let mut records = Vec::new();
    while let Some(env) = reader.read_next().expect("read the prefix") {
        records.push(env.record);
    }
    let second_run = records
        .iter()
        .skip(1)
        .position(|record| matches!(record, Record::Began { .. }))
        .map(|position| position + 1)
        .expect("the prefix reaches the second run");
    assert!(second_run > FIRST_RUN);
    let mut kept: Vec<Record> = records[..FIRST_RUN].to_vec();
    kept.extend(records.drain(second_run..));
    kept
}

/// A tape holding the recorded receipts, as a recorder that stopped left it.
fn seeded(dir: &Path) {
    let writer = TapeWriter::open(dir, TapeConfig::unbounded()).expect("open the tape");
    for record in recorded() {
        writer.append_with_class(record, StorageClass::Permanent).expect("record");
    }
    writer.close("seeded").expect("close the seeded tape");
}

fn ops() -> Ops {
    Ops {
        build: BUILD,
        checkpoint_every: NonZeroU64::new(700).expect("nonzero"),
    }
}

/// One run of capture's fold with its store on the tape in `dir`: started as capture starts it
/// (tapped before the run's `Began`), then `during` while it runs, then closed. Where it
/// restarted from.
fn run(dir: &Path, run_id: u64, during: impl FnOnce(&applier::Ledger)) -> Option<Restart> {
    let writer = Arc::new(TapeWriter::open_live(dir, TapeConfig::unbounded()).expect("open the tape"));
    let tap = writer.tap().expect("tap");
    let (fold, ledger) = applier::spawn(
        Arc::clone(&writer),
        tap,
        None,
        Some(&ops()),
        run_id,
        Arc::new(LatencyRegistry::new()),
        StopSignal::new(),
    )
    .expect("start the fold");
    writer
        .append_durable(Record::Began {
            run_id,
            monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: BUILD,
        })
        .expect("began");
    ledger.now(|view| view.cut_u64()).expect("the fold holds the tape");
    during(&ledger);
    let restart = ledger.restart();
    writer.close("stop").expect("close");
    drop(ledger);
    fold.join().expect("the fold ends");
    restart
}

/// A fold of the whole tape from its first record, as an offline reader makes one: its chain
/// after each receipt, and its snapshot at the end.
fn cold(dir: &Path) -> (Vec<(u64, [u8; 32])>, Vec<u8>) {
    let mut reader = TapeReader::open(dir).expect("open the tape");
    let mut publisher = Publisher::new(Fold::with_blob_store(reader.blob_store()));
    let mut chains = Vec::new();
    while let Some(env) = reader.read_next().expect("read the tape") {
        let published = publisher.take(&env).expect("fold");
        chains.push((env.seq.0, published.chain));
    }
    (chains, publisher.snapshot().expect("the fold holds its session"))
}

/// The store under `dir` holds a step for every receipt of the tape, with the chain the cold fold
/// has there, and its one checkpoint is at the tape's last receipt and is the cold fold's
/// snapshot.
fn holds_the_cold_fold(dir: &Path, name: &str) {
    let (chains, snapshot) = cold(dir);
    let store = store_dir(dir, &BUILD);
    let mut ledger = LedgerReader::open(&store).expect("ledger");
    let mut stored = Vec::new();
    while let Some((entry, _)) = ledger.next_entry().expect("ledger record") {
        stored.push((entry.step.transition.cut, entry.chain));
    }
    assert_eq!(ledger.ended(), None, "{name}: the ledger stream stopped early");
    assert_eq!(stored.len(), chains.len(), "{name}: the store holds {} of {} receipts", stored.len(), chains.len());
    for (held, folded) in stored.iter().zip(&chains) {
        assert_eq!(held, folded, "{name}: the stored chain at {} is not the cold fold's", folded.0);
    }
    let last = match chains.last() {
        Some((cut, _)) => *cut,
        None => panic!("{name}: an empty tape"),
    };
    let checkpoints = checkpoints(dir);
    assert_eq!(checkpoints, vec![last], "{name}: the store's checkpoints");
    let file = fs::read(store.join(format!("checkpoint_{last:020}.snap"))).expect("the last checkpoint");
    assert!(
        file.len() > snapshot.len() && file[file.len() - snapshot.len()..] == snapshot[..],
        "{name}: the last checkpoint is not the cold fold's snapshot"
    );
}

/// The receipts of the store's checkpoints.
fn checkpoints(dir: &Path) -> Vec<u64> {
    let mut found: Vec<u64> = fs::read_dir(store_dir(dir, &BUILD))
        .expect("store dir")
        .filter_map(|entry| {
            let name = entry.expect("entry").file_name().into_string().expect("a name");
            let (kind, rest) = name.split_once('_')?;
            let (cut, ext) = rest.split_once('.')?;
            (kind == "checkpoint" && ext == "snap").then(|| cut.parse().expect("a cut"))
        })
        .collect();
    found.sort_unstable();
    found
}

fn copy_dir(from: &Path, to: &Path) {
    fs::create_dir_all(to).expect("mkdir");
    for entry in fs::read_dir(from).expect("read dir") {
        let entry = entry.expect("entry");
        let target = to.join(entry.file_name());
        if entry.file_type().expect("type").is_dir() {
            copy_dir(&entry.path(), &target);
        } else {
            // A file renamed away while the directory is copied is one a crash would not leave.
            let _ = fs::copy(entry.path(), &target);
        }
    }
}

#[test]
fn captures_fold_restarts_from_its_ops_store_after_a_stop_and_after_a_crash() {
    let tape = scratch("tape");
    let crashed = scratch("crashed");
    seeded(&tape);

    // The first run folds the whole recording and keeps the store from its start. While it runs,
    // once a checkpoint inside the run is on disk, the tape's directory is copied: what a crash
    // at that moment leaves.
    let first = run(&tape, 1, |ledger| {
        // The store has every step the fold has taken and is writing no checkpoint: what is on
        // disk is a checkpoint inside the run and the steps after it, still being written.
        let held = ledger.now(|view| view.cut_u64()).expect("the fold holds the tape");
        let started = std::time::Instant::now();
        while ledger.stored() != Some(Stored { next: held, checkpointing: false }) {
            assert!(started.elapsed().as_secs() < 120, "the store did not catch up: {:?}", ledger.stored());
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        assert!(!checkpoints(&tape).is_empty(), "no checkpoint inside the run");
        copy_dir(&tape, &crashed);
    });
    assert_eq!(first, None, "a fold with no store to restart from");
    holds_the_cold_fold(&tape, "the first run");

    // Stopped cleanly, the next run starts at the checkpoint at the first run's end and reads
    // nothing of the tape before its own records.
    let stopped_at = *checkpoints(&tape).last().expect("a checkpoint");
    let second = run(&tape, 2, |_| {});
    assert_eq!(
        second,
        Some(Restart { checkpoint: stopped_at, applied: 0, next: stopped_at + 1 }),
        "the run after a stop"
    );
    holds_the_cold_fold(&tape, "the run after a stop");

    // After the crash, the next run starts at the checkpoint the crash left, inside the run, and
    // reads the tape from after it: the store past it went aside.
    let crash_checkpoint = *checkpoints(&crashed).last().expect("the crash left a checkpoint");
    let third = run(&crashed, 3, |_| {});
    let restart = third.expect("the run after a crash restarts from the store");
    assert_eq!(restart.checkpoint, crash_checkpoint, "the run after a crash");
    holds_the_cold_fold(&crashed, "the run after a crash");

    let _ = fs::remove_dir_all(&tape);
    let _ = fs::remove_dir_all(&crashed);
}
