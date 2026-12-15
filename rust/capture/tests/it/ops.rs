//! Capture's fold keeps its ops store and restarts from it. On a tape of recorded receipts (the
//! pinned prefix of the Ashburn operating tape, as `intake/tests/ops.rs` reads it), a capture fold
//! with an ops store stores every step it publishes and a carried checkpoint every 100 receipts
//! and at its stop, and writes no full checkpoint; the checkpointer builds those from the store
//! alone ([`intake::ops::advance`]), here where a timer beside capture runs it, inside the run
//! while the store is written and after the run stops. A fold started again on the same tape
//! begins at the newest checkpoint and reads only what the store does not hold. Each time, the
//! store holds the steps and chains of a fold that reads the whole tape from its first record and
//! never stops, and the checkpoint built at its end is that fold's own snapshot, byte for byte.
//! That holds after a clean stop and after a crash, taken here as a copy of the tape's directory
//! made while capture runs, after a checkpoint built inside the run.
use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::Arc;

use capture::applier::{self, Ops, Restart, Stored};
use capture::latency::LatencyRegistry;
use capture::StopSignal;
use codec::Plane;
use intake::bus::Publisher;
use intake::ops::{advance, plane_dir, store_dir, Advanced, Counted, Keep, LedgerReader, Store};
use intake::Fold;
use tape::blob::BlobStore;
use tape::clock;
use tape::record::{Record, Seq};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter};

const PREFIX: &str = "operating-20261213T0105Z-prefix";
/// The first run's receipts recorded before the second run's, and the second run's: the start of
/// each run as recorded, which holds every kind of receipt the prefix does at a tenth of the
/// folding (the selection intake's controls read, `intake/tests/common`).
const FIRST_RUN: usize = 1_500;
const SECOND_RUN: usize = 700;
const BUILD: [u8; 32] = [9; 32];

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("semarb-capture-ops-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    dir
}

/// The recorded receipts: the start of the prefix's first run, which ends there as a crash
/// would, then the start of its second.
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
    let mut records = Vec::with_capacity(FIRST_RUN + SECOND_RUN);
    let mut second = false;
    while records.len() < FIRST_RUN + SECOND_RUN {
        let Some(env) = reader.read_next().expect("read the prefix") else { break };
        if matches!(env.record, Record::Began { .. }) && !records.is_empty() {
            second = true;
        }
        if second || records.len() < FIRST_RUN {
            records.push(env.record);
        }
    }
    assert!(second && records.len() == FIRST_RUN + SECOND_RUN, "the prefix's runs are shorter than the control reads");
    records
}

/// A tape holding the recorded receipts, as a recorder that stopped left it.
fn seeded(dir: &Path) {
    let writer = TapeWriter::open(dir, TapeConfig::unbounded()).expect("open the tape");
    for record in recorded() {
        writer.append_with_class(record, StorageClass::Permanent).expect("record");
    }
    writer.close("seeded").expect("close the seeded tape");
}

/// The forms this build's stores are named by, as capture names its own.
fn forms() -> [u8; 32] {
    intake::ops::identity()
}

fn ops() -> Ops {
    Ops {
        forms: forms(),
        carry_every: NonZeroU64::new(100).expect("nonzero"),
    }
}

/// The checkpointer, run on the store of the tape at `dir` as a timer beside capture runs it: a
/// full checkpoint at the newest carried one, once that is `every` receipts past the newest full
/// one.
fn checkpointer(dir: &Path, every: NonZeroU64) -> Vec<Advanced> {
    advance(&store_dir(dir, &forms()), Some(BlobStore::for_tape_dir(dir)), every, Keep::Newest, &mut |_| {})
        .expect("the checkpointer builds from the store")
}

/// One run of capture's fold with its store on the tape in `dir`: started as capture starts it
/// (tapped before the run's `Began`), then `during` while it runs, then closed. Where it
/// restarted from.
fn run(dir: &Path, run_id: u64, during: impl FnOnce(&applier::Ledger)) -> Option<Restart> {
    let writer = Arc::new(TapeWriter::open_live(dir, TapeConfig::unbounded()).expect("open the tape"));
    let tap = writer.tap(usize::MAX).expect("tap");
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
            // Each run is another binary's: a store is continued by its forms, whichever binary
            // wrote it, so every restart below is a restart from another binary's store.
            binary_sha256: [u8::try_from(run_id).expect("a small run id"); 32],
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

/// A fold of a tape from its first record, as an offline reader makes one, carried forward as the
/// tape grows: its chain after each receipt.
struct Cold {
    publisher: Publisher,
    chains: Vec<(u64, [u8; 32])>,
}

impl Cold {
    fn new(dir: &Path) -> Cold {
        let blobs = TapeReader::open(dir).expect("open the tape").blob_store();
        Cold { publisher: Publisher::new(Fold::exact_with_blob_store(blobs)), chains: Vec::new() }
    }

    /// This fold as it stood, carried on over the tape at `dir`, whose receipts before it are the
    /// ones it folded.
    fn resumed(dir: &Path, snapshot: &[u8], chains: Vec<(u64, [u8; 32])>) -> Cold {
        let blobs = TapeReader::open(dir).expect("open the tape").blob_store();
        Cold { publisher: Publisher::resume(snapshot, Some(blobs)).expect("the cold fold's snapshot"), chains }
    }

    /// Fold the receipts of the tape at `dir` this fold does not hold yet, through `through` when
    /// it is given.
    fn catch_up(&mut self, dir: &Path, through: Option<u64>) {
        let mut reader = TapeReader::open_at(dir, Seq(self.publisher.taken())).expect("open the tape");
        while through.is_none_or(|through| self.publisher.taken() <= through) {
            let Some(env) = reader.read_next().expect("read the tape") else { break };
            if let Some(published) = self.publisher.take(&env).expect("fold") {
                self.chains.push((env.seq.0, published.chain));
            }
        }
    }
}

/// The store under `dir` holds a step for every receipt the cold fold of its tape folded, with the
/// chain the cold fold has there; and the checkpointer, run after the stop, builds the store's one
/// checkpoint at the tape's last receipt, where the stop took a carried one, and it is the cold
/// fold's snapshot.
fn holds_the_cold_fold(dir: &Path, cold: &Cold, name: &str) {
    let chains = &cold.chains;
    let snapshot = cold.publisher.snapshot().expect("the fold holds its session");
    let store = store_dir(dir, &forms());
    let mut ledger = LedgerReader::open(&store).expect("ledger");
    let mut stored = Vec::new();
    while let Some((entry, _)) = ledger.next_entry().expect("ledger record") {
        stored.push((entry.step.transition.cut, entry.chain));
    }
    assert_eq!(ledger.ended(), None, "{name}: the ledger stream stopped early");
    assert_eq!(stored.len(), chains.len(), "{name}: the store holds {} of {} receipts", stored.len(), chains.len());
    for (held, folded) in stored.iter().zip(chains) {
        assert_eq!(held, folded, "{name}: the stored chain at {} is not the cold fold's", folded.0);
    }
    let last = match chains.last() {
        Some((cut, _)) => *cut,
        None => panic!("{name}: an empty tape"),
    };
    let built = checkpointer(dir, NonZeroU64::MIN);
    assert_eq!(built.last().map(|advanced| advanced.cut), Some(last), "{name}: the checkpointer built {built:?}");
    let checkpoints = checkpoints(dir);
    assert_eq!(checkpoints, vec![last], "{name}: the store's checkpoints");
    let file = fs::read(store.join(format!("checkpoint_{last:020}.snap"))).expect("the last checkpoint");
    assert!(
        file.len() > snapshot.len() && file[file.len() - snapshot.len()..] == snapshot[..],
        "{name}: the last checkpoint is not the cold fold's snapshot"
    );
}

/// The last receipt of the tape at `dir`.
fn last_receipt(dir: &Path) -> u64 {
    let mut reader = TapeReader::open(dir).expect("open the tape");
    let mut last = None;
    while let Some(env) = reader.read_next().expect("read the tape") {
        last = Some(env.seq.0);
    }
    last.expect("a tape with receipts")
}

/// The receipts of the store's checkpoints.
fn checkpoints(dir: &Path) -> Vec<u64> {
    let mut found: Vec<u64> = fs::read_dir(store_dir(dir, &forms()))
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

/// A receipt can be recorded while replay is still in the previous run. A stop
/// carries only the bounded work already handed to the decoder. The next start
/// crosses that exact cut and sees every receipt the writer acknowledged.
#[test]
fn recording_and_stopping_do_not_wait_for_replay() {
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    let tape = scratch("behind");
    let records = recorded();
    seeded(&tape);
    let writer = Arc::new(TapeWriter::open_live(&tape, TapeConfig::unbounded()).expect("open"));
    let tap = writer.tap(applier::TAP_WINDOW).expect("tap");
    let first = tap.first();
    let stop = StopSignal::new();
    let (handle, ledger) = applier::spawn(
        Arc::clone(&writer), tap, None, Some(&ops()), 7, Arc::new(LatencyRegistry::new()), stop.clone(),
    ).expect("start");
    let (paused, wait) = mpsc::channel();
    let (release, resume) = mpsc::channel();
    let _read = ledger.ask_view(Seq(1), move |view| {
        paused.send(view.cut_u64()).expect("signal replay");
        resume.recv_timeout(Duration::from_secs(10)).expect("resume");
    }).expect("ask during replay");
    let cut = wait.recv_timeout(Duration::from_secs(10)).expect("first read");
    assert!(cut < first.0);
    writer.append_durable(Record::Began {
        run_id: 7, monotonic_clock: clock::MONOTONIC_CLOCK.to_owned(), binary_sha256: BUILD,
    }).expect("new run");
    let frame = records.into_iter().find(|r| matches!(r, Record::Frame { .. })).expect("recorded frame");
    writer.append_durable(frame).expect("record while replay is behind");
    let started = Instant::now();
    stop.trigger("behind");
    release.send(()).expect("resume");
    writer.close("behind").expect("close");
    handle.join().expect("bounded stop");
    assert!(started.elapsed() < Duration::from_secs(10));
    let built = checkpointer(&tape, NonZeroU64::MIN);
    let partial = built.last().expect("carry at partial stop").cut;
    assert!(partial < first.0, "replay drained the backlog");
    let restart = run(&tape, 8, |_| {}).expect("restart from partial cut");
    assert_eq!(restart.checkpoint, partial);
    let mut cold = Cold::new(&tape);
    cold.catch_up(&tape, None);
    holds_the_cold_fold(&tape, &cold, "partial stop");
    fs::remove_dir_all(tape).expect("cleanup");
}

#[test]
fn captures_fold_restarts_from_its_ops_store_after_a_stop_and_after_a_crash() {
    let tape = scratch("tape");
    let crashed = scratch("crashed");
    seeded(&tape);

    // The first run folds the whole recording and keeps the store from its start. While it runs,
    // the checkpointer builds a checkpoint inside the run from the store, and then the tape's
    // directory is copied: what a crash at that moment leaves.
    let first = run(&tape, 1, |ledger| {
        // The store has every step the fold has taken; the checkpointer builds at its newest
        // carried checkpoint while the run goes on.
        let held = ledger.now(|view| view.cut_u64()).expect("the fold holds the tape");
        let started = std::time::Instant::now();
        while ledger.stored() != Some(Stored { next: held }) {
            assert!(started.elapsed().as_secs() < 120, "the store did not catch up: {:?}", ledger.stored());
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        let built = checkpointer(&tape, NonZeroU64::new(500).expect("nonzero"));
        assert!(!built.is_empty() && !checkpoints(&tape).is_empty(), "no checkpoint built inside the run");
        copy_dir(&tape, &crashed);
    });
    assert_eq!(first, None, "a fold with no store to restart from");
    // One cold fold serves the three runs: through what the crash left, where it is kept, then on.
    let crash_end = last_receipt(&crashed);
    let mut cold = Cold::new(&tape);
    cold.catch_up(&tape, Some(crash_end));
    let at_crash = (cold.publisher.snapshot().expect("the fold holds its session"), cold.chains.clone());
    cold.catch_up(&tape, None);
    holds_the_cold_fold(&tape, &cold, "the first run");

    // Stopped cleanly, the next run starts at the checkpoint at the first run's end and reads
    // nothing of the tape before its own records.
    let stopped_at = *checkpoints(&tape).last().expect("a checkpoint");
    let second = run(&tape, 2, |_| {});
    assert_eq!(
        second,
        Some(Restart { checkpoint: stopped_at, applied: 0, next: stopped_at + 1, carried: None }),
        "the run after a stop"
    );
    cold.catch_up(&tape, None);
    holds_the_cold_fold(&tape, &cold, "the run after a stop");

    // After the crash, the next run starts at the checkpoint the crash left, inside the run, and
    // reads the tape from after it: the store past it went aside.
    let crash_checkpoint = *checkpoints(&crashed).last().expect("the crash left a checkpoint");
    // The applier wrote carried checkpoints every 100 receipts, the newest kept.
    let carried: Vec<String> = fs::read_dir(store_dir(&crashed, &forms()))
        .expect("the crashed store")
        .map(|entry| entry.expect("entry").file_name().into_string().expect("a name"))
        .filter(|name| name.split_once('_').is_some_and(|(kind, _)| kind == "carried"))
        .collect();
    assert_eq!(carried.len(), 1, "the crash left {carried:?} carried checkpoints, not the newest alone");
    let third = run(&crashed, 3, |_| {});
    let restart = third.expect("the run after a crash restarts from the store");
    assert_eq!(restart.checkpoint, crash_checkpoint, "the run after a crash");
    let (snapshot, chains) = at_crash;
    let mut crash_cold = Cold::resumed(&crashed, &snapshot, chains);
    crash_cold.catch_up(&crashed, None);
    holds_the_cold_fold(&crashed, &crash_cold, "the run after a crash");

    let _ = fs::remove_dir_all(&tape);
    let _ = fs::remove_dir_all(&crashed);
}

/// `capture verify` holds a tape's store to this binary's own fold of the tape. A store capture's
/// fold wrote and its checkpointer built from is that fold, chain and state. A store in the same
/// forms written by another fold of the tape (here the custody plane's, where the whole fold's
/// store goes: what a release that changed the fold and not its forms would find) is told apart
/// by the chain the tape folds to.
#[test]
fn a_store_is_held_to_this_binarys_fold_of_the_tape_and_another_folds_is_told_apart() {
    let tape = scratch("verified");
    seeded(&tape);
    assert_eq!(run(&tape, 1, |_| {}), None);
    assert!(!checkpointer(&tape, NonZeroU64::MIN).is_empty(), "no checkpoint built after the stop");
    let found = capture::verify_store(&tape, None, None).expect("verify the fold's own store");
    assert!(found.holds() && found.through == last_receipt(&tape) + 1, "{found:?}");

    let other = scratch("another-fold");
    seeded(&other);
    let mut store = Store::open_dir(&store_dir(&other, &forms()), u64::MAX).expect("the store");
    let mut reader = TapeReader::open(&other).expect("open the tape");
    let mut publisher =
        Publisher::new(Fold::custody_with_blob_store(reader.blob_store()).for_plane(Plane::Custody));
    let mut last = None;
    while let Some(env) = reader.read_next().expect("read the tape") {
        if let Some(published) = publisher.take(&env).expect("fold") {
            let count = Counted::of(publisher.fold().count(), &published.step.receipt);
            store.append(&published, count).expect("store the step");
            last = Some(published.chain);
        }
    }
    let chain = last.expect("the custody plane folds some of the recording");
    store
        .checkpoint(&chain, &publisher.snapshot().expect("the fold holds its session"))
        .expect("a checkpoint");
    store.flush().expect("flush");
    drop(store);
    let found = capture::verify_store(&other, None, None).expect("verify another fold's store");
    assert!(!found.holds() && found.cold_chain != found.stored_chain, "{found:?}");

    fs::remove_dir_all(tape).expect("cleanup");
    fs::remove_dir_all(other).expect("cleanup");
}

/// `capture checkpoint --plane` builds the checkpoints of the store one plane's fold keeps, in
/// the forms of the binary that runs it, as the catalog service's timer runs it beside the
/// service: the catalog plane's store, written under those forms' identity with a
/// carried checkpoint at the tape's last receipt, gets its checkpoint there, the publisher's own
/// snapshot byte for byte, and the build's own store gets none. A plane with no store, and a name
/// that is no plane, are refused by name.
#[test]
fn the_checkpointer_builds_a_planes_checkpoints_under_its_own_build() {
    let tape = scratch("plane");
    seeded(&tape);
    let binary = PathBuf::from(env!("CARGO_BIN_EXE_capture"));
    let build = intake::ops::identity();
    let catalog = plane_dir(&tape, &build, Plane::Catalog);
    let mut store = Store::open_dir(&catalog, u64::MAX).expect("the catalog plane's store");
    let mut reader = TapeReader::open(&tape).expect("open the tape");
    let mut publisher = Publisher::new(Fold::with_blob_store(reader.blob_store()));
    let mut last = None;
    while let Some(env) = reader.read_next().expect("read the tape") {
        let published = publisher.take(&env).expect("fold").expect("a whole fold steps on every receipt");
        let count = Counted::of(publisher.fold().count(), &published.step.receipt);
        store.append(&published, count).expect("store the step");
        last = Some((env.seq.0, published.chain));
    }
    let (cut, chain) = last.expect("a tape with receipts");
    let mut carried = Vec::new();
    publisher.fold().carried(&mut carried).expect("the fold holds its session");
    store.carry(&chain, &carried).expect("a carried checkpoint");
    store.flush().expect("flush");
    drop(store);

    let checkpoint = |plane: &str| {
        Command::new(&binary)
            .arg("checkpoint")
            .arg(&tape)
            .args(["--ops", "1", "--plane", plane])
            .output()
            .expect("run capture checkpoint")
    };
    let built = checkpoint("catalog");
    assert!(built.status.success(), "capture checkpoint --plane catalog: {}", String::from_utf8_lossy(&built.stderr));
    let file = fs::read(catalog.join(format!("checkpoint_{cut:020}.snap"))).expect("the catalog plane's checkpoint");
    let snapshot = publisher.snapshot().expect("the fold holds its session");
    assert!(
        file.len() > snapshot.len() && file[file.len() - snapshot.len()..] == snapshot[..],
        "the catalog plane's checkpoint is not the publisher's snapshot"
    );
    let own: Vec<String> = fs::read_dir(store_dir(&tape, &build))
        .expect("the build's store")
        .map(|entry| entry.expect("entry").file_name().into_string().expect("a name"))
        .collect();
    assert_eq!(own, vec!["catalog".to_owned()], "the build's own store holds more than the catalog plane's");

    let custody = plane_dir(&tape, &build, Plane::Custody).display().to_string();
    for (plane, refusal) in [
        ("custody", format!("capture checkpoint: {custody}: reading the store: {custody} states no forms\n")),
        ("catlog", "capture checkpoint: --plane \"catlog\" is none of custody, market and catalog\n".to_owned()),
    ] {
        let refused = checkpoint(plane);
        assert!(!refused.status.success(), "capture checkpoint --plane {plane} was not refused");
        assert_eq!(String::from_utf8_lossy(&refused.stderr), refusal, "capture checkpoint --plane {plane}");
    }
    let _ = fs::remove_dir_all(&tape);
}
