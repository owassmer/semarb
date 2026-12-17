//! The ops store on a recorded tape: a publisher restarted from a checkpoint and the stored
//! receipts after it publishes what one that never stopped publishes, at every later step, and
//! holds the same whole state (view, count, history compiler) when both reach the same receipt.
//! The store reopened where the restarted publisher stands and continued by it is the store of a
//! publisher that never stopped, and so is a store reopened after a crash tore its last record.
//!
//! The tape is the start of the Ashburn operating tape's first two runs (`tests/common`): the
//! first run, ending as a crash ends it, then the second, then a third run's `Began`, as a
//! recorder restarting writes it. A straight fold writes stores as it goes, each a different stop:
//! a stop at the end of the first run (the store holds the tape through it, as after every stop),
//! a crash inside the second run with checkpoints only in the first, a crash inside the second run
//! after a checkpoint within it, and a crash at the second run's last receipt with the fold level
//! with the tape, its checkpoints built from the store alone by the checkpointer ([`advance`]) as
//! capture's are, while the store is being written, each the publisher's own snapshot byte for
//! byte. An archive's store keeps every checkpoint, and a shard started at any of them
//! ([`resume_at`]) reads the straight fold's steps on from there. Each test folds the tape for the
//! stores it reads, so they run side by side.
use crate::common;

use std::collections::BTreeMap;
use std::fs;
use std::num::NonZeroU64;
use std::path::{Path, PathBuf};

use intake::bus::{Followed, Follower, Publisher, Replica, Step, Stopped};
use intake::ops::{advance, begins_run, gaps, open_at, plane_dir, restore, restore_dir, resume_at, store_dir, Counted, Gap, Keep, LedgerReader, RestoreError, Steps, StepsError, Store};
use codec::Plane;
use intake::Fold;
use tape::record::{Envelope, Record};
use tape::retention::StorageClass;
use tape::store::{TapeConfig, TapeReader, TapeWriter};

use common::FIRST_RUN;

/// The build these stores are keyed by: any fixed value, since one build writes and reads them.
const BUILD: [u8; 32] = [7; 32];

/// The recorded receipts, then the next run's `Began`. A restart from a store resets what a run
/// keeps for its connections there, as every run's start does.
fn records() -> Vec<Envelope> {
    let mut records = common::records();
    let last = records[records.len() - 1].clone();
    records.push(Envelope {
        seq: tape::record::Seq(last.seq.0 + 1),
        stamp: last.stamp,
        record: Record::Began {
            run_id: 99,
            monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: BUILD,
        },
    });
    records
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("semarb-ops-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("scratch");
    dir
}

/// A restart from the store under `tape`, and the records it does not cover folded after it.
struct Restarted {
    checkpoint: u64,
    applied: u64,
    /// The carried checkpoint the restart took the fold's carried state from.
    carried: Option<u64>,
    /// One past the last receipt the restarted publisher holds before it folds the tape.
    taken: u64,
    /// The first position whose chain differs from the straight fold's.
    divergence: Option<usize>,
    /// The restarted publisher's snapshot at the end.
    end: Vec<u8>,
    /// What it published after the restart, with its count after each, to store.
    published: Vec<(intake::bus::Published, Counted)>,
}

fn restart(records: &[Envelope], chains: &[[u8; 32]], tape: &Path) -> Restarted {
    let tape_next = records[records.len() - 1].seq.0 + 1;
    let begins_run = |cut: u64| -> std::io::Result<bool> {
        Ok(records
            .iter()
            .find(|env| env.seq.0 >= cut)
            .is_some_and(|env| matches!(env.record, Record::Began { .. })))
    };
    let restored = restore(tape, &BUILD, None, tape_next, begins_run)
        .expect("the store restarts a publisher")
        .expect("the store has a checkpoint");
    let next = match records.iter().position(|env| env.seq.0 >= restored.next) {
        Some(position) => position,
        None => records.len(),
    };
    let mut publisher = restored.publisher;
    let mut divergence = None;
    let mut published = Vec::new();
    for (position, env) in records.iter().enumerate().skip(next) {
        let step = publisher.take(env).expect("fold and publish").expect("a whole fold steps on every receipt");
        if divergence.is_none() && step.chain != chains[position] {
            divergence = Some(position);
        }
        published.push(((*step).clone(), Counted::of(publisher.fold().count(), &step.step.receipt)));
    }
    Restarted {
        checkpoint: restored.checkpoint,
        applied: restored.applied,
        carried: restored.carried,
        taken: restored.next,
        divergence,
        end: publisher.snapshot().expect("the fold holds its session"),
        published,
    }
}

/// Every step the store of `tape` holds, in order, read back through [`Steps`]: it must be read to
/// its end.
fn stored_steps(tape: &Path) -> Vec<(Step, [u8; 32])> {
    let mut steps = Steps::open_store(&store_dir(tape, &BUILD)).expect("open the store's steps");
    let mut read = Vec::new();
    while let Some(published) = steps.next_step().expect("read a step") {
        read.push((published.step, published.chain));
    }
    assert_eq!(steps.ended(), None, "the steps of {} stopped early", tape.display());
    read
}

/// The store of `tape` holds the straight fold's steps and chains, every one, in order.
fn holds_the_straight_fold(tape: &Path, published: &[Step], chains: &[[u8; 32]], name: &str) {
    let stored = stored_steps(tape);
    assert_eq!(stored.len(), published.len(), "{name}: the store holds {} steps", stored.len());
    for (position, (step, chain)) in stored.iter().enumerate() {
        assert!(*step == published[position], "{name}: the stored step at {position} is not the published one");
        assert_eq!(*chain, chains[position], "{name}: the stored chain at {position}");
    }
}

/// A store a straight fold writes: under `tape`, through position `last`, with checkpoints at
/// `checkpoints`; `from_store` when its checkpoints are built as capture's are, from the store
/// alone by the checkpointer ([`advance`]) at a carried checkpoint taken there, while the store
/// is still being written; keeping what `keep` says.
struct Stop {
    tape: PathBuf,
    last: usize,
    checkpoints: Vec<usize>,
    /// Where the store takes a carried checkpoint ([`Store::carry`]).
    carries: Vec<usize>,
    from_store: bool,
    keep: Keep,
}

/// What a straight fold of the tape published: each step, its chain and the fold's count after
/// it, the publisher's snapshot and the fold's carried state at each receipt any store takes a
/// checkpoint of either kind at, and its snapshot at the end.
struct Straight {
    steps: Vec<Step>,
    chains: Vec<[u8; 32]>,
    counts: Vec<Counted>,
    at: BTreeMap<usize, Vec<u8>>,
    carried: BTreeMap<usize, Vec<u8>>,
    end: Vec<u8>,
}

/// Fold `records` straight from the first, writing each of `stops`' stores as it goes.
fn straight(records: &[Envelope], stops: &[Stop]) -> Straight {
    let mut stores: Vec<Store> = stops
        .iter()
        .map(|stop| {
            let mut store = Store::open(&stop.tape, &BUILD).expect("store");
            store.keep(stop.keep);
            store
        })
        .collect();
    let mut at = BTreeMap::new();
    let mut carried_at = BTreeMap::new();
    let mut publisher = Publisher::new(Fold::new());
    let total = records.len();
    let (mut steps, mut chains, mut counts) = (Vec::with_capacity(total), Vec::with_capacity(total), Vec::with_capacity(total));
    for (position, env) in records.iter().enumerate() {
        let published = publisher.take(env).expect("fold and publish").expect("a whole fold steps on every receipt");
        let count = Counted::of(publisher.fold().count(), &published.step.receipt);
        if stops.iter().any(|stop| stop.carries.contains(&position) || stop.checkpoints.contains(&position)) {
            at.insert(position, publisher.snapshot().expect("the fold holds its session"));
            let mut carried = Vec::new();
            publisher.fold().carried(&mut carried).expect("the fold holds its session");
            carried_at.insert(position, carried);
        }
        for (store, stop) in stores.iter_mut().zip(stops) {
            if position > stop.last {
                continue;
            }
            store.append(&published, count.clone()).expect("store the step");
            let built = stop.from_store && stop.checkpoints.contains(&position);
            if stop.carries.contains(&position) || built {
                store.carry(&published.chain, &carried_at[&position]).expect("a carried checkpoint");
            }
            if !stop.checkpoints.contains(&position) {
                continue;
            }
            let own = &at[&position];
            if built {
                // Built from the store alone while it is written, it is the publisher's own
                // snapshot, byte for byte.
                let dir = store_dir(&stop.tape, &BUILD);
                let written = advance(&dir, None, NonZeroU64::MIN, stop.keep, &mut |_| {}).expect("the checkpointer builds a checkpoint");
                assert_eq!(written.last().map(|built| built.cut), Some(env.seq.0), "the checkpointer built elsewhere than at {position}");
                let file = fs::read(dir.join(format!("checkpoint_{:020}.snap", env.seq.0))).expect("the checkpoint is in the store");
                assert!(
                    file.len() > own.len() && file[file.len() - own.len()..] == own[..],
                    "the checkpoint built from the store at {position} is not the publisher's snapshot"
                );
            } else {
                store.checkpoint(&published.chain, own).expect("checkpoint");
            }
        }
        steps.push(published.step.clone());
        chains.push(published.chain);
        counts.push(count);
    }
    for store in &mut stores {
        store.flush().expect("flush");
    }
    Straight { steps, chains, counts, at, carried: carried_at, end: publisher.snapshot().expect("the fold holds its session") }
}

/// Restart from `stop`'s store and fold what it does not cover: the restart begins at the
/// checkpoint at `checkpoint_at`, applies stored receipts after it exactly when `applies_records`,
/// takes the fold's carried state from the carried checkpoint at `carried_at` where one is named
/// (having applied the stored receipts through it, and decoding the tape only after it),
/// publishes the straight chain and ends in the straight state. Then the store reopened where
/// the restarted publisher stands, and continued by it, is the straight fold's store.
fn restarts_into_the_straight_fold(records: &[Envelope], straight: &Straight, stop: &Stop, checkpoint_at: usize, applies_records: bool, carried_at: Option<usize>, name: &str) {
    let restarted = restart(records, &straight.chains, &stop.tape);
    assert_eq!(restarted.checkpoint, records[checkpoint_at].seq.0, "{name}: restarted from another checkpoint");
    assert_eq!(restarted.applied > 0, applies_records, "{name}: applied {} stored receipts", restarted.applied);
    let carried = carried_at.map(|position| records[position].seq.0);
    assert_eq!(restarted.carried, carried, "{name}: the carried checkpoint the restart took");
    if let Some(carried) = carried {
        assert_eq!(restarted.taken, carried + 1, "{name}: the restart decodes the tape from elsewhere than after its carried checkpoint");
    }
    assert_eq!(restarted.divergence, None, "{name}: the restarted chain differs");
    assert!(restarted.end == straight.end, "{name}: the restarted publisher's state at the end differs");
    let mut store = Store::open_at(&stop.tape, &BUILD, restarted.taken).expect("reopen the store");
    assert_eq!(store.next(), restarted.taken, "{name}: the reopened store ends elsewhere");
    for (published, count) in restarted.published {
        store.append(&published, count).expect("continue the store");
    }
    store.flush().expect("flush");
    drop(store);
    holds_the_straight_fold(&stop.tape, &straight.steps, &straight.chains, name);
}

#[test]
fn a_store_stopped_in_the_first_run_restarts_into_the_straight_fold() {
    let records = records();
    let stops = [
        // A stop at the first run's end: the tape goes on with the second run.
        Stop { tape: scratch("stopped"), last: FIRST_RUN - 1, checkpoints: vec![500, 1_200], carries: vec![], from_store: false, keep: Keep::Newest },
        // A crash inside the second run, checkpointed only in the first: the second run is decoded
        // again from its start, so the store is cut inside a segment.
        Stop { tape: scratch("crashed"), last: FIRST_RUN + 300, checkpoints: vec![500, 1_200], carries: vec![], from_store: false, keep: Keep::Newest },
    ];
    let folded = straight(&records, &stops);
    restarts_into_the_straight_fold(&records, &folded, &stops[0], 1_200, true, None, "a stop at the first run's end");
    restarts_into_the_straight_fold(&records, &folded, &stops[1], 1_200, true, None, "a crash in the second run, checkpointed only in the first");
    assert!(
        store_dir(&stops[1].tape, &BUILD).join("superseded").is_dir(),
        "the crashed store was cut without setting anything aside"
    );
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

#[test]
fn a_store_stopped_in_the_second_run_restarts_into_the_straight_fold() {
    let records = records();
    let total = records.len();
    let stops = [
        // A crash inside the second run after a checkpoint within it: decoded from the checkpoint.
        Stop { tape: scratch("crashed-after"), last: FIRST_RUN + 300, checkpoints: vec![500, FIRST_RUN + 100], carries: vec![], from_store: false, keep: Keep::Newest },
        // A crash at the second run's last receipt with the fold level with the tape, its
        // checkpoints built from the store as capture's are, the first from the empty state.
        Stop { tape: scratch("follower"), last: total - 2, checkpoints: vec![500, FIRST_RUN + 50], carries: vec![], from_store: true, keep: Keep::Newest },
    ];
    let folded = straight(&records, &stops);
    // Only the newest checkpoint is kept.
    let kept: Vec<String> = fs::read_dir(store_dir(&stops[1].tape, &BUILD))
        .expect("store dir")
        .map(|entry| entry.expect("entry").file_name().into_string().expect("a name"))
        .filter(|name| name.split_once('_').is_some_and(|(kind, _)| kind == "checkpoint"))
        .collect();
    assert_eq!(kept, vec![format!("checkpoint_{:020}.snap", records[FIRST_RUN + 50].seq.0)]);
    restarts_into_the_straight_fold(&records, &folded, &stops[0], FIRST_RUN + 100, false, None, "a crash in the second run after a checkpoint within it");
    restarts_into_the_straight_fold(&records, &folded, &stops[1], FIRST_RUN + 50, true, None, "a crash with the fold level, checkpointed from the store");
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

/// The carried checkpoints in the store of `tape`.
fn carried_files(tape: &Path) -> Vec<String> {
    let mut found: Vec<String> = fs::read_dir(store_dir(tape, &BUILD))
        .expect("store dir")
        .map(|entry| entry.expect("entry").file_name().into_string().expect("a name"))
        .filter(|name| name.split_once('_').is_some_and(|(kind, _)| kind == "carried"))
        .collect();
    found.sort();
    found
}

#[test]
fn a_store_crashed_inside_a_run_restarts_from_its_carried_checkpoint() {
    let records = records();
    let stops = [
        // A crash inside the second run, with a full checkpoint and two carried ones after it
        // within the run: the records stored through the newer carried checkpoint are applied,
        // and only the tape after it is decoded.
        Stop {
            tape: scratch("carried"),
            last: FIRST_RUN + 300,
            checkpoints: vec![500, FIRST_RUN + 100],
            carries: vec![FIRST_RUN + 150, FIRST_RUN + 200],
            from_store: false,
            keep: Keep::Newest,
        },
        // The same store cut back before its carried checkpoint, as a restart standing there
        // cuts it: the carried checkpoint goes aside with the records after the cut.
        Stop { tape: scratch("carried-cut"), last: FIRST_RUN + 300, checkpoints: vec![500, FIRST_RUN + 100], carries: vec![FIRST_RUN + 200], from_store: false, keep: Keep::Newest },
        // A carried checkpoint that does not name its record's chain.
        Stop { tape: scratch("carried-wrong"), last: FIRST_RUN + 300, checkpoints: vec![500, FIRST_RUN + 100], carries: vec![FIRST_RUN + 200], from_store: false, keep: Keep::Newest },
    ];
    let folded = straight(&records, &stops);
    let newest = format!("carried_{:020}.state", records[FIRST_RUN + 200].seq.0);
    assert_eq!(carried_files(&stops[0].tape), vec![newest.clone()], "only the newest carried checkpoint is kept");
    restarts_into_the_straight_fold(&records, &folded, &stops[0], FIRST_RUN + 100, true, Some(FIRST_RUN + 200), "a crash inside a run after a carried checkpoint");

    drop(Store::open_at(&stops[1].tape, &BUILD, records[FIRST_RUN + 150].seq.0).expect("cut the store back"));
    assert!(carried_files(&stops[1].tape).is_empty(), "the carried checkpoint past the cut was kept");
    restarts_into_the_straight_fold(&records, &folded, &stops[1], FIRST_RUN + 100, false, None, "a store cut back before its carried checkpoint");

    // One byte of the publisher's chain the carried checkpoint names, changed: the restart
    // refuses it, naming the file, rather than take a carried state for another record.
    let path = store_dir(&stops[2].tape, &BUILD).join(&newest);
    let mut bytes = fs::read(&path).expect("the carried checkpoint");
    let cut = records[FIRST_RUN + 200].seq.0;
    let mut header = Vec::new();
    view::encoding::Encoded::encode(&cut, &mut header);
    view::encoding::Encoded::encode(&(cut + 1), &mut header);
    let chain = &folded.chains[FIRST_RUN + 200];
    assert_eq!(&bytes[header.len()..header.len() + chain.len()], chain);
    bytes[header.len()] ^= 0x01;
    fs::write(&path, &bytes).expect("rewrite the carried checkpoint");
    let tape_next = records[records.len() - 1].seq.0 + 1;
    let begins_run = |at: u64| -> std::io::Result<bool> {
        Ok(records
            .iter()
            .find(|env| env.seq.0 >= at)
            .is_some_and(|env| matches!(env.record, Record::Began { .. })))
    };
    let refused = match restore(&stops[2].tape, &BUILD, None, tape_next, begins_run) {
        Ok(_) => None,
        Err(err) => Some(err.to_string()),
    };
    let named = path.display().to_string();
    assert!(
        refused.as_deref().is_some_and(|why| why.split_whitespace().any(|word| word == named)),
        "a carried checkpoint naming another chain was taken: {refused:?}"
    );
    // The checkpointer refuses it as well, naming the file, and builds no checkpoint there.
    let dir = store_dir(&stops[2].tape, &BUILD);
    let built = match advance(&dir, None, NonZeroU64::MIN, Keep::Newest, &mut |_| {}) {
        Ok(written) => panic!("a checkpoint was built at a carried checkpoint naming another chain: {written:?}"),
        Err(err) => err.to_string(),
    };
    assert!(built.split_whitespace().any(|word| word == named), "the checkpointer's refusal names another file: {built}");
    assert!(
        !dir.join(format!("checkpoint_{:020}.snap", records[FIRST_RUN + 200].seq.0)).exists(),
        "a checkpoint was left at the refused carried checkpoint"
    );
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

#[test]
fn a_torn_store_is_repaired_and_one_in_other_forms_or_corrupted_is_refused() {
    let records = records();
    let total = records.len();
    let stops = [Stop { tape: scratch("whole"), last: total - 1, checkpoints: vec![500], carries: vec![], from_store: false, keep: Keep::Newest }];
    let folded = straight(&records, &stops);
    let tape = &stops[0].tape;
    let dir = store_dir(tape, &BUILD);
    let ledger_segments = || -> Vec<PathBuf> {
        let mut found: Vec<PathBuf> = fs::read_dir(&dir)
            .expect("store dir")
            .map(|entry| entry.expect("entry").path())
            .filter(|path| {
                path.file_name()
                    .and_then(|f| f.to_str())
                    .and_then(|f| f.split_once('_'))
                    .is_some_and(|(stream, _)| stream == "ledger")
            })
            .collect();
        found.sort();
        found
    };

    // The tape's steps, read from the store of the two in forms this build reads: the other,
    // written by a build whose Op had a variant this one lacks, is passed over and says why.
    let other_build = store_dir(tape, &[8; 32]);
    fs::create_dir_all(&other_build).expect("another build's store");
    for entry in fs::read_dir(&dir).expect("store dir") {
        let path = entry.expect("entry").path();
        if path.is_file() {
            fs::copy(&path, other_build.join(path.file_name().expect("a name"))).expect("copy");
        }
    }
    let mut other = intake::ops::forms();
    if let Some(view::encoding::Stated::Choice { variants }) = other.named.get_mut(std::any::type_name::<view::Op>()) {
        variants.insert(250, ("Unknown".to_owned(), Vec::new()));
    }
    let mut bytes = Vec::new();
    view::encoding::Encoded::encode(&other, &mut bytes);
    fs::write(other_build.join("forms"), &bytes).expect("write other forms");
    let found = Steps::open(tape).expect("open the tape's steps");
    let passed = found.passed;
    let mut steps = found.steps.expect("a store this build reads");
    assert_eq!(steps.dir(), dir.as_path());
    assert!(
        passed.len() == 1
            && passed[0].0 == other_build
            && passed[0].1.split_whitespace().any(|word| word == "250"),
        "the store in other forms was not passed over by name: {passed:?}"
    );
    let mut read = 0usize;
    while let Some(published) = steps.next_step().expect("read a step") {
        assert!(published.step == folded.steps[read] && published.chain == folded.chains[read], "the step read at {read}");
        read += 1;
    }
    assert!(read == total && steps.ended().is_none(), "read {read} of {total} steps: {:?}", steps.ended());
    fs::remove_dir_all(&other_build).expect("remove the other store");

    // A crash that tears the store's last record: the store reopens at its last whole record,
    // and a publisher continuing from there leaves the straight fold's store.
    let last_segment = ledger_segments().pop().expect("a ledger segment");
    let bytes = fs::read(&last_segment).expect("segment");
    fs::write(&last_segment, &bytes[..bytes.len() * 2 / 3]).expect("tear the segment");
    let mut store = Store::open(tape, &BUILD).expect("reopen a torn store");
    let torn_at = store.next();
    let position = records
        .iter()
        .position(|env| env.seq.0 == torn_at)
        .expect("the torn store ends at a record");
    for ((step, chain), count) in folded.steps.iter().zip(&folded.chains).zip(&folded.counts).skip(position) {
        let published = intake::bus::Published { step: step.clone(), chain: *chain };
        store.append(&published, count.clone()).expect("continue the repaired store");
    }
    store.flush().expect("flush");
    drop(store);
    holds_the_straight_fold(tape, &folded.steps, &folded.chains, "the store repaired after a torn record");

    // A store written in forms this build does not read is refused, with the type named: here
    // a build whose Op had a variant this one lacks.
    let stated = intake::ops::stored_forms(&dir).expect("read the forms").expect("the store states its forms");
    assert!(stated == intake::ops::forms(), "the store's forms are not this build's");
    let op = std::any::type_name::<view::Op>();
    let mut other = stated.clone();
    if let Some(view::encoding::Stated::Choice { variants }) = other.named.get_mut(op) {
        variants.insert(250, ("Unknown".to_owned(), Vec::new()));
    }
    let mut bytes = Vec::new();
    view::encoding::Encoded::encode(&other, &mut bytes);
    fs::write(dir.join("forms"), &bytes).expect("write other forms");
    let refused = match LedgerReader::open(&dir) {
        Ok(_) => None,
        Err(err) => Some(err.to_string()),
    };
    assert!(
        refused.as_deref().is_some_and(|why| why.split_whitespace().any(|word| word == "250")),
        "a store in forms this build does not read was opened: {refused:?}"
    );
    let mut bytes = Vec::new();
    view::encoding::Encoded::encode(&stated, &mut bytes);
    fs::write(dir.join("forms"), &bytes).expect("restore the forms");

    // A store written by a build whose state had a field this one lacks in a type only the
    // checkpoints' snapshots hold (here codec's Readers, as 0436Z's store had before Readers
    // gained its relays): a reader of the steps reads it, and a restart, which reads the
    // checkpoints, refuses it with the type named.
    let readers = stated
        .named
        .keys()
        .find(|name| name.rsplit_once("::").is_some_and(|(_, last)| last == "Readers"))
        .expect("the store's forms state codec's Readers")
        .clone();
    assert!(
        !intake::ops::stream_forms().named.contains_key(&readers),
        "{readers} is within the stream records' forms, so this control is not of a snapshot-only type"
    );
    let mut gained = stated.clone();
    match gained.named.get_mut(&readers) {
        Some(view::encoding::Stated::Record { fields }) => fields.push(("retired".to_owned(), "u64".to_owned())),
        other => panic!("{readers} is not stated as a record: {other:?}"),
    }
    let mut bytes = Vec::new();
    view::encoding::Encoded::encode(&gained, &mut bytes);
    fs::write(dir.join("forms"), &bytes).expect("write the forms of a build whose state differs");
    LedgerReader::open(&dir).expect("a reader of the steps reads a store whose snapshots' forms differ");
    let found = Steps::open(tape).expect("open the tape's steps");
    assert!(
        found.steps.as_ref().is_some_and(|steps| steps.dir() == dir.as_path()) && found.passed.is_empty(),
        "the store was passed over for its snapshots' forms: {:?}",
        found.passed
    );
    let tape_next = records[total - 1].seq.0 + 1;
    let refused = match restore(tape, &BUILD, None, tape_next, |_| Ok(false)) {
        Ok(_) => None,
        Err(err) => Some(err.to_string()),
    };
    assert!(
        refused.as_deref().is_some_and(|why| why.split_whitespace().any(|word| word == readers)),
        "a restart read checkpoints in forms this build does not read: {refused:?}"
    );
    let mut bytes = Vec::new();
    view::encoding::Encoded::encode(&stated, &mut bytes);
    fs::write(dir.join("forms"), &bytes).expect("restore the forms");

    // A byte changed in a ledger segment stops the reader there, and says why.
    let segment = ledger_segments().into_iter().next().expect("a ledger segment");
    let mut bytes = fs::read(&segment).expect("segment");
    let middle = bytes.len() / 2;
    bytes[middle] ^= 0x40;
    fs::write(&segment, &bytes).expect("rewrite");
    let mut corrupted = LedgerReader::open(&dir).expect("ledger");
    let mut read = 0usize;
    let stopped_early = loop {
        match corrupted.next_entry() {
            Ok(Some(_)) => read += 1,
            Ok(None) => break corrupted.ended().is_some(),
            Err(_) => break true,
        }
    };
    assert!(stopped_early && read < total, "a corrupted segment was read through ({read} records)");
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

#[test]
fn a_store_kept_through_a_runs_books_restarts_into_the_straight_fold() {
    // The first 9,000 receipts of the excerpt of tape-20261214T0037Z (`tests/common`): the run ends
    // where a crash ends it, with its books live (about 1,950 by then).
    let mut records = common::excerpt();
    records.truncate(9_000);
    let stops = [Stop { tape: scratch("books"), last: 7_000, checkpoints: vec![3_000, 5_000], carries: vec![], from_store: true, keep: Keep::Newest }];
    let folded = straight(&records, &stops);
    let end = Publisher::resume(&folded.end, None).expect("the straight state reads back");
    let books = end.folded().market.book_count();
    assert!(books > 1_000, "the run ends with too few books to say much: {books}");
    restarts_into_the_straight_fold(&records, &folded, &stops[0], 5_000, false, None, "a crash inside a run with books, after a checkpoint within it");
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

#[test]
fn an_archive_store_keeps_every_checkpoint_and_a_shard_resumes_at_any() {
    use view::encoding::Encoded;

    let records = records();
    let total = records.len();
    // An archive's store: every receipt stored, a carried checkpoint every 300 receipts, every one
    // kept, and no full checkpoint written by the fold.
    let carries: Vec<usize> = (1..=6).map(|k| k * 300).collect();
    let stops = [Stop { tape: scratch("archive"), last: total - 1, checkpoints: vec![], carries: carries.clone(), from_store: false, keep: Keep::Every }];
    let folded = straight(&records, &stops);
    let dir = store_dir(&stops[0].tape, &BUILD);
    assert_eq!(carried_files(&stops[0].tape).len(), carries.len(), "an archive's store keeps every carried checkpoint");

    // The checkpointer builds one at each carried checkpoint 500 receipts or more past the one
    // before it, each the publisher's own snapshot there, byte for byte.
    let every = NonZeroU64::new(500).expect("nonzero");
    let mut due = Vec::new();
    let mut last: Option<u64> = None;
    for &position in &carries {
        let cut = records[position].seq.0;
        let far = match last {
            Some(last) => cut - last >= every.get(),
            None => cut + 1 >= every.get(),
        };
        if far {
            due.push(position);
            last = Some(cut);
        }
    }
    assert!(due.len() >= 3, "the control builds too few checkpoints to say much: {due:?}");
    let written = advance(&dir, None, every, Keep::Every, &mut |_| {}).expect("the checkpointer builds the archive's checkpoints");
    let cuts: Vec<u64> = written.iter().map(|built| built.cut).collect();
    assert_eq!(cuts, due.iter().map(|&position| records[position].seq.0).collect::<Vec<_>>(), "the checkpoints built");
    for &position in &due {
        let file = fs::read(dir.join(format!("checkpoint_{:020}.snap", records[position].seq.0))).expect("the checkpoint is in the store");
        let own = &folded.at[&position];
        assert!(
            file.len() > own.len() && file[file.len() - own.len()..] == own[..],
            "the archive's checkpoint at {position} is not the publisher's snapshot"
        );
    }
    // A checkpointer stopped while writing left its unfinished file aside: the next removes it,
    // and finds nothing more due.
    let stale = dir.join("writing").join(format!("checkpoint_{:020}.snap", records[total - 1].seq.0));
    fs::create_dir_all(dir.join("writing")).expect("the store's writing directory");
    fs::write(&stale, b"a checkpoint cut off").expect("leave an unfinished checkpoint");
    let again = advance(&dir, None, every, Keep::Every, &mut |_| {}).expect("the checkpointer runs again");
    assert!(again.is_empty(), "a checkpoint was due again: {again:?}");
    assert!(!stale.exists(), "the unfinished checkpoint was left in the store");

    // A shard asked to start between two checkpoints resumes at the one before, and reads the
    // straight fold's steps from there to the store's end, into the straight fold's state.
    let middle = due[1];
    let resumed = resume_at(&dir, None, records[middle + 10].seq.0)
        .expect("resume a shard")
        .expect("a checkpoint at or before the shard's start");
    assert_eq!(resumed.cut, records[middle].seq.0, "the shard resumed at another checkpoint");
    let mut replica = Replica::of(resumed.publisher.folded().clone(), None, resumed.cut + 1);
    let mut steps = resumed.steps;
    let mut position = middle + 1;
    while let Some(published) = steps.next_step().expect("read a step") {
        assert!(
            published.step == folded.steps[position] && published.chain == folded.chains[position],
            "the shard's step at {position} is not the straight fold's"
        );
        replica.apply(&published.step).expect("the shard applies the step");
        position += 1;
    }
    assert!(position == total && steps.ended().is_none(), "the shard read to {position} of {total}: {:?}", steps.ended());
    let end = Publisher::resume(&folded.end, None).expect("the straight state reads back");
    let (mut ours, mut theirs) = (Vec::new(), Vec::new());
    replica.view().encode(&mut ours);
    replica.market().encode(&mut ours);
    end.folded().view.encode(&mut theirs);
    end.folded().market.encode(&mut theirs);
    assert!(ours == theirs, "the shard's state at the end is not the straight fold's");
    let before = resume_at(&dir, None, records[due[0]].seq.0 - 1).expect("resume before any checkpoint");
    assert!(before.is_none(), "a shard resumed before the store's first checkpoint");
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

#[test]
fn the_checkpointer_goes_on_while_the_store_is_written_ahead_of_it() {
    let records = records();
    let (first, second) = (600, 1_400);
    // A store written through `first`, with a carried checkpoint there and none full.
    let stops = [Stop { tape: scratch("ahead"), last: first, checkpoints: vec![], carries: vec![first, second], from_store: false, keep: Keep::Newest }];
    let folded = straight(&records, &stops);
    let dir = store_dir(&stops[0].tape, &BUILD);
    let mut store = Store::open(&stops[0].tape, &BUILD).expect("reopen the store");
    assert_eq!(store.next(), records[first].seq.0 + 1, "the store ends elsewhere");

    // While the checkpoint at `first` is built, the store's writer goes on to a carried checkpoint
    // at `second`: the checkpointer goes on from the state it holds and builds that one too.
    let mut written_at = Vec::new();
    let written = advance(&dir, None, NonZeroU64::MIN, Keep::Newest, &mut |built| {
        written_at.push(built.cut);
        if written_at.len() == 1 {
            for position in first + 1..=second {
                let published = intake::bus::Published { step: folded.steps[position].clone(), chain: folded.chains[position] };
                store.append(&published, folded.counts[position].clone()).expect("the store's writer goes on");
            }
            store.carry(&folded.chains[second], &folded.carried[&second]).expect("a carried checkpoint");
        }
    })
    .expect("the checkpointer");
    let cuts: Vec<u64> = written.iter().map(|built| built.cut).collect();
    assert_eq!(cuts, vec![records[first].seq.0, records[second].seq.0], "the checkpoints built");
    assert_eq!(cuts, written_at, "each checkpoint was reported as it was written");
    assert_eq!(written[1].applied, u64::try_from(second - first).expect("a count"), "the second was not built on from the first");
    let kept: Vec<String> = fs::read_dir(&dir)
        .expect("store dir")
        .map(|entry| entry.expect("entry").file_name().into_string().expect("a name"))
        .filter(|name| name.split_once('_').is_some_and(|(kind, _)| kind == "checkpoint"))
        .collect();
    let name = format!("checkpoint_{:020}.snap", records[second].seq.0);
    assert_eq!(kept, vec![name.clone()], "only the newest checkpoint is kept");
    let file = fs::read(dir.join(&name)).expect("the second checkpoint");
    let own = &folded.at[&second];
    assert!(
        file.len() > own.len() && file[file.len() - own.len()..] == own[..],
        "the checkpoint built on from the first is not the publisher's snapshot"
    );
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

/// The segment files of one stream of the store `dir`, by name.
fn segment_names(dir: &Path, stream: &str) -> Vec<String> {
    let mut found: Vec<String> = fs::read_dir(dir)
        .expect("store dir")
        .map(|entry| entry.expect("entry").file_name().into_string().expect("a name"))
        .filter(|name| {
            let segment = name.split_once('_').and_then(|(kind, rest)| Some((kind, rest.rsplit_once('.')?.1)));
            segment.is_some_and(|(kind, extension)| kind == stream && extension == "zst")
        })
        .collect();
    found.sort();
    found
}

#[test]
fn a_rejoining_reader_keeps_both_streams_across_successive_checkpoint_rotations() {
    use intake::bus::Published;
    use intake::ops::ReadAnchor;

    let records = records();
    let stop = Stop {
        tape: scratch("rejoining"),
        last: 1_600,
        checkpoints: vec![500, 1_200],
        carries: vec![1_600, 1_700, 1_800],
        from_store: false,
        keep: Keep::Newest,
    };
    let folded = straight(&records, std::slice::from_ref(&stop));
    let dir = store_dir(&stop.tape, &BUILD);
    let ledger = segment_names(&dir, "ledger");
    let market = segment_names(&dir, "market");
    assert!(ledger.len() >= 3 && !market.is_empty());
    let hold = |position: usize| {
        ReadAnchor::hold(&dir, records[position].seq.0).expect("lock").expect("retained segment")
    };
    let check = |start: usize, end: usize| {
        let mut steps = Steps::open_from(&dir, records[start].seq.0, folded.chains[start - 1])
            .expect("same publisher");
        for i in start..=end {
            let published = steps.next_step().expect("step").expect("retained suffix");
            assert_eq!(published.chain, folded.chains[i]);
            assert!(published.step == folded.steps[i]);
        }
    };
    let rotate = |at: usize| {
        let built = advance(&dir, None, NonZeroU64::MIN, Keep::Newest, &mut |_| {}).expect("advance");
        assert_eq!(built.last().expect("new checkpoint").cut, records[at].seq.0);
    };

    let first = hold(501);
    rotate(1_600);
    assert_eq!(segment_names(&dir, "ledger"), ledger);
    assert_eq!(segment_names(&dir, "market"), market);
    check(501, 899);

    // The ring has moved again. Acquire the next anchor while the first
    // is still live, then let the checkpointer reclaim the earlier prefix.
    let second = hold(900);
    drop(first);
    let mut store = Store::open_at(&stop.tape, &BUILD, records[1_601].seq.0).expect("continue");
    let mut extend = |start: usize, last: usize| {
        for i in start..=last {
            let row = Published { step: folded.steps[i].clone(), chain: folded.chains[i] };
            store.append_owned(row, folded.counts[i].clone()).expect("append");
        }
        store.carry(&folded.chains[last], &folded.carried[&last]).expect("carry");
        rotate(last);
    };
    extend(1_601, 1_700);
    assert!(!segment_names(&dir, "ledger").contains(&ledger[0]));
    check(900, 1_700);
    let mut forged = folded.chains[899];
    forged[0] ^= 1;
    assert!(Steps::open_from(&dir, records[900].seq.0, forged).is_err());

    drop(second);
    extend(1_701, 1_800);
    assert!(Steps::open_from(&dir, records[900].seq.0, folded.chains[899]).is_err());
    let late = hold(900);
    drop(late);
    drop(store);
    fs::remove_dir_all(&stop.tape).expect("cleanup");
}

#[test]
fn a_live_store_keeps_only_what_a_restart_reads() {
    let records = records();
    let total = records.len();
    // Checkpoints the fold writes itself at 500 and 1,200 end the store's segments there, so it
    // holds three ledger segments. The market can skip an entire ledger segment.
    let stops = [Stop { tape: scratch("pruned"), last: total - 2, checkpoints: vec![500, 1_200], carries: vec![1_800], from_store: false, keep: Keep::Newest }];
    let folded = straight(&records, &stops);
    let tape = &stops[0].tape;
    let dir = store_dir(tape, &BUILD);
    let held = segment_names(&dir, "ledger");
    let market_before = segment_names(&dir, "market");
    assert!(held.len() >= 3, "the store holds {held:?}");

    // The checkpointer builds at 1,800 and removes the segments wholly before the one holding it.
    let written = advance(&dir, None, NonZeroU64::MIN, Keep::Newest, &mut |_| {}).expect("the checkpointer");
    assert_eq!(written.iter().map(|built| built.cut).collect::<Vec<_>>(), vec![records[1_800].seq.0]);
    let kept = segment_names(&dir, "ledger");
    assert_eq!(kept, held[held.len() - 1..].to_vec(), "the ledger segments kept");
    let market = segment_names(&dir, "market");
    // Restart verifies the chain at the last market record through the checkpoint
    // and reads every later segment, even when the first one starts after the cut.
    let checkpoint = format!("market_{:020}.zst", records[1_800].seq.0);
    let first = market_before.iter().rposition(|name| name <= &checkpoint).expect("a market segment before the checkpoint");
    assert_eq!(market, market_before[first..], "the market segments kept");

    // A reader of the store's start is refused, naming the pruning; one reading a tape's history
    // passes the store over, saying why.
    let refused = match LedgerReader::open(&dir) {
        Ok(_) => None,
        Err(err) => Some(err.to_string()),
    };
    assert!(
        refused.as_deref().is_some_and(|why| why.split_whitespace().any(|word| word == "pruned:")),
        "the start of a pruned store was read: {refused:?}"
    );
    let found = Steps::open(tape).expect("open the tape's steps");
    assert!(found.steps.is_none() && found.passed.len() == 1, "the pruned store was read as history: {:?}", found.passed);

    // A restart from it publishes the straight chain and ends in the straight state; the store
    // reopened where the restart stands keeps its records and goes on.
    let restarted = restart(&records, &folded.chains, tape);
    assert_eq!(restarted.checkpoint, records[1_800].seq.0, "restarted from another checkpoint");
    assert_eq!(restarted.divergence, None, "the restarted chain differs");
    assert!(restarted.end == folded.end, "the restarted state differs");
    let mut store = Store::open_at(tape, &BUILD, restarted.taken).expect("reopen the pruned store");
    assert_eq!(store.next(), restarted.taken, "the reopened store ends elsewhere");
    for (published, count) in restarted.published {
        store.append(&published, count).expect("continue the store");
    }
    store.flush().expect("flush");
    drop(store);
    let resumed = resume_at(&dir, None, u64::MAX).expect("resume").expect("the checkpoint");
    let mut steps = resumed.steps;
    let mut position = 1_801;
    while let Some(published) = steps.next_step().expect("read a step") {
        assert!(
            published.step == folded.steps[position] && published.chain == folded.chains[position],
            "the step at {position} is not the straight fold's"
        );
        position += 1;
    }
    assert!(position == total && steps.ended().is_none(), "read to {position} of {total}: {:?}", steps.ended());
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

#[test]
fn snapshots_and_all_steps_prunes_snapshots_while_keeping_every_segment_from_cut_zero() {
    let records = records();
    let total = records.len();
    // Three ledger segments (checkpoints at 500 and 1,200 end segments) plus a later carry at 1,800.
    let stops = [Stop {
        tape: scratch("keep-steps"),
        last: total - 2,
        checkpoints: vec![500, 1_200],
        carries: vec![1_800],
        from_store: false,
        keep: Keep::Every,
    }];
    let folded = straight(&records, &stops);
    let tape = &stops[0].tape;
    let dir = store_dir(tape, &BUILD);
    let held_ledger = segment_names(&dir, "ledger");
    let held_market = segment_names(&dir, "market");
    assert!(held_ledger.len() >= 3, "the store holds {held_ledger:?}");

    let keep = Keep::SnapshotsAndAllSteps(std::num::NonZeroU16::new(2).expect("non-zero"));
    let written = advance(&dir, None, NonZeroU64::MIN, keep, &mut |_| {}).expect("the checkpointer");
    assert_eq!(written.iter().map(|built| built.cut).collect::<Vec<_>>(), vec![records[1_800].seq.0]);

    // Snapshots prune cleanly to the newest 2 (1,200 and 1,800; 500 is removed).
    let mut snaps = Vec::new();
    for entry in fs::read_dir(&dir).expect("read store dir") {
        let name = entry.expect("dir entry").file_name().into_string().expect("utf8 filename");
        // classified(wire_fact): "checkpoint_" prefix length
        const SNAP_PREFIX_LEN: usize = 11;
        if name.len() > SNAP_PREFIX_LEN && &name.as_bytes()[..SNAP_PREFIX_LEN] == b"checkpoint_" {
            snaps.push(name);
        }
    }
    assert_eq!(snaps.len(), 2, "expected 2 kept snapshots, found {snaps:?}");

    // Zero stream segments are pruned and no `pruned` marker is written.
    assert!(!dir.join("pruned").exists(), "SnapshotsAndAllSteps must never write pruned");
    assert_eq!(segment_names(&dir, "ledger"), held_ledger, "every ledger segment from cut 0 survives");
    assert_eq!(segment_names(&dir, "market"), held_market, "every market segment from cut 0 survives");

    // Full history remains readable straight from receipt 0 with exact chain & step parity.
    let mut steps = Steps::open_store(&dir).expect("open store from cut 0");
    let mut position = 0usize;
    while let Some(published) = steps.next_step().expect("read step") {
        assert!(
            published.step == folded.steps[position] && published.chain == folded.chains[position],
            "step at {position} differs from straight fold"
        );
        position += 1;
    }
    assert!(
        position == total - 1 && steps.ended().is_none(),
        "read {position} of {}, ended={:?}",
        total - 1,
        steps.ended()
    );
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}

/// Each plane of the desk keeps a store of its own under its build's, and its checkpoints are built
/// from that store alone, as the whole fold's are: the custody plane's store stops at 500 with a
/// carried checkpoint there; the catalog plane's, which keeps every checkpoint, goes on to 1,200
/// with carried checkpoints at 600 and 1,200. The checkpointer builds each plane's from its own
/// store, each the publisher's own snapshot byte for byte, and each plane restarts from its own;
/// the build's own store holds neither.
#[test]
fn each_plane_keeps_a_store_of_its_own_and_its_checkpoints_are_built_from_it() {
    let records = records();
    let tape = scratch("planes");
    let (custody, catalog) = (plane_dir(&tape, &BUILD, Plane::Custody), plane_dir(&tape, &BUILD, Plane::Catalog));
    let mut stores = [
        Store::open_dir(&custody, u64::MAX).expect("the custody plane's store"),
        Store::open_dir(&catalog, u64::MAX).expect("the catalog plane's store"),
    ];
    stores[1].keep(Keep::Every);
    let (custody_last, catalog_carries) = (500, [600, 1_200]);
    let mut own = BTreeMap::new();
    let mut publisher = Publisher::new(Fold::new());
    for (position, env) in records.iter().enumerate().take(1_201) {
        let published = publisher.take(env).expect("fold and publish").expect("a whole fold steps on every receipt");
        let count = Counted::of(publisher.fold().count(), &published.step.receipt);
        let carries = [position == custody_last, catalog_carries.contains(&position)];
        let mut carried = Vec::new();
        if carries.contains(&true) {
            publisher.fold().carried(&mut carried).expect("the fold holds its session");
            own.insert(position, publisher.snapshot().expect("the fold holds its session"));
        }
        for (index, store) in stores.iter_mut().enumerate() {
            if index == 0 && position > custody_last {
                continue;
            }
            store.append(&published, count.clone()).expect("store the step");
            if carries[index] {
                store.carry(&published.chain, &carried).expect("a carried checkpoint");
            }
        }
    }
    for store in &mut stores {
        store.flush().expect("flush");
    }
    drop(stores);

    let built = |dir: &Path, keep: Keep| -> Vec<u64> {
        advance(dir, None, NonZeroU64::MIN, keep, &mut |_| {})
            .expect("the checkpointer builds from the plane's store")
            .iter()
            .map(|advanced| advanced.cut)
            .collect()
    };
    assert_eq!(built(&custody, Keep::Newest), vec![records[custody_last].seq.0], "the custody plane's checkpoints");
    let at = |position: usize| records[position].seq.0;
    assert_eq!(built(&catalog, Keep::Every), catalog_carries.map(at).to_vec(), "the catalog plane's checkpoints");
    for (dir, position) in catalog_carries.map(|position| (&catalog, position)).into_iter().chain([(&custody, custody_last)]) {
        let file = fs::read(dir.join(format!("checkpoint_{:020}.snap", at(position)))).expect("the plane's checkpoint");
        let snapshot = &own[&position];
        assert!(
            file.len() > snapshot.len() && file[file.len() - snapshot.len()..] == snapshot[..],
            "the checkpoint at {position} built from {} is not the publisher's snapshot",
            dir.display()
        );
    }

    let tape_next = records[1_201].seq.0;
    let restarts = |dir: &Path| {
        restore_dir(dir, None, tape_next, |_| Ok(false))
            .expect("the plane's store restarts a publisher")
            .expect("the plane's store has a checkpoint")
            .checkpoint
    };
    assert_eq!(restarts(&custody), at(custody_last), "the custody plane restarted from another checkpoint");
    assert_eq!(restarts(&catalog), at(1_200), "the catalog plane restarted from another checkpoint");
    let whole = restore(&tape, &BUILD, None, tape_next, |_| Ok(false)).expect("the build's store reads");
    assert!(whole.is_none(), "the build's own store took a plane's checkpoint");
    let _ = fs::remove_dir_all(tape);
}

/// A follower the ring went past resumes from the store at the receipt it stands at
/// ([`Steps::open_from`]): from any receipt, in the stream's first segment or in a later one
/// (a full checkpoint ends a segment), given the publisher's chain through the receipt before,
/// it reads the straight fold's steps and chains from there to the store's end. A chain the
/// store's record does not state there, a receipt past the store's end, and a chain stated
/// before the tape's first receipt are each refused by name.
#[test]
fn a_follower_resumes_from_the_store_at_its_receipt_given_its_chain() {
    let records = records();
    let total = records.len();
    let checkpoint = 600;
    let stops = [Stop { tape: scratch("open-from"), last: total - 1, checkpoints: vec![checkpoint], carries: vec![], from_store: false, keep: Keep::Every }];
    let folded = straight(&records, &stops);
    let dir = store_dir(&stops[0].tape, &BUILD);
    let read_from = |position: usize, chain: [u8; 32]| -> Result<Vec<(u64, [u8; 32])>, String> {
        let mut steps = Steps::open_from(&dir, records[position].seq.0, chain).map_err(|err| err.to_string())?;
        let mut read = Vec::new();
        while let Some(published) = steps.next_step().map_err(|err| err.to_string())? {
            read.push((published.step.cut(), published.chain));
        }
        assert_eq!(steps.ended(), None, "the store's steps stopped early from {position}");
        Ok(read)
    };
    // In the first segment, at the first receipt of the second, and inside the second.
    for position in [1, 300, checkpoint + 1, checkpoint + 2, checkpoint + 100] {
        assert_eq!(records[position].seq.0, records[position - 1].seq.0 + 1, "the control resumes inside a run");
        let read = read_from(position, folded.chains[position - 1]).expect("a follower resumes from the store");
        let straight: Vec<(u64, [u8; 32])> = (position..total)
            .map(|at| (folded.steps[at].cut(), folded.chains[at]))
            .collect();
        assert!(read == straight, "the steps read from {position} are not the straight fold's");
    }
    let from_start = Steps::open_from(&dir, 0, [0; 32]);
    assert!(from_start.is_ok(), "a follower resumes from the tape's first receipt");

    let at = records[checkpoint + 100].seq.0 - 1;
    let mut wrong = folded.chains[checkpoint + 99];
    wrong[0] ^= 1;
    assert_eq!(
        read_from(checkpoint + 100, wrong),
        Err(format!(
            "{}'s step at {at} is not the reader's: the store does not continue its state",
            dir.display()
        )),
        "a chain the store's record does not state"
    );
    let past = records[total - 1].seq.0 + 2;
    match Steps::open_from(&dir, past, folded.chains[total - 1]) {
        Ok(_) => panic!("a receipt past the store's end resumed"),
        Err(err) => assert_eq!(
            err.to_string(),
            format!(
                "{} holds no record of receipt {}, where the reader stands: its end",
                dir.display(),
                past - 1
            )
        ),
    }
    match Steps::open_from(&dir, 0, folded.chains[0]) {
        Ok(_) => panic!("a chain before the tape's first receipt resumed"),
        Err(err) => assert_eq!(
            err.to_string(),
            "a chain stated before the tape's first receipt"
        ),
    }
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}


/// The recorded receipts as a tape of their own in `dir`, read back as a fold reads it.
fn seeded(dir: &Path, records: &[Envelope]) -> Vec<Envelope> {
    let writer = TapeWriter::open(dir, TapeConfig::unbounded()).expect("open the tape");
    for env in records {
        writer.append_with_class(env.record.clone(), StorageClass::Permanent).expect("record");
    }
    writer.close("seeded").expect("close the seeded tape");
    let mut reader = TapeReader::open(dir).expect("read the tape");
    let mut read = Vec::new();
    while let Some(env) = reader.read_next().expect("a record") {
        read.push(env);
    }
    read
}

/// With no full checkpoint, the only description of the publisher is in the first
/// carry after the gap. Replay the missing run under exactly those reader bindings.
#[test]
fn a_gap_before_the_first_checkpoint_keeps_the_publishers_session() {
    let tape = scratch("first-gap");
    let envs = seeded(&tape, &records());
    let last = envs.last().expect("recorded tape ends in a stop");
    for (dir, fold) in [
        (store_dir(&tape, &BUILD), Fold::new().exact()),
        (plane_dir(&tape, &BUILD, Plane::Custody), Fold::custody().for_plane(Plane::Custody)),
        (plane_dir(&tape, &BUILD, Plane::Catalog), Fold::new().for_plane(Plane::Catalog)),
    ] {
        let mut store = Store::open_dir(&dir, 0).expect("new store");
        let mut publisher = Publisher::new(fold);
        for env in &envs {
            let Some(step) = publisher.take(env).expect("straight fold") else { continue };
            if env.seq == last.seq {
                store.resume_after_gap(env.seq.0).expect("resume at stop");
            } else if env.seq.0 != 0 {
                continue;
            }
            let count = Counted::of(publisher.fold().count(), &step.step.receipt);
            store.append(&step, count).expect("store boundary step");
        }
        let mut carried = Vec::new();
        publisher.fold().carried(&mut carried).expect("session");
        store.carry(&publisher.chain(), &carried).expect("first carry");
        store.flush().expect("flush");
        drop(store);
        let built = advance(&dir, None, NonZeroU64::MIN, Keep::Newest, &mut |_| {}).expect("cross gap");
        assert_eq!(built.len(), 1);
        assert_eq!(built[0].cut, last.seq.0);
        let restored = restore_dir(&dir, None, publisher.taken(), |at| begins_run(&tape, at))
            .expect("restore").expect("checkpoint");
        assert!(restored.publisher.snapshot().expect("restart") == publisher.snapshot().expect("straight"),
            "replayed a different session in {}", dir.display());
    }
    fs::remove_dir_all(tape).expect("remove first-gap tape");
}

/// A store that fell behind and resumed past a gap ([`Store::resume_after_gap`]) is read up to
/// the gap and refused at it by name; a restart takes the store up to the gap alone (its
/// checkpoint, and the carried checkpoint before the gap) and folds the tape from there into the
/// straight fold; and the checkpointer builds the checkpoint past the gap by folding the tape
/// across it, the publisher's own snapshot byte for byte, and keeps no gap behind it. On the
/// recorded receipts as a tape of their own: receipts through 700 stored with a checkpoint at 300
/// and a carried checkpoint at 600, a gap to 999, then the rest with a carried checkpoint at 1,100,
/// every carried checkpoint kept.
#[test]
fn a_store_resumes_past_a_gap_and_a_restart_and_the_checkpointer_fold_the_tape_across_it() {
    let tape = scratch("gap");
    let envs = seeded(&tape, &records());
    let total = envs.len();
    let (checkpoint, before, after, resumes, past) = (300usize, 600usize, 700usize, 1_000usize, 1_100usize);
    assert!(envs.iter().enumerate().all(|(position, env)| env.seq.0 == u64::try_from(position).expect("a seq")), "the tape's receipts are its positions");
    let dir = store_dir(&tape, &BUILD);
    let mut store = Store::open(&tape, &BUILD).expect("the store");
    // Every carried checkpoint kept, so the one before the gap is there for a restart to take.
    store.keep(Keep::Every);
    let mut publisher = Publisher::new(Fold::new());
    let mut snapshot_past = None;
    for (position, env) in envs.iter().enumerate() {
        let published = publisher.take(env).expect("fold and publish").expect("a whole fold steps on every receipt");
        let count = Counted::of(publisher.fold().count(), &published.step.receipt);
        if position > after && position < resumes {
            continue;
        }
        if position == resumes {
            store.resume_after_gap(env.seq.0).expect("the store resumes past the gap");
        }
        store.append(&published, count).expect("store the step");
        if position == checkpoint {
            store.checkpoint(&published.chain, &publisher.snapshot().expect("a snapshot")).expect("a checkpoint");
        }
        if position == before || position == past {
            let mut carried = Vec::new();
            publisher.fold().carried(&mut carried).expect("the fold holds its session");
            store.carry(&published.chain, &carried).expect("a carried checkpoint");
        }
        if position == past {
            snapshot_past = Some(publisher.snapshot().expect("a snapshot"));
        }
    }
    store.flush().expect("flush");
    drop(store);
    let end = publisher.snapshot().expect("the straight fold's end");
    assert_eq!(gaps(&dir).expect("the gaps"), vec![Gap { after: 700, resumes: 1_000 }], "the gap the store marks");

    let mut steps = Steps::open_store(&dir).expect("the store's steps");
    let mut read = 0;
    while steps.next_step().expect("a step").is_some() {
        read += 1;
    }
    assert_eq!(read, after + 1, "the steps read before the gap");
    assert_eq!(
        steps.ended(),
        Some("the store holds no step from 701 to 999: it resumed at 1000 after a stop, and the tape alone holds them"),
        "the gap named where the steps stop"
    );

    let restored = restore_dir(&dir, None, u64::try_from(total).expect("a count"), |cut| begins_run(&tape, cut))
        .expect("the store restarts")
        .expect("it has a checkpoint");
    assert_eq!((restored.checkpoint, restored.carried, restored.next), (300, Some(600), 601), "the restart stays before the gap");
    let mut restarted = restored.publisher;
    for env in &envs[before + 1..] {
        restarted.take(env).expect("fold the tape across the gap");
    }
    assert!(restarted.snapshot().expect("its end") == end, "the restart did not fold into the straight fold");

    let written = advance(&dir, None, NonZeroU64::MIN, Keep::Newest, &mut |_| {}).expect("the checkpointer");
    assert_eq!(written.iter().map(|built| built.cut).collect::<Vec<_>>(), vec![1_100], "the checkpoint built past the gap");
    let file = fs::read(dir.join(format!("checkpoint_{:020}.snap", 1_100))).expect("the checkpoint past the gap");
    let own = snapshot_past.expect("the straight fold's snapshot past the gap");
    assert!(file.len() > own.len() && file[file.len() - own.len()..] == own[..], "the checkpoint past the gap is not the publisher's snapshot");
    assert_eq!(gaps(&dir).expect("the gaps"), Vec::<Gap>::new(), "no gap is kept behind the newest checkpoint");
    let _ = fs::remove_dir_all(tape);
}

/// A consumer that keeps a state of its own beside the publisher's (decide's evidence, at a receipt,
/// with the publisher's chain it recorded there) reopens the publisher's history at that receipt
/// from the store, paired by that chain, reads on from the store, and joins the ring where the
/// ring continues that history. Another history is refused by name at each of the three.
#[test]
fn a_consumer_opens_the_publishers_history_at_its_own_receipt_paired_by_chain() {
    use view::encoding::Encoded;

    let records = records();
    let total = records.len();
    let carries: Vec<usize> = (1..=6).map(|k| k * 300).collect();
    let stops = [Stop { tape: scratch("open-at"), last: total - 1, checkpoints: vec![], carries: carries.clone(), from_store: false, keep: Keep::Every }];
    let folded = straight(&records, &stops);
    let dir = store_dir(&stops[0].tape, &BUILD);
    let every = NonZeroU64::new(500).expect("nonzero");
    let written = advance(&dir, None, every, Keep::Every, &mut |_| {}).expect("the checkpointer builds the store's checkpoints");
    let due: Vec<usize> = written
        .iter()
        .map(|built| records.iter().position(|env| env.seq.0 == built.cut).expect("a checkpoint at a recorded receipt"))
        .collect();
    assert!(due.len() >= 3, "the control builds too few checkpoints to say much: {due:?}");

    // Between two checkpoints: opened from the one before, carried to the receipt, with the
    // publisher's chain there.
    let middle = due[1];
    let at = middle + 10;
    let opened = open_at(&dir, None, records[at].seq.0, Some(&folded.chains[at]))
        .expect("open the store")
        .expect("a checkpoint at or before the receipt");
    assert_eq!(opened.checkpoint, records[middle].seq.0, "opened from another checkpoint");
    assert_eq!(opened.replica.next(), records[at].seq.0 + 1, "the replica stands at another receipt");
    assert_eq!(opened.replica.chain(), Some(folded.chains[at]), "the replica's chain is not the publisher's there");

    // Read on from the store, it is the straight fold's history to the end, step for step.
    let mut replica = opened.replica;
    let mut steps = opened.steps;
    let mut position = at + 1;
    while let Some(applied) = steps.next_applied(&mut replica).expect("a stored step") {
        assert!(applied.chain == folded.chains[position], "the step at {position} is not the straight fold's");
        position += 1;
    }
    assert!(position == total && steps.ended().is_none(), "read to {position} of {total}: {:?}", steps.ended());
    assert_eq!(replica.chain(), Some(folded.chains[total - 1]), "the replica's chain at the end is not the publisher's");
    let end = Publisher::resume(&folded.end, None).expect("the straight state reads back");
    let (mut ours, mut theirs) = (Vec::new(), Vec::new());
    replica.view().encode(&mut ours);
    replica.market().encode(&mut ours);
    end.folded().view.encode(&mut theirs);
    end.folded().market.encode(&mut theirs);
    assert!(ours == theirs, "the opened history's state at the end is not the straight fold's");

    // At a checkpoint's own receipt nothing is applied, and the chain is the checkpoint's.
    let exact = open_at(&dir, None, records[middle].seq.0, Some(&folded.chains[middle]))
        .expect("open at a checkpoint")
        .expect("the checkpoint");
    assert_eq!((exact.checkpoint, exact.replica.chain()), (records[middle].seq.0, Some(folded.chains[middle])));

    // A consumer's state recorded on another history is never paired with the store's.
    let Err(RestoreError::Diverged(why)) = open_at(&dir, None, records[at].seq.0, Some(&folded.chains[at - 1])) else {
        panic!("a consumer's state of another history was paired with the store's");
    };
    assert_eq!(
        why,
        format!(
            "{}'s chain through receipt {} is not the one recorded there: the store and the consumer's state are two histories",
            dir.display(),
            records[at].seq.0
        )
    );
    // A receipt past the store's end is refused, and before its first checkpoint there is none.
    let last = records[total - 1].seq.0;
    let Err(RestoreError::Short(why)) = open_at(&dir, None, last + 5, None) else {
        panic!("a receipt past the store's end was opened");
    };
    assert_eq!(why, format!("{} holds no step at receipt {}, short of {}: its end", dir.display(), last + 1, last + 5));
    assert!(open_at(&dir, None, records[due[0]].seq.0 - 1, None).expect("open").is_none(), "opened before the first checkpoint");

    // A replica whose chain names another history takes no step of the store's.
    let stranger = || {
        let state = Publisher::resume(&folded.at[&middle], None).expect("the state at the checkpoint").into_folded();
        Replica::at(state, None, records[middle].seq.0 + 1, folded.chains[middle - 1])
    };
    let mut after = open_at(&dir, None, records[middle].seq.0, None).expect("open").expect("the checkpoint").steps;
    let Err(StepsError::Unlinked { cut }) = after.next_applied(&mut stranger()) else {
        panic!("a replica of another history took a stored step");
    };
    assert_eq!(cut, records[middle + 1].seq.0, "refused at another step");

    // The ring the same publisher writes: a replica opened at `at` joins it where the ring's
    // chain through `at` is the replica's, and follows it to the end.
    let ring = stops[0].tape.join("bus.ring");
    let mut publisher = Publisher::new(Fold::new());
    publisher.ring(&ring, 64 << 20, 1, 0).expect("create the ring");
    for env in &records {
        publisher.take(env).expect("fold and publish");
    }
    let opened = open_at(&dir, None, records[at].seq.0, Some(&folded.chains[at])).expect("open").expect("the checkpoint");
    let mut follower = Follower::attach(&ring, opened.replica).expect("attach to the ring");
    let mut position = at + 1;
    loop {
        match follower.poll() {
            Ok(Followed::Step(applied)) => {
                assert!(applied.chain == folded.chains[position], "the ring's step at {position} is not the straight fold's");
                position += 1;
            }
            Ok(Followed::Level) => break,
            Ok(Followed::Gap { from, to }) => panic!("the ring no longer holds {from}..{to}"),
            Err(stopped) => panic!("following stopped: {stopped:?}"),
        }
    }
    assert_eq!(position, total, "followed to another step");
    // A view's cut is one past the last receipt it took, as a replica's `next` is.
    assert_eq!(follower.folded().view.cut_u64(), records[total - 1].seq.0 + 1, "the follower stands elsewhere");
    // Taken out, the replica leaves the follower standing as gapped; given back, it follows on.
    let held = follower.take_replica();
    assert!(matches!(follower.poll(), Err(Stopped::Gapped { .. })), "a follower without its replica took a step");
    follower.resume(held);
    assert!(matches!(follower.poll(), Ok(Followed::Level)), "the follower did not follow on with its replica given back");
    // A replica that names another history is stopped where it would join the ring.
    let mut follower = Follower::attach(&ring, stranger()).expect("attach to the ring");
    let Err(Stopped::Joined { cut }) = follower.poll() else {
        panic!("a replica of another history joined the ring");
    };
    assert_eq!(cut, records[middle + 1].seq.0, "stopped at another step");
    for stop in stops {
        let _ = fs::remove_dir_all(stop.tape);
    }
}
