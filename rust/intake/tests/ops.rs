//! The ops store on a recorded tape: a publisher restarted from a checkpoint and the stored
//! receipts after it publishes what one that never stopped publishes, at every later step, and
//! holds the same whole state (view, count, history compiler) when both reach the same receipt.
//! The store reopened where the restarted publisher stands and continued by it is the store of a
//! publisher that never stopped, and so is a store reopened after a crash tore its last record.
//!
//! The tape is the pinned prefix of the Ashburn operating tape (`intake/tests/snapshot.rs`): the
//! start of its first run, catalog burst included, ending there as a crash would end it, and then
//! its second run, then a third run's `Began`, as a recorder restarting writes it. One straight
//! fold writes four stores, each a different stop: a stop at the end of the first run (the store
//! holds the tape through it, as after every stop), a crash inside the second run with
//! checkpoints only in the first, a crash inside the second run after a checkpoint within it, and
//! a crash at the second run's last receipt with the fold level with the tape, its checkpoints
//! written by a [`Checkpointer`] from its own replica as capture writes them.
use std::fs;
use std::path::{Path, PathBuf};

use intake::bus::{Publisher, Replica, Step};
use intake::ops::{restore, store_dir, Checkpointer, Counted, LedgerReader, MarketReader, Store};
use intake::Fold;
use tape::record::{Envelope, Record};
use tape::store::TapeReader;

const PREFIX: &str = "operating-20261213T0105Z-prefix";
const RECORDS: usize = 17_600;
/// The first run's receipts kept before the second run's.
const FIRST_RUN: usize = 2_000;
/// The build these stores are keyed by: any fixed value, since one build writes and reads them.
const BUILD: [u8; 32] = [7; 32];

fn records() -> Vec<Envelope> {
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
    let mut records = Vec::with_capacity(RECORDS);
    while records.len() < RECORDS {
        let Some(env) = reader.read_next().expect("read the prefix") else { break };
        records.push(env);
    }
    assert_eq!(records.len(), RECORDS);
    let second_run = records
        .iter()
        .skip(1)
        .position(|env| matches!(env.record, Record::Began { .. }))
        .map(|position| position + 1)
        .expect("the prefix reaches the second run");
    assert!(second_run > FIRST_RUN);
    let mut kept = records[..FIRST_RUN].to_vec();
    kept.extend_from_slice(&records[second_run..]);
    // The tape goes on as it does when a recorder restarts: with the next run's `Began`. A
    // restart from a store resets what a run keeps for its connections there, as every run's
    // start does.
    let last = kept[kept.len() - 1].clone();
    kept.push(Envelope {
        seq: tape::record::Seq(last.seq.0 + 1),
        stamp: last.stamp,
        record: Record::Began {
            run_id: 99,
            monotonic_clock: tape::clock::MONOTONIC_CLOCK.to_owned(),
            binary_sha256: BUILD,
        },
    });
    kept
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
        let step = publisher.take(env).expect("fold and publish");
        if divergence.is_none() && step.chain != chains[position] {
            divergence = Some(position);
        }
        published.push(((*step).clone(), Counted::of(publisher.fold().count(), &step.step.receipt)));
    }
    Restarted {
        checkpoint: restored.checkpoint,
        applied: restored.applied,
        taken: restored.next,
        divergence,
        end: publisher.snapshot().expect("the fold holds its session"),
        published,
    }
}

/// Every step the ledger stream of `tape`'s store holds, in order, merged with the market
/// stream's ops in their places; the stream must be read to its end.
fn stored_steps(tape: &Path) -> Vec<(Step, [u8; 32])> {
    let dir = store_dir(tape, &BUILD);
    let mut ledger = LedgerReader::open(&dir).expect("ledger");
    let mut market = MarketReader::open(&dir).expect("market");
    let mut pending_market = market.next_entry().expect("market record");
    let mut steps = Vec::new();
    while let Some((entry, _)) = ledger.next_entry().expect("ledger record") {
        let total = entry.places.len()
            + match &pending_market {
                Some((market_entry, _)) if market_entry.cut == entry.step.transition.cut => market_entry.ops.len(),
                Some(_) | None => 0,
            };
        let mut ops: Vec<Option<view::Op>> = (0..total).map(|_| None).collect();
        for (place, op) in entry.places.iter().zip(&entry.step.transition.ops) {
            ops[usize::try_from(*place).expect("a place")] = Some(op.clone());
        }
        if let Some((market_entry, _)) = &pending_market {
            if market_entry.cut == entry.step.transition.cut {
                for (place, op) in &market_entry.ops {
                    ops[usize::try_from(*place).expect("a place")] = Some(op.clone());
                }
                pending_market = market.next_entry().expect("market record");
            }
        }
        let mut whole = entry.step.clone();
        whole.transition.ops = ops.into_iter().map(|op| op.expect("every place filled")).collect();
        steps.push((whole, entry.chain));
    }
    assert_eq!(ledger.ended(), None, "the ledger stream of {} stopped early", tape.display());
    assert!(pending_market.is_none(), "a market record past the ledger's end");
    steps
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

#[test]
fn a_publisher_restarted_from_the_store_publishes_what_one_that_never_stopped_does() {
    let records = records();
    let total = records.len();
    let stop = FIRST_RUN - 1;
    let crash = FIRST_RUN + 300;
    let in_run_checkpoint = FIRST_RUN + 100;
    assert!(crash < total);

    let full = scratch("full");
    let stopped = scratch("stopped");
    let crashed = scratch("crashed");
    let crashed_after = scratch("crashed-after");
    let mut stores = [
        (Store::open(&stopped, &BUILD, true).expect("store"), stop, vec![800, 1_800]),
        (Store::open(&crashed, &BUILD, true).expect("store"), crash, vec![800, 1_800]),
        (Store::open(&crashed_after, &BUILD, true).expect("store"), crash, vec![800, in_run_checkpoint]),
    ];
    // The whole tape's store is kept as capture keeps it: the store seals each checkpoint, and a
    // follower with its own replica, handed each step and the fold's carried state, writes it.
    let mut follower_store = Store::open(&full, &BUILD, true).expect("store");
    let mut checkpointer = Checkpointer::new(Replica::new(None), [0; 32]);
    let follower_checkpoints = [800, FIRST_RUN + 50];

    let mut publisher = Publisher::new(Fold::new());
    let mut chains = Vec::with_capacity(total);
    let mut published_steps = Vec::with_capacity(total);
    let mut counts = Vec::with_capacity(total);
    for (position, env) in records.iter().enumerate() {
        let published = publisher.take(env).expect("fold and publish");
        chains.push(published.chain);
        let count = || Counted::of(publisher.fold().count(), &published.step.receipt);
        for (store, last, checkpoints) in &mut stores {
            if position <= *last {
                store.append(&published, count()).expect("store the step");
                if checkpoints.contains(&position) {
                    store
                        .checkpoint(&published.chain, &publisher.snapshot().expect("the fold holds its session"))
                        .expect("checkpoint");
                }
            }
        }
        if position + 1 < total {
            follower_store.append(&published, count()).expect("store the step");
            checkpointer.step(&published).expect("the follower applies the step");
        }
        if follower_checkpoints.contains(&position) {
            let mut carried = Vec::new();
            publisher.fold().carried(&mut carried).expect("the fold holds its session");
            let sealed = follower_store.seal(&published.chain).expect("seal the checkpoint");
            checkpointer.checkpoint(sealed, &carried).expect("the follower's checkpoint");
            // Written from the follower's replica, it is the publisher's own snapshot.
            let file = fs::read(store_dir(&full, &BUILD).join(format!("checkpoint_{:020}.snap", env.seq.0)))
                .expect("the checkpoint is in the store");
            let own = publisher.snapshot().expect("the fold holds its session");
            assert!(
                file.len() > own.len() && file[file.len() - own.len()..] == own[..],
                "the follower's checkpoint at {position} is not the publisher's snapshot"
            );
        }
        published_steps.push(published.step.clone());
        counts.push(count());
    }
    let straight_end = publisher.snapshot().expect("the fold holds its session");
    for (store, _, _) in &mut stores {
        store.flush().expect("flush");
    }
    follower_store.flush().expect("flush");
    drop(stores);
    drop(follower_store);
    // Only the newest checkpoint is kept.
    let kept: Vec<String> = fs::read_dir(store_dir(&full, &BUILD))
        .expect("store dir")
        .map(|entry| entry.expect("entry").file_name().into_string().expect("a name"))
        .filter(|name| name.split_once('_').is_some_and(|(kind, _)| kind == "checkpoint"))
        .collect();
    assert_eq!(kept, vec![format!("checkpoint_{:020}.snap", records[FIRST_RUN + 50].seq.0)]);
    holds_the_straight_fold(&full, &published_steps[..total - 1], &chains, "the follower's store");

    for (name, tape, checkpoint_at, applies_records) in [
        ("a stop at the first run's end", &stopped, 1_800, true),
        ("a crash in the second run, checkpointed only in the first", &crashed, 1_800, true),
        ("a crash in the second run after a checkpoint within it", &crashed_after, in_run_checkpoint, false),
        ("a crash with the fold level, kept by a follower", &full, FIRST_RUN + 50, true),
    ] {
        let restarted = restart(&records, &chains, tape);
        assert_eq!(restarted.checkpoint, records[checkpoint_at].seq.0, "{name}: restarted from another checkpoint");
        assert_eq!(restarted.applied > 0, applies_records, "{name}: applied {} stored receipts", restarted.applied);
        assert_eq!(restarted.divergence, None, "{name}: the restarted chain differs");
        assert!(restarted.end == straight_end, "{name}: the restarted publisher's state at the end differs");

        // The store reopened where the restarted publisher stands, and continued by it, is the
        // store of a publisher that never stopped. Records past that point go aside.
        let mut store = Store::open_at(tape, &BUILD, true, restarted.taken).expect("reopen the store");
        assert_eq!(store.next(), restarted.taken, "{name}: the reopened store ends elsewhere");
        for (published, count) in restarted.published {
            store.append(&published, count).expect("continue the store");
        }
        store.flush().expect("flush");
        drop(store);
        holds_the_straight_fold(tape, &published_steps, &chains, name);
    }
    // The crash checkpointed only in the first run restarts at the second run's start, inside a
    // segment: the records after it went aside and the segment was rewritten without them.
    assert!(
        store_dir(&crashed, &BUILD).join("superseded").is_dir(),
        "the crashed store was cut without setting anything aside"
    );

    // A crash that tears the store's last record: the store reopens at its last whole record,
    // and a publisher continuing from there leaves the straight fold's store.
    let dir = store_dir(&stopped, &BUILD);
    let last_segment = fs::read_dir(&dir)
        .expect("store dir")
        .map(|entry| entry.expect("entry").path())
        .filter(|path| {
            path.file_name()
                .and_then(|f| f.to_str())
                .and_then(|f| f.split_once('_'))
                .is_some_and(|(stream, _)| stream == "ledger")
        })
        .max()
        .expect("a ledger segment");
    let bytes = fs::read(&last_segment).expect("segment");
    fs::write(&last_segment, &bytes[..bytes.len() * 2 / 3]).expect("tear the segment");
    let mut store = Store::open(&stopped, &BUILD, true).expect("reopen a torn store");
    let torn_at = store.next();
    let position = records
        .iter()
        .position(|env| env.seq.0 == torn_at)
        .expect("the torn store ends at a record");
    assert!(position < total, "the torn store holds every record");
    for ((step, chain), count) in published_steps.iter().zip(&chains).zip(&counts).skip(position) {
        let published = intake::bus::Published { step: step.clone(), chain: *chain };
        store.append(&published, count.clone()).expect("continue the repaired store");
    }
    store.flush().expect("flush");
    drop(store);
    holds_the_straight_fold(&stopped, &published_steps, &chains, "the store repaired after a torn record");

    // A store written in forms this build does not read is refused, with the type named: here
    // a build whose Op had a variant this one lacks.
    let dir = store_dir(&full, &BUILD);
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

    // A byte changed in a ledger segment stops the reader there, and says why.
    let segment = fs::read_dir(&dir)
        .expect("store dir")
        .map(|entry| entry.expect("entry").path())
        .filter(|path| {
            path.file_name()
                .and_then(|f| f.to_str())
                .and_then(|f| f.split_once('_'))
                .is_some_and(|(stream, _)| stream == "ledger")
        })
        .min()
        .expect("a ledger segment");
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

    for dir in [full, stopped, crashed, crashed_after] {
        let _ = fs::remove_dir_all(dir);
    }
}
