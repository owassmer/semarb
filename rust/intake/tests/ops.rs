//! The ops store on a recorded tape: a publisher restarted from a checkpoint and the stored
//! receipts after it publishes what one that never stopped publishes, at every later step, and
//! holds the same whole state (view, count, history compiler) when both reach the same receipt.
//!
//! The tape is the pinned prefix of the Ashburn operating tape (`intake/tests/snapshot.rs`): its
//! first run whole and the start of its second. One straight fold writes four stores, each a
//! different stop: a stop at the end of the first run (the store holds the tape through it, as
//! after every stop), a crash inside the second run with checkpoints only in the first, a crash
//! inside the second run after a checkpoint within it, and the whole prefix.
use std::fs;
use std::path::{Path, PathBuf};

use intake::bus::Publisher;
use intake::ops::{restore, LedgerReader, MarketReader, Store};
use intake::Fold;
use tape::record::{Envelope, Record};
use tape::store::TapeReader;

const PREFIX: &str = "operating-20261213T0105Z-prefix";
const RECORDS: usize = 17_600;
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
    records
}

fn scratch(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("semarb-ops-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("scratch");
    dir
}

/// Restart from the store under `tape` and fold the records it does not cover: the first
/// position whose chain differs from `chains`, and the restarted publisher's snapshot at the end.
fn restart(records: &[Envelope], chains: &[[u8; 32]], tape: &Path) -> (u64, u64, Option<usize>, Vec<u8>) {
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
    let mut publisher = restored.publisher;
    for (position, env) in records.iter().enumerate() {
        if env.seq.0 < restored.next {
            continue;
        }
        if publisher.take(env).expect("fold and publish").chain != chains[position] {
            return (restored.checkpoint, restored.applied, Some(position), Vec::new());
        }
    }
    let snapshot = publisher.snapshot().expect("the fold holds its session");
    (restored.checkpoint, restored.applied, None, snapshot)
}

#[test]
fn a_publisher_restarted_from_the_store_publishes_what_one_that_never_stopped_does() {
    let records = records();
    let second_run = records
        .iter()
        .enumerate()
        .skip(1)
        .find(|(_, env)| matches!(env.record, Record::Began { .. }))
        .map(|(position, _)| position)
        .expect("the prefix reaches the second run");
    let stop = second_run - 1;
    let crash = second_run + 500;
    let in_run_checkpoint = second_run + 200;
    assert!(crash < RECORDS);

    let full = scratch("full");
    let stopped = scratch("stopped");
    let crashed = scratch("crashed");
    let crashed_after = scratch("crashed-after");
    let mut stores = [
        (Store::open(&full, &BUILD, true).expect("store"), RECORDS - 1, vec![2_000, 9_000]),
        (Store::open(&stopped, &BUILD, true).expect("store"), stop, vec![2_000, 9_000]),
        (Store::open(&crashed, &BUILD, true).expect("store"), crash, vec![2_000, 9_000]),
        (Store::open(&crashed_after, &BUILD, true).expect("store"), crash, vec![2_000, in_run_checkpoint]),
    ];

    let mut publisher = Publisher::new(Fold::new());
    let mut chains = Vec::with_capacity(RECORDS);
    let mut published_steps = Vec::with_capacity(RECORDS);
    for (position, env) in records.iter().enumerate() {
        let published = publisher.take(env).expect("fold and publish");
        chains.push(published.chain);
        for (store, last, checkpoints) in &mut stores {
            if position <= *last {
                store.append(&published, publisher.fold().count()).expect("store the step");
                if checkpoints.contains(&position) {
                    store
                        .checkpoint(&published.chain, &publisher.snapshot().expect("the fold holds its session"))
                        .expect("checkpoint");
                }
            }
        }
        published_steps.push(published.step.clone());
    }
    let straight_end = publisher.snapshot().expect("the fold holds its session");
    for (store, _, _) in &mut stores {
        store.flush().expect("flush");
    }
    drop(stores);

    for (name, tape, checkpoint_at, applies_records) in [
        ("a stop at the first run's end", &stopped, 9_000, true),
        ("a crash in the second run, checkpointed only in the first", &crashed, 9_000, true),
        ("a crash in the second run after a checkpoint within it", &crashed_after, in_run_checkpoint, false),
    ] {
        let (checkpoint, applied, divergence, end) = restart(&records, &chains, tape);
        assert_eq!(checkpoint, records[checkpoint_at].seq.0, "{name}: restarted from another checkpoint");
        assert_eq!(applied > 0, applies_records, "{name}: applied {applied} stored receipts");
        assert_eq!(divergence, None, "{name}: the restarted chain differs at position {divergence:?}");
        assert!(end == straight_end, "{name}: the restarted publisher's state at the end differs");
    }

    // The two streams of the whole store, put back together, are the published steps.
    let dir = intake::ops::store_dir(&full, &BUILD);
    let mut ledger = LedgerReader::open(&dir).expect("ledger");
    let mut market = MarketReader::open(&dir).expect("market");
    let mut pending_market = market.next_entry().expect("market record");
    let mut position = 0usize;
    while let Some((entry, _)) = ledger.next_entry().expect("ledger record") {
        let expected = &published_steps[position];
        assert_eq!(entry.step.transition.cut, expected.transition.cut);
        let mut ops: Vec<Option<view::Op>> = (0..expected.transition.ops.len()).map(|_| None).collect();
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
        assert!(whole == *expected, "the stored step at position {position} is not the published one");
        position += 1;
    }
    assert_eq!(ledger.ended(), None);
    assert_eq!(position, RECORDS);
    assert!(pending_market.is_none(), "a market record past the ledger's end");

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
    assert!(stopped_early && read < RECORDS, "a corrupted segment was read through ({read} records)");

    for dir in [full, stopped, crashed, crashed_after] {
        let _ = fs::remove_dir_all(dir);
    }
}
