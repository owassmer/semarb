//! An archived tape's ops store (`intake::ops::Store`), written by folding the tape once as capture
//! folds it live: frames that read alone are decoded ahead by `intake::predecode`'s pool, every
//! receipt is applied in order and its step published, and each step goes into the tape's store,
//! the ledger stream and the market stream both. A reader of history (System One's fold, Z*, a
//! restart) then replays the steps at disk speed and never decodes the tape again.
//!
//! The store is `TAPE_DIR/ops/<build>/`, `<build>` this binary's SHA-256: the build whose byte form
//! the steps are written in. The tape is read only through what it carries and what the rows of
//! its recorder binaries state (`rows/recorders.json`): the readers of runs recorded before
//! declarations bound them, and the grammar each recorder wrote its declarations in
//! (`codec::Codecs::declarations_as_of`).
//!
//! `ops_archive TAPE_DIR BLOB_DIR whole|retained|ledger` writes the store of TAPE_DIR from its first
//! record, with the governing bodies its receipts name read from BLOB_DIR:
//! - `whole` reads every record of the tape, the permanent ledger and the rolling market segments,
//!   each segment the tape pruned rehydrated from TAPE_DIR/archive, and refuses any gap: the store
//!   holds the tape entire.
//! - `retained` reads every record the tape still holds, passing over only the segments its own
//!   retention record states it pruned (a tape pruned before its segments were archived), and
//!   refuses any other gap.
//! - `ledger` reads every record of the permanent ledger and none of the rolling segments, for a
//!   copy of a tape that holds its ledger alone: the store's market stream holds none.
//!
//! In every mode the report counts the sequence numbers the read passed over.
//!
//! `--checkpoint-every N` after the mode writes a full checkpoint every N receipts and keeps every
//! one (`intake::ops::Keep::Every`): the fold here holds the state itself, so each is its own
//! snapshot. A reader of the archive's history in shards starts each shard at the checkpoint at
//! or before its start (`intake::ops::resume_at`) and reads the steps on from there.
//!
//! It prints what it stored: the build, the mode, the receipts, how many of them are public, the
//! sequence numbers passed over, the publisher's chain through the last, and every origin with
//! receipts the fold could not read, with how many and the first reason.
use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use intake::bus::Publisher;
use intake::ops::Store;
use intake::predecode::{Pending, Pool};
use intake::Fold;
use tape::record::Envelope;
use tape::store::TapeReader;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = "usage: ops_archive TAPE_DIR BLOB_DIR whole|retained|ledger [--checkpoint-every N]";
    let (tape, blobs, mode, every) = match args.as_slice() {
        [tape, blobs, mode] => (tape, blobs, mode, None),
        [tape, blobs, mode, flag, n] if flag == "--checkpoint-every" => {
            let n: u64 = n.parse().map_err(|_| format!("--checkpoint-every {n} is not a count of receipts"))?;
            let n = std::num::NonZeroU64::new(n).ok_or("--checkpoint-every takes one or more receipts")?;
            (tape, blobs, mode, Some(n))
        }
        _ => return Err(usage.into()),
    };
    let tape = Path::new(tape);
    let (build, _) = tape::sha256::hash_file(&std::env::current_exe()?)?;
    let reader = match mode.as_str() {
        "whole" => TapeReader::open_with_archive(tape, &tape.join("archive"))?,
        "retained" => TapeReader::open(tape)?,
        "ledger" => TapeReader::open_with_rolling_limit(tape, 0)?,
        _ => return Err(usage.into()),
    };
    let mut reader = reader.with_blob_dir(PathBuf::from(blobs));
    let mut publisher = Publisher::new(Fold::with_blob_store(reader.blob_store()));
    let mut store = Store::open(tape, &build, true)?;
    if every.is_some() {
        store.keep(intake::ops::Keep::Every);
    }
    if store.next() != 0 {
        return Err(format!(
            "{} already stores the receipts before {}",
            store.dir().display(),
            store.next()
        )
        .into());
    }
    let pool = Pool::new()?;
    let mut window: VecDeque<(Arc<Envelope>, Pending)> = VecDeque::new();
    let mut unread: BTreeMap<String, (u64, String)> = BTreeMap::new();
    let (mut receipts, mut public, mut passed, mut checkpoints) = (0u64, 0u64, 0u64, 0u64);
    let mut chain = None;
    let mut next: Option<u64> = None;
    let mut ended = false;
    loop {
        while window.len() < pool.width() && !ended {
            match reader.read_next()? {
                Some(env) => {
                    let env = Arc::new(env);
                    let pending = pool.submit(Arc::clone(&env), publisher.codecs());
                    window.push_back((env, pending));
                }
                None => ended = true,
            }
        }
        let Some((env, pending)) = window.pop_front() else {
            break;
        };
        if let Some(expected) = next {
            passed += env.seq.0 - expected;
        }
        next = Some(env.seq.0 + 1);
        let published = publisher.take_predecoded(&env, pending.wait())?;
        store.append(&published, intake::ops::Counted::of(publisher.fold().count(), &published.step.receipt))?;
        receipts += 1;
        if every.is_some_and(|every| receipts % every == 0) {
            let snapshot = publisher.snapshot().map_err(|elsewhere| format!("{elsewhere}"))?;
            store.checkpoint(&published.chain, &snapshot)?;
            checkpoints += 1;
        }
        if published.step.public {
            public += 1;
        }
        if let Some(error) = &published.step.decode_error {
            let entry = unread
                .entry(error.origin.clone())
                .or_insert_with(|| (0, error.detail.clone()));
            entry.0 += 1;
        }
        chain = Some(published.chain);
    }
    store.flush()?;
    println!("store\t{}", store.dir().display());
    println!("build\t{}", hex(&build));
    println!("mode\t{mode}");
    println!("receipts\t{receipts}\tpublic\t{public}\tpassed_over\t{passed}");
    println!("checkpoints\t{checkpoints}");
    match chain {
        Some(chain) => println!("chain\t{}", hex(&chain)),
        None => println!("chain\t-"),
    }
    for (origin, (count, first)) in unread {
        println!("unread\t{origin}\t{count}\t{first}");
    }
    Ok(())
}
