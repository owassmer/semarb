//! An archived tape's ops store (`intake::ops::Store`), written by folding the tape once as capture
//! folds it live: frames that read alone are decoded ahead by `intake::predecode`'s pool, every
//! receipt is applied in order and its step published, and each step goes into the tape's store,
//! the ledger stream and the market stream both. A reader of history (System One's fold, Z*, a
//! restart) then replays the steps at disk speed and never decodes the tape again.
//!
//! The store is `TAPE_DIR/ops/<build>/`, `<build>` this binary's SHA-256: the build whose byte form
//! the steps are written in. The tape is read only through what it carries, its declarations each
//! in the grammar it states (`codec::superseded`), and what the rows of its recorder binaries state
//! (`rows/recorders.json`): the readers of runs recorded before declarations bound them.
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
//! It runs as a live capture's fold is split: one thread folds each receipt's ledger halves,
//! decoding ahead through the pool; one links each step into the publisher's chain; one stores it;
//! and one applies the steps' market halves (`intake::lane`). With `--checkpoint-every N` the fold
//! takes a carried checkpoint every N receipts, and once it has ended and its state is gone the
//! full checkpoints are built from the store, as a live tape's checkpointer builds them
//! (`intake::ops::advance`), so one copy of the state is held at a time. Every checkpoint of
//! either kind is kept (`intake::ops::Keep::Every`), so a
//! reader of the archive's history in shards starts each shard at the checkpoint at or before its
//! start (`intake::ops::resume_at`) and reads the steps on from there. At each carried checkpoint
//! a line states the state's census (`view::View::census`: the count of each thing it holds)
//! and this process's resident pages, so an archive also says how the state grew over its tape;
//! each full checkpoint's line says when it was written.
//!
//! It prints what it stored: the build, the mode, the receipts, how many of them are public, the
//! sequence numbers passed over and the seconds it took, the full checkpoints built, the
//! publisher's chain through the last, and every origin with
//! receipts the fold could not read, with how many and the first reason.
use std::collections::{BTreeMap, VecDeque};
use std::path::{Path, PathBuf};
use std::sync::{mpsc, Arc};
use std::thread;
use std::time::Instant;

use intake::bus::{Published, Publisher, Receipt};
use intake::ops::{advance, Counted, Keep, Store};
use intake::predecode::{Pending, Pool};
use intake::{Fold, FoldOutcome};
use tape::record::Envelope;

// classified(estimated_band): steps the archive fold's market lane may leave untaken before publication waits for it, as capture's own lane
/// How many published steps may wait for the market lane before publication waits for it.
const STEP_QUEUE: usize = 65_536;
use tape::store::TapeReader;

/// The allocator capture folds with, so this tool's time and memory are capture's.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// This process's resident memory in pages: the second number of `/proc/self/statm`; 0 where the
/// kernel states none.
fn resident_pages() -> u64 {
    let Ok(statm) = std::fs::read_to_string("/proc/self/statm") else { return 0 };
    match statm.split_whitespace().nth(1).map(str::parse::<u64>) {
        Some(Ok(pages)) => pages,
        Some(Err(_)) | None => 0,
    }
}

/// What the fold hands the thread that publishes and stores, in the fold's order: a receipt's
/// outcome, the fold's count after it, and the fold's carried state where a carried checkpoint is
/// taken there.
struct Taken {
    receipt: Receipt,
    outcome: FoldOutcome,
    count: Counted,
    carried: Option<Vec<u8>>,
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
    let blob_store = reader.blob_store();
    let mut publisher = Publisher::new(Fold::with_blob_store(blob_store.clone()));
    let mut store = Store::open(tape, &build, true)?;
    if every.is_some() {
        store.keep(Keep::Every);
    }
    if store.next() != 0 {
        return Err(format!(
            "{} already stores the receipts before {}",
            store.dir().display(),
            store.next()
        )
        .into());
    }
    let dir = store.dir().to_path_buf();
    let pool = Pool::new()?;
    let started = Instant::now();
    let mut window: VecDeque<(Arc<Envelope>, Pending)> = VecDeque::new();
    let mut unread: BTreeMap<String, (u64, String)> = BTreeMap::new();
    let (mut receipts, mut public, mut passed) = (0u64, 0u64, 0u64);
    let mut next: Option<u64> = None;
    let mut ended = false;
    // Four threads, as a live capture's are split: this one folds each receipt's ledger halves;
    // one links each step into the chain; one stores it, with the carried checkpoints; and one
    // applies the published steps' market halves to the market (intake::lane).
    let lane = publisher.hand_market_to_lane();
    let mut publication = publisher.publication();
    let to_lane = publication.local(STEP_QUEUE);
    let (to_publish, publishing) = mpsc::sync_channel::<Taken>(pool.width());
    let chain = thread::scope(|scope| -> Result<Option<[u8; 32]>> {
        let (to_store, storing_steps) = mpsc::sync_channel::<(Arc<Published>, Counted, Option<Vec<u8>>)>(pool.width());
        let publishing = scope.spawn(move || -> std::result::Result<(), String> {
            for Taken { receipt, outcome, count, carried } in publishing {
                let cut = outcome.transition.cut;
                let published = publication.publish(receipt, outcome).map_err(|err| format!("publish {cut}: {err}"))?;
                if to_store.send((published, count, carried)).is_err() {
                    break;
                }
            }
            publication.end_locals();
            Ok(())
        });
        let storing = scope.spawn(move || -> std::result::Result<Option<[u8; 32]>, String> {
            let mut chain = None;
            for (published, count, carried) in storing_steps {
                let cut = published.step.cut();
                store.append(&published, count).map_err(|err| format!("store {cut}: {err}"))?;
                if let Some(carried) = carried {
                    store.carry(&published.chain, &carried).map_err(|err| format!("carried checkpoint at {cut}: {err}"))?;
                }
                chain = Some(published.chain);
            }
            store.flush().map_err(|err| format!("flush the store: {err}"))?;
            Ok(chain)
        });
        let applying = &lane;
        let laning = scope.spawn(move || {
            while let Ok(published) = to_lane.recv() {
                applying.apply(&published.step.transition);
            }
            applying.end();
        });
        let folded = (|| -> Result<()> {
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
                let Some((env, pending)) = window.pop_front() else { return Ok(()) };
                if let Some(expected) = next {
                    passed += env.seq.0 - expected;
                }
                next = Some(env.seq.0 + 1);
                let (receipt, outcome) = publisher.take_predecoded_unpublished(&env, pending.wait());
                let count = Counted::of(publisher.fold().count(), &receipt);
                receipts += 1;
                if outcome.public {
                    public += 1;
                }
                if let Some(error) = &outcome.decode_error {
                    let entry = unread.entry(error.origin.clone()).or_insert_with(|| (0, error.detail.clone()));
                    entry.0 += 1;
                }
                let carried = match every {
                    Some(every) if receipts % every == 0 => {
                        let mut carried = Vec::new();
                        publisher.fold().carried(&mut carried).map_err(|elsewhere| format!("{elsewhere}"))?;
                        let census: Vec<String> = publisher.view().census().into_iter().map(|(name, count)| format!("{name}={count}")).collect();
                        println!(
                            "carried\t{}\t{receipts}\tseconds={:.1}\tresident_pages={}\t{}",
                            outcome.transition.cut,
                            started.elapsed().as_secs_f64(),
                            resident_pages(),
                            census.join("\t")
                        );
                        Some(carried)
                    }
                    Some(_) | None => None,
                };
                if to_publish.send(Taken { receipt, outcome, count, carried }).is_err() {
                    return Ok(());
                }
            }
        })();
        drop(to_publish);
        let published = publishing.join().map_err(|_| "the publication thread panicked")?;
        let chain = storing.join().map_err(|_| "the store's thread panicked")?;
        laning.join().map_err(|_| "the market lane panicked")?;
        folded?;
        published?;
        Ok(chain?)
    })?;
    // The full checkpoints are built from the store once the fold has ended and its state is
    // gone, as a live tape's checkpointer builds them: one copy of the state at a time.
    drop(publisher);
    drop(lane);
    let checkpoints = match every {
        Some(every) => advance(&dir, Some(blob_store), every, Keep::Every, &mut |built| {
            println!("checkpoint\t{}\tapplied={}\tseconds={:.1}", built.cut, built.applied, started.elapsed().as_secs_f64());
        })?
        .len(),
        None => 0,
    };
    println!("store\t{}", dir.display());
    println!("build\t{}", hex(&build));
    println!("mode\t{mode}");
    println!("receipts\t{receipts}\tpublic\t{public}\tpassed_over\t{passed}\tseconds\t{:.1}", started.elapsed().as_secs_f64());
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
