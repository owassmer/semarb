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
//! `ops_archive TAPE_DIR BLOB_DIR` writes the store of TAPE_DIR from its first record, with the
//! governing bodies its receipts name read from BLOB_DIR, and prints what it stored: the build, the
//! receipts, how many of them are public, the publisher's chain through the last, and every origin
//! with receipts the fold could not read, with how many and the first reason.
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
    let [tape, blobs] = args.as_slice() else {
        return Err("usage: ops_archive TAPE_DIR BLOB_DIR".into());
    };
    let tape = Path::new(tape);
    let (build, _) = tape::sha256::hash_file(&std::env::current_exe()?)?;
    let mut reader = TapeReader::open(tape)?.with_blob_dir(PathBuf::from(blobs));
    let mut publisher = Publisher::new(Fold::with_blob_store(reader.blob_store()));
    let mut store = Store::open(tape, &build, true)?;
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
    let (mut receipts, mut public) = (0u64, 0u64);
    let mut chain = None;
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
        let published = publisher.take_predecoded(&env, pending.wait())?;
        store.append(&published, intake::ops::Counted::of(publisher.fold().count(), &published.step.receipt))?;
        receipts += 1;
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
    println!("receipts\t{receipts}\tpublic\t{public}");
    match chain {
        Some(chain) => println!("chain\t{}", hex(&chain)),
        None => println!("chain\t-"),
    }
    for (origin, (count, first)) in unread {
        println!("unread\t{origin}\t{count}\t{first}");
    }
    Ok(())
}
