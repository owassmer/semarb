//! `pool_watch_rate TAPE BLOBS [END_SEQ]` folds a recorded tape's permanent records from its
//! first, as `pools` does, handing each step's transition to `capture::pools::PoolWatch` the way
//! the applier does after every step of a live capture, and says what that cost: the records,
//! the lines the watch told, the seconds the fold took and the seconds of them spent in the
//! watch, and for each cash ledger how often the conservation law's state was derived over the
//! whole ledger. It measures the applier's per-step work that `pools` leaves out.
use std::path::Path;
use std::time::{Duration, Instant};

use capture::pools::PoolWatch;
use intake::Fold;
use tape::blob::BlobStore;
use tape::store::TapeReader;

fn main() -> Result<(), String> {
    let mut args = std::env::args().skip(1);
    let usage = "pool_watch_rate TAPE BLOBS [END_SEQ]";
    let dir = args.next().ok_or(usage)?;
    let blobs = args.next().ok_or(usage)?;
    let end = match args.next() {
        Some(end) => Some(end.parse::<u64>().map_err(|_| format!("END_SEQ {end:?}"))?),
        None => None,
    };
    let mut reader =
        TapeReader::open_with_rolling_limit(Path::new(&dir), 0).map_err(|err| err.to_string())?;
    let mut fold = Fold::with_blob_store(BlobStore::new(blobs.into()));
    let mut watch = PoolWatch::default();
    let (mut records, mut told) = (0u64, 0u64);
    let mut watching = Duration::ZERO;
    let began = Instant::now();
    while let Some(env) = reader.read_next().map_err(|err| err.to_string())? {
        if end.is_some_and(|end| env.seq.0 >= end) {
            break;
        }
        records += 1;
        let taken = fold.take(&env);
        let at = Instant::now();
        let lines = watch.after(fold.view(), &taken.transition, true);
        watching += at.elapsed();
        told += u64::try_from(lines.len()).map_err(|err| err.to_string())?;
        if records % 1_000_000 == 0 {
            eprintln!(
                "pool_watch_rate: {records} records, seq {}, {:.1} s, watch {:.1} s",
                env.seq.0,
                began.elapsed().as_secs_f64(),
                watching.as_secs_f64()
            );
        }
    }
    println!(
        "records {records} told {told} seconds {:.1} watch_seconds {:.1}",
        began.elapsed().as_secs_f64(),
        watching.as_secs_f64()
    );
    // What the conservation law's state cost each ledger: the times it was derived over the
    // whole ledger, against the records it holds.
    for ledger in fold.view().accounts().values() {
        println!(
            "law {} {}: postings {} statements {} derived {}",
            ledger.origin,
            String::from_utf8_lossy(ledger.asset.id().code()),
            ledger.postings.len(),
            ledger.cash_attestations.len(),
            ledger.law.derived
        );
    }
    Ok(())
}
