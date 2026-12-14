//! Build the full checkpoints of an ops store from the store alone (`intake::ops::advance`), as
//! `capture checkpoint` builds a live store's, for a store whatever build wrote it: an archived
//! tape's (`ops_archive`) or a copy of a live one.
//!
//! `ops_advance STORE_DIR BLOB_DIR RECEIPTS newest|every` resumes the store's newest full
//! checkpoint (or the empty state) and writes one at each carried checkpoint RECEIPTS past the one
//! before it (`every`, keeping all), or at the newest carried checkpoint alone (`newest`). The
//! store must be in forms this build reads whole. It prints each checkpoint written, the stored
//! receipts applied to reach it and the time since the start, as each is written. Its peak memory
//! is measured from outside (`/usr/bin/time -v`), as any process's is.
use std::path::{Path, PathBuf};
use std::time::Instant;

use intake::ops::{advance, Keep};
use tape::blob::BlobStore;

/// The allocator capture folds with, so this tool's time and memory are capture's.
#[global_allocator]
static ALLOCATOR: mimalloc::MiMalloc = mimalloc::MiMalloc;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn main() -> Result<()> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let usage = "usage: ops_advance STORE_DIR BLOB_DIR RECEIPTS newest|every";
    let [store, blobs, every, keep] = args.as_slice() else {
        return Err(usage.into());
    };
    let every: u64 = every.parse().map_err(|_| format!("{every} is not a count of receipts"))?;
    let every = std::num::NonZeroU64::new(every).ok_or("RECEIPTS is one or more")?;
    let keep = match keep.as_str() {
        "newest" => Keep::Newest,
        "every" => Keep::Every,
        _ => return Err(usage.into()),
    };
    let started = Instant::now();
    let written = advance(Path::new(store), Some(BlobStore::new(PathBuf::from(blobs))), every, keep, &mut |built| {
        println!("checkpoint\t{}\tapplied\t{}\tseconds\t{:.1}", built.cut, built.applied, started.elapsed().as_secs_f64());
    })?;
    println!("written\t{}\tseconds\t{:.1}", written.len(), started.elapsed().as_secs_f64());
    Ok(())
}
