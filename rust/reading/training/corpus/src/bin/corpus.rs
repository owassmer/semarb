//! `corpus spool TAPE_DIR BLOB_DIR TAPE_ID SPOOL_DIR WORKERS`: decode one tape's public evidence, once,
//! reading governing bodies from the blob store at `BLOB_DIR` and folding its runs on `WORKERS` threads.
//! `corpus build BLOB_DIR OUT_DIR WORKERS BUCKETS SPOOL_DIR...`: build one shard from the spools of the
//! tapes it reads, one per tape, and a blob store, on `WORKERS` threads over `BUCKETS` parts.
//! `corpus follow TAPE_DIR BLOB_DIR TAPE_ID SPOOL_DIR WAIT_SECONDS`: follow a tape as it is written,
//! decoding each record once, sealing the spool each time the tape is read to its end, then waiting
//! `WAIT_SECONDS` and reading on.
//! `corpus check OUT_DIR`: read a shard back whole and hold it to what it claims.

use std::path::{Path, PathBuf};

fn count(word: &str, what: &str) -> Result<usize, String> {
    match word.parse::<usize>() {
        Ok(n) if n > 0 => Ok(n),
        Ok(_) | Err(_) => Err(format!("{word}: {what} is a count, one or more")),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.as_slice() {
        [command, tape, blobs, id, out, workers] if command == "spool" => count(workers, "workers")
            .and_then(|workers| corpus::spool::write(Path::new(tape), Path::new(blobs), id, Path::new(out), workers)),
        [command, blobs, out, workers, buckets, spools @ ..] if command == "build" && !spools.is_empty() => {
            let spools: Vec<PathBuf> = spools.iter().map(PathBuf::from).collect();
            count(workers, "workers").and_then(|workers| {
                count(buckets, "buckets")
                    .and_then(|buckets| corpus::build::build(&spools, Path::new(blobs), Path::new(out), workers, buckets))
            })
        }
        [command, tape, blobs, id, out, wait] if command == "follow" => count(wait, "the wait").and_then(|seconds| {
            let seconds = u64::try_from(seconds).map_err(|_| format!("{wait}: past 64 bits"))?;
            corpus::spool::follow(Path::new(tape), Path::new(blobs), id, Path::new(out), std::time::Duration::from_secs(seconds), None)
        }),
        [command, out] if command == "check" => corpus::check::check(Path::new(out)),
        _ => Err("usage: corpus spool TAPE_DIR BLOB_DIR TAPE_ID SPOOL_DIR WORKERS | corpus build BLOB_DIR OUT_DIR WORKERS BUCKETS SPOOL_DIR... | corpus follow TAPE_DIR BLOB_DIR TAPE_ID SPOOL_DIR WAIT_SECONDS | corpus check OUT_DIR".to_owned()),
    };
    match result {
        Ok(report) => println!("{report:#}"),
        Err(why) => {
            eprintln!("corpus: {why}");
            std::process::exit(1);
        }
    }
}
