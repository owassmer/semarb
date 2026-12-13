//! `corpus spool TAPE_DIR BLOB_DIR TAPE_ID SPOOL_DIR WORKERS`: decode one tape's public evidence, once,
//! reading governing bodies from the blob store at `BLOB_DIR` and folding its runs on `WORKERS` threads.
//! `corpus build BLOB_DIR OUT_DIR SPOOL_DIR...`: build one shard from the spools of the tapes it reads,
//! one per tape, and a blob store.
//! `corpus check OUT_DIR`: read a shard back whole and hold it to what it claims.

use std::path::{Path, PathBuf};

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.as_slice() {
        [command, tape, blobs, id, out, workers] if command == "spool" => match workers.parse::<usize>() {
            Ok(workers) if workers > 0 => {
                corpus::spool::write(Path::new(tape), Path::new(blobs), id, Path::new(out), workers)
            }
            Ok(_) | Err(_) => Err(format!("{workers}: workers is a count of threads, one or more")),
        },
        [command, blobs, out, spools @ ..] if command == "build" && !spools.is_empty() => {
            let spools: Vec<PathBuf> = spools.iter().map(PathBuf::from).collect();
            corpus::build(&spools, Path::new(blobs), Path::new(out))
        }
        [command, out] if command == "check" => corpus::check::check(Path::new(out)),
        _ => Err("usage: corpus spool TAPE_DIR BLOB_DIR TAPE_ID SPOOL_DIR WORKERS | corpus build BLOB_DIR OUT_DIR SPOOL_DIR... | corpus check OUT_DIR".to_owned()),
    };
    match result {
        Ok(report) => println!("{report:#}"),
        Err(why) => {
            eprintln!("corpus: {why}");
            std::process::exit(1);
        }
    }
}
