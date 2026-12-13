//! `corpus spool TAPE_DIR TAPE_ID SPOOL_DIR WORKERS`: decode one tape's public evidence, once, folding its
//! runs on `WORKERS` threads.
//! `corpus build SPOOL_DIR BLOB_DIR OUT_DIR`: build one shard from one spool and a blob store.
//! `corpus check OUT_DIR`: read a shard back whole and hold it to what it claims.

use std::path::Path;

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let result = match args.as_slice() {
        [command, tape, id, out, workers] if command == "spool" => match workers.parse::<usize>() {
            Ok(workers) if workers > 0 => corpus::spool::write(Path::new(tape), id, Path::new(out), workers),
            Ok(_) | Err(_) => Err(format!("{workers}: workers is a count of threads, one or more")),
        },
        [command, spool, blobs, out] if command == "build" => corpus::build(Path::new(spool), Path::new(blobs), Path::new(out)),
        [command, out] if command == "check" => corpus::check::check(Path::new(out)),
        _ => Err("usage: corpus spool TAPE_DIR TAPE_ID SPOOL_DIR WORKERS | corpus build SPOOL_DIR BLOB_DIR OUT_DIR | corpus check OUT_DIR".to_owned()),
    };
    match result {
        Ok(report) => println!("{report:#}"),
        Err(why) => {
            eprintln!("corpus: {why}");
            std::process::exit(1);
        }
    }
}
