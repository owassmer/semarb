//! `chain TAPE BLOBS EVERY [UNTIL]` folds TAPE through one publisher, as capture's fold
//! publishes it, and prints the chain over every step at each multiple of EVERY receipts and
//! at the end (or at UNTIL). Two builds of the fold that print the same lines on a real tape
//! publish the same steps on it.
use std::env;
use std::path::Path;
use std::process::ExitCode;

use intake::bus::Publisher;
use intake::Fold;
use tape::blob::BlobStore;
use tape::store::TapeReader;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn run() -> Result<(), String> {
    let args: Vec<String> = env::args().skip(1).collect();
    let usage = "chain TAPE BLOBS EVERY [UNTIL]";
    let tape = args.first().ok_or(usage)?;
    let blobs = args.get(1).ok_or(usage)?;
    let every: u64 = args
        .get(2)
        .ok_or(usage)?
        .parse()
        .map_err(|_| "EVERY is a count of receipts")?;
    let until: Option<u64> = match args.get(3) {
        Some(text) => Some(text.parse().map_err(|_| "UNTIL is a count of receipts")?),
        None => None,
    };
    if every == 0 {
        return Err("EVERY is at least one receipt".to_owned());
    }
    let store = BlobStore::new(Path::new(blobs).to_path_buf());
    let mut publisher = Publisher::new(Fold::with_blob_store(store));
    let mut reader =
        TapeReader::open(Path::new(tape)).map_err(|err| format!("open the tape: {err}"))?;
    let mut taken = 0u64;
    while let Some(env) = reader
        .read_next()
        .map_err(|err| format!("read the tape at {:?}: {err}", reader.next_seq()))?
    {
        publisher
            .take(&env)
            .map_err(|err| format!("fold {:?}: {err}", env.seq))?;
        taken += 1;
        if taken.is_multiple_of(every) {
            println!("{taken} {}", hex(&publisher.chain()));
        }
        if until == Some(taken) {
            break;
        }
    }
    println!("end {taken} {}", hex(&publisher.chain()));
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(reason) => {
            eprintln!("chain: {reason}");
            ExitCode::FAILURE
        }
    }
}
