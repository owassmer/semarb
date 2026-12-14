//! The fold of a tape, with the state's census beside the process's resident memory as it goes,
//! so whichever part of the state grows with memory shows by name.
//!
//!     state_census TAPE_DIR [blobs=DIR] [every=RECORDS]
//!
//! Every `every` records (and at the end) it prints the cut, the resident memory, and each map
//! of the state with its size (`View::census`).
use std::path::Path;

use intake::Fold;
use tape::store::TapeReader;

fn resident_kib() -> u64 {
    std::fs::read_to_string("/proc/self/status")
        .ok()
        .and_then(|status| {
            status
                .lines()
                .find_map(|line| line.strip_prefix("VmRSS:"))
                .and_then(|rest| rest.split_whitespace().next()?.parse().ok())
        })
        .unwrap_or(0)
}

fn report(fold: &Fold, records: u64) {
    let census = fold.view().census();
    let line: Vec<String> = census
        .iter()
        .filter(|(_, count)| *count > 0)
        .map(|(name, count)| format!("{name}={count}"))
        .collect();
    println!(
        "records={records} cut={} rss_kib={} {}",
        fold.view().cut_u64(),
        resident_kib(),
        line.join(" ")
    );
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args().skip(1);
    let dir = args
        .next()
        .ok_or("usage: state_census TAPE_DIR [blobs=DIR] [every=RECORDS]")?;
    let (mut every, mut blobs) = (None, None);
    for arg in args {
        match arg.split_once('=') {
            Some(("every", text)) => every = Some(text.parse::<u64>()?),
            Some(("blobs", path)) => blobs = Some(std::path::PathBuf::from(path)),
            _ => return Err(format!("unread argument {arg:?}").into()),
        }
    }
    let every = every.ok_or("every=RECORDS: how often to report")?;
    let mut reader = TapeReader::open(Path::new(&dir))?;
    if let Some(blobs) = blobs {
        reader.set_blob_dir(blobs);
    }
    let mut fold = Fold::with_blob_store(reader.blob_store());
    let mut records = 0u64;
    while let Some(env) = reader.read_next()? {
        drop(fold.take(&env));
        records += 1;
        if records % every == 0 {
            report(&fold, records);
        }
    }
    report(&fold, records);
    Ok(())
}
