//! The fold of a tape, with the state's census beside the process's resident memory as it goes,
//! so whichever part of the state grows with memory shows by name.
//!
//!     state_census TAPE_DIR [blobs=DIR] [every=RECORDS]
//!
//! Every `every` records (and at the end) it prints the cut, the resident memory in pages, and
//! each map of the state with its size (`View::census`).
use std::path::Path;

use intake::Fold;
use tape::store::TapeReader;

/// The process's resident memory in pages: the second number of `/proc/self/statm`.
fn resident_pages() -> Result<u64, String> {
    let statm = std::fs::read_to_string("/proc/self/statm").map_err(|err| err.to_string())?;
    let resident = statm
        .split_whitespace()
        .nth(1)
        .ok_or("statm states no resident size")?;
    resident.parse::<u64>().map_err(|err| err.to_string())
}

fn report(fold: &Fold, records: u64) {
    let census = fold.view().census();
    let line: Vec<String> = census
        .iter()
        .filter(|(_, count)| *count > 0)
        .map(|(name, count)| format!("{name}={count}"))
        .collect();
    let resident = match resident_pages() {
        Ok(pages) => pages.to_string(),
        Err(reason) => format!("unread({reason})"),
    };
    println!(
        "records={records} cut={} resident_pages={resident} {}",
        fold.view().cut_u64(),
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
        if records.is_multiple_of(every) {
            report(&fold, records);
        }
    }
    report(&fold, records);
    Ok(())
}
