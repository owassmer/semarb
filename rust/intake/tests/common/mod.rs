//! The recorded tape the fold's controls read: the pinned prefix of the Ashburn operating tape of
//! 13 Dec (`operating_20261213T0105Z`), in the private store (`SEMARB_PRIVATE_EVIDENCE`).
//!
//! The prefix is the tape's first run whole and the start of its second. What costs in folding it
//! is IBKR's ForecastEx contract lists (`ibkr-public/rest/prediction/contract/list:*`, 10 to 40 ms
//! a page), which the first run sweeps at its start and again before it ends, and the
//! declarations and governing documents at each run's start; its TWS frames fold at about 0.05 ms.
//! The controls read the start of each run, as recorded: the declarations, the terms, the TWS
//! session and the first part of the sweep, then the second run's beginning. Every kind of receipt
//! the prefix holds is in it, at about a tenth of the folding of the whole.
//!
//! The prefix was copied without its rolling segments, so it holds no market records. The books
//! are read from a second tape: the first 20,000 receipts of Ashburn's tape-20261214T0037Z, ledger
//! and market records each in the segment class it was recorded in, closed by a `Stopped`
//! ([`excerpt`]). Inside its run the fold holds about 2,000 books and 245,000 levels.
use std::fs;

use tape::record::{Envelope, Record};
use tape::store::TapeReader;

/// Where the prefix is kept in the private store.
pub const PREFIX: &str = "operating-20261213T0105Z-prefix";
/// The first run's receipts read: it ends after them, as a run a crash stops ends.
pub const FIRST_RUN: usize = 1_500;
/// The second run's receipts read, from its `Began`.
pub const SECOND_RUN: usize = 700;

/// Where the excerpt with books is kept in the private store.
pub const EXCERPT: &str = "tape-20261214T0037Z-excerpt";

/// Every file of `name` in the private store, each held to its pin first.
fn pinned(name: &str) -> std::path::PathBuf {
    let dir = evidence::root().join(name);
    let listing = match fs::read_dir(&dir) {
        Ok(listing) => listing,
        Err(err) => panic!("{name} is not in the private store: {err}"),
    };
    let mut names: Vec<String> = listing
        .map(|entry| entry.expect("a directory entry").file_name().into_string().expect("a UTF-8 name"))
        .collect();
    names.sort();
    assert!(!names.is_empty(), "{} holds no files", dir.display());
    for file in &names {
        // Panics unless the file is pinned and its bytes are the pinned bytes.
        let _ = evidence::read(&format!("{name}/{file}"));
    }
    dir
}

/// The excerpt's receipts, all of them, market records included: one run, its `Began` first and
/// its `Stopped` last.
pub fn excerpt() -> Vec<Envelope> {
    let mut reader = TapeReader::open(&pinned(EXCERPT)).expect("open the excerpt");
    let mut records = Vec::new();
    while let Some(env) = reader.read_next().expect("read the excerpt") {
        records.push(env);
    }
    assert!(matches!(records.first().map(|env| &env.record), Some(Record::Began { .. })));
    assert!(matches!(records.last().map(|env| &env.record), Some(Record::Stopped { .. })));
    records
}

/// The first [`FIRST_RUN`] receipts of the prefix's first run and the first [`SECOND_RUN`] of its
/// second, each file of the prefix first held to its pin. The second run begins at position
/// [`FIRST_RUN`].
pub fn records() -> Vec<Envelope> {
    let dir = pinned(PREFIX);
    let mut reader = TapeReader::open_with_rolling_limit(&dir, 0).expect("open the prefix");
    let mut records = Vec::with_capacity(FIRST_RUN + SECOND_RUN);
    let mut second = false;
    while records.len() < FIRST_RUN + SECOND_RUN {
        let Some(env) = reader.read_next().expect("read the prefix") else { break };
        let began = matches!(env.record, Record::Began { .. });
        if began && !records.is_empty() {
            assert!(records.len() >= FIRST_RUN, "the prefix's first run is shorter than the controls read");
            second = true;
        }
        if second || records.len() < FIRST_RUN {
            records.push(env);
        }
    }
    assert!(second, "the prefix reaches its second run");
    assert_eq!(records.len(), FIRST_RUN + SECOND_RUN, "the prefix's second run is shorter than the controls read");
    assert!(matches!(records[FIRST_RUN].record, Record::Began { .. }));
    records
}
