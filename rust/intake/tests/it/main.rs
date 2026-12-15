//! `intake`'s integration tests, one test binary. Each file here was its own binary, and
//! each compiled and linked every generic it used again; as modules of one crate they share
//! one compile. nextest still runs every test in its own process. A file added here is a
//! test only once it is declared below, and xtask's checks refuse a file that is not.

// Helpers shared by `ops` and `snapshot`, kept beside this directory.
#[path = "../common/mod.rs"]
mod common;

mod account_records;
mod accounts;
mod agreement_params;
mod book_lane;
mod book_reader;
mod books_resolve;
mod coinbase_futures_unit;
mod delivery;
mod history_coverage;
mod ibkr_first_fill;
mod ibkr_period_statement;
mod kalshi_first_fill;
mod ops;
mod pin_listing;
mod plane_fold;
mod planes;
mod open_listing;
mod rfq_close;
mod ring_forms;
mod snapshot;
mod tick_reader;
mod whole_set_single;
