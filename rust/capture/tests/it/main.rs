//! `capture`'s integration tests, one test binary. Each file here was its own binary, and
//! each compiled and linked every generic it used again; as modules of one crate they share
//! one compile. nextest still runs every test in its own process. A file added here is a
//! test only once it is declared below, and xtask's checks refuse a file that is not.

mod bus;
mod coinbase_cde_order;
mod fill_replay;
mod held_orders;
mod ibkr_paper_probe;
mod kalshi_demo_drill;
mod ops;
mod order_ipc;
mod pool_events;
mod run;
