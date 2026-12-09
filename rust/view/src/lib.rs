//! Canonical idiomatic `std` world state (`View`) and domain `Event`s.
//!
//! `view` depends solely on `#![no_std]` `exact`, sitting cleanly underneath `reading`, `latent`,
//! `codec`, `intake`, `desk`, and `capture`. Every financial calculation (cash conservation,
//! cumulative order fills, funding admission, worst-case loss room, payout worlds) calls `exact`
//! directly.

pub mod event;
pub mod state;

pub use event::{Event, Stamp};
pub use state::{
    AccountKey, AccountLedger, Book, FillRecord, ForecastRecord, Key, Listing, OrderRecord,
    PayoutFix, ReportState, Reserve, Served, View, Wanted, WordState,
};
