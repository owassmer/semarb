//! Canonical, idiomatic `std` world view for SemArb.
//!
//! Keeps `#![no_std]` `exact` small, pure, and 100% Lean-extracted while holding live order books,
//! top-of-book quotes, listings, parent-agreement inheritance, multi-asset windowed account
//! ledgers, determinations, external reports, and `--word` reserves in orthogonal `BTreeMap`s.

pub mod event;
pub mod state;
pub mod terms;

pub use event::{
    scoped_key, DispatchOutcome, Event, LevelOp, LevelUpdate, ReconciliationWindow, Stamp,
};
pub use state::{
    AccountKey, AccountLedger, Book, BookKey, FillRecord, ForecastRecord, Key, Listing,
    OrderRecord, PayoutFix, PostingRecord, ReportKey, ReportState, Reserve, ReserveKey, Served,
    TopQuote, View, Wanted, WordState,
};
pub use terms::{
    ContractSpecRule, EndpointDecision, FeeFormulaSpec, OrderEndpointConfig, OrderEndpointRule,
    OrderFeeFoldSpec, OrderTransport, RateSource, RebateSpec, RebateTiming, ResolvedVenueTerms,
    TermCitation, TermCondition, TermRole, TermScope, VenueTermRecord, VenueTermRule,
};
