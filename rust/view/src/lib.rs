//! Canonical, idiomatic `std` world view for SemArb.
//!
//! Keeps `#![no_std]` `exact` small, pure, and 100% Lean-extracted while holding live order books,
//! top-of-book quotes, listings, parent-agreement inheritance, identified acquisition obligations,
//! ordered issuer revision lineages, multi-asset windowed account ledgers, determinations,
//! orthogonal streams/official releases/lifecycle signals/clock truths, and `--word` reserves.

pub mod event;
pub mod source;
pub mod state;
pub mod terms;

pub use event::{
    scoped_key, AccountFact, PositionFact, DispatchOutcome, Event, LevelOp, LevelUpdate, LifecycleKind, ReconciliationWindow, Stamp,
};
pub use source::RetainedSourceDocument;
pub use state::{
    AccountKey, AccountLedger, AcquisitionGapSummary, AcquisitionObligation, Book, BookKey,
    ClockTruth, FillRecord, ForecastRecord, Key, LifecycleRecord, Listing, NormativeConflict,
    ObligationKey, ObligationKind, OfficialReleaseState, OrderRecord, PayoutFix, PostingRecord,
    ReleaseKey, ReleaseRevision, Reserve, ReserveKey, SourceArchiveUnavailable, SourceLineage,
    SourceResolution, SourceRevision, StreamTickKey, StreamTickState, TopQuote, View, WordState,
};
pub use terms::{
    ContractSpecRule, EndpointDecision, FeeFormulaSpec, OrderEndpointConfig, OrderEndpointRule,
    OrderFeeFoldSpec, OrderTransport, RateSource, RebateSpec, RebateTiming, ResolvedVenueTerms,
    TermCitation, TermCondition, TermRole, TermScope, VenueTermRecord, VenueTermRule,
};
