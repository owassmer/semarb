//! Canonical, idiomatic `std` world view for SemArb.
//!
//! Keeps `#![no_std]` `exact` small, pure, and 100% Lean-extracted while holding live order books,
//! top-of-book quotes, listings, parent-agreement inheritance, identified acquisition obligations,
//! ordered issuer revision lineages, multi-asset windowed account ledgers, determinations,
//! orthogonal streams/official releases/lifecycle signals/clock truths, and `--word` reserves.

pub mod event;
pub mod state;
pub mod terms;

pub use event::{
    scoped_key, DispatchOutcome, Event, LevelOp, LevelUpdate, LifecycleKind, ReconciliationWindow,
    RfqAction, Stamp, StatedValue,
};
pub use state::{
    AccountKey, AccountLedger, AcquisitionGapSummary, AcquisitionObligation, Book, BookKey,
    ClockTruth, FillRecord, ForecastRecord, Key, LifecycleRecord, Listing, NormativeConflict,
    ObligationKey, ObligationKind, OfficialReleaseState, OrderRecord, PayoutFix, PositionKey,
    PositionRecord, PostingRecord, ReleaseKey, ReleaseRevision, Reserve, ReserveKey, RfqRecord,
    SharedResourceKey, SourceArchiveUnavailable, SourceLineage, SourceResolution, SourceRevision,
    StreamTickKey, StreamTickState, TopQuote, View, WordState,
};
pub use terms::{
    BrokerageSessionSpec, CashHistorySpec, ContractDiscoveryQuery, ContractSpecRule,
    EndpointDecision, FeedManifestSpec, FeedPriority, FeeFormulaSpec, GoverningRootKind,
    GoverningRootSpec, OrderEndpointConfig,
    OrderEndpointRule, OrderFeeFoldSpec, OrderTransport, PaginationSpec, RateQuotaSpec,
    RateSource, RebateSpec, RebateTiming, ResolvedVenueTerms, RestEndpointSpec, RestHostKind,
    SharedBookMirrorRule, SymbolExtractSpec, TermCitation, TermCondition, TermRole, TermScope,
    VenueTermRecord, VenueTermRule, WsAuthMode, WsStreamSpec, WsSubscribeGrammar,
};
