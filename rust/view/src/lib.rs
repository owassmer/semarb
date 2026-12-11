//! Canonical, idiomatic `std` world view for SemArb.
//!
//! Keeps `#![no_std]` `exact` small, pure, and 100% Lean-extracted while holding live order books,
//! top-of-book quotes, listings, parent-agreement inheritance, identified acquisition obligations,
//! ordered issuer revision lineages, multi-asset windowed account ledgers, determinations,
//! orthogonal streams/official releases/lifecycle signals/clock truths, and `--word` reserves.

pub mod event;
pub mod fee;
pub mod liquidity;
mod order_cash;
mod order_inventory;
mod capital;
mod contract;
mod custody;
mod parameter_history;
mod position_basis;
mod retail;
mod settlement;
pub mod source;
pub mod source_text;
pub mod statement;
pub mod state;
pub mod terms;

pub use event::{
    scoped_key, AccountFact, DispatchOutcome, Event, LevelOp, LevelUpdate, LifecycleKind,
    PositionFact, ReconciliationWindow, RfqAction, Stamp, StatedValue, OrderSize,
};
pub use settlement::{SettlementCashApplication, SettlementOccurrence, SettlementPositionApplication};
pub use fee::{FeeAssessmentBasis, FeeAssessmentScope, RecordedFeeAssessment, ResolvedFeeTerms};
pub use capital::{CapitalAccountIdentity, BalanceComponentScope};
pub use contract::ResolvedContractTerms;
pub use custody::CustodyTransition;
pub use parameter_history::{AgreementTermsAt, AgreementTermsHistory, AgreementTermsObservation,
    AgreementTermsObservationRecord, HistoricalTermRevision};
pub use position_basis::PositionBasis;
pub use order_inventory::{NativeOrderInventory, OrderInventoryMember, OrderInventoryRecord};
pub use statement::{KeeperStatement, StatementAttribute, StatementCashTransaction, StatementClock, StatementName,
    StatementNode, StatementNodeKind, StatementQuantity, StatementRecord, StatementSpan};
pub use source::{
    ConservationObligation, ConservationRequirement, ConservationSubject, OccurrenceSource,
    AccountValue, BalanceComponent, BalanceComponentInventory, NativeAccountScope, IssuerTransferReceipt, FeePostingInputs, OrderFeeStatement, PostingInputs, QuotedCashTerms, QuotedCashBreakdown, IssuerTradeQuote, CustodyAccount, QuotedTrade, RetainedSourceDocument,
    MarketPositionStatement, WalletTradePosting,
    CustodyMovement, CustodyMovementKind, IssuerCustodyConversion,
    ExecutionFeeAssessment,
    OrderCashLeg, OrderCashLegKind, QuoteExecution, QuoteOrderCommitment,
    AgreementTermsRevision,
};
pub use state::{
    AccountKey, AccountLedger, AcquisitionGapSummary, AcquisitionObligation, BalanceComponentRecord, Book, BookKey,
    ClockTruth, FillRecord, ForecastRecord, Key, LifecycleRecord, Listing, NormativeConflict,
    ObligationKey, ObligationKind, OfficialReleaseState, OrderRecord, PayoutFix, PositionKey,
    PositionRecord, PostingRecord, ReleaseKey, ReleaseRevision, Reserve, ReserveKey, RfqRecord,
    SharedResourceKey, SourceArchiveUnavailable, SourceLineage, SourceResolution, SourceRevision,
    StreamTickKey, StreamTickState, TopQuote, View, WordState,
};
pub use terms::{
    BrokerageSessionSpec, CashHistorySpec, ContractDiscoveryQuery, ContractSpecRule,
    EndpointDecision, FeeFormulaSpec, FeedManifestSpec, FeedPriority, GoverningRootKind,
    GoverningRootSpec, OrderEndpointConfig,
    OrderEndpointRule, OrderFeeFoldSpec, OrderTransport, PaginationSpec, PostingFormulaSpec,
    RateQuotaSpec, RateSource, RebateSpec, RebateTiming, ResolvedVenueTerms, RestEndpointSpec,
    RequestParentSpec, TermRevisionHistorySpec, RestAcquisition, RestHostKind, SharedBookMirrorRule, SymbolExtractSpec, TermCitation, TermCondition, TermRole,
    TermScope, VenueTermRecord, VenueTermRule, WsAuthMode, WsStreamSpec, WsSubscribeGrammar,
};
