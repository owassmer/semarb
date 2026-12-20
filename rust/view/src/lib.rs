//! Canonical, idiomatic `std` world view for SemArb.
//!
//! Keeps `#![no_std]` `exact` small, pure, and 100% Lean-extracted while holding live order books,
//! top-of-book quotes, listings, parent-agreement inheritance, identified acquisition obligations,
//! ordered issuer revision lineages, multi-asset windowed account ledgers, determinations,
//! orthogonal streams/official releases/lifecycle signals/clock truths, and `--word` reserves.

pub mod custody;
pub mod market;
pub mod encoding;
pub mod event;
pub mod liquidity;
pub mod names;
pub mod release;
pub mod source;
pub mod state;
pub mod terms;
pub mod transition;

pub use custody::{CatalogReply, CatalogRequest, PinListing, Pinned, PinnedSource, PIN_LISTING_CHANNEL};
pub use event::{
    canonical_agreement_digest, canonical_listing_digest, declaration_key, scoped_key, AccountFact,
    CustodyScope, DispatchOutcome, Event, LevelOp, StandingDeclaration,
    LevelUpdate, LifecycleKind, OrderIntent, PositionBasis, PositionFact, PostingOrder, RfqAction,
    RfqDetails, RfqLegSelection, SettlementClaimInput, Stamp, StatedValue,
};
pub use source::{
    ConservationObligation, ConservationRequirement, ConservationSubject, OccurrenceSource,
    BlobRead, OrderFeeApplication, OrderFeeInputs, PostingInputs, RetainedSourceDocument,
};
pub use market::{
    decimal_units, q_at, Cell, Decimal64, Figure, Folded, Ladder, Lane, Market, OriginState, PreparedBooks, SocketBook, StreamBook,
    StreamBooks, Top, UnitsLadder,
};
pub use transition::{
    Act, ContingentParent, DecisionRef, Exercise, GuardSource, MarketRead, Op, OrderRequest,
    ParentFillOutcome, QuoteGuard, SemanticGuard, Transition, format_q_ratio, parse_q_ratio,
    scale_contingent_quantity,
};
pub use state::{
    AccountKey, AccountLedger, AccountTermKey, AcquisitionGapSummary, AcquisitionObligation,
    ClockTruth, FillRecord, ForecastRecord, Key, LifecycleRecord, Listing, ListingResolver,
    NormativeConflict, ObligationKey, ObligationKind, OfficialReleaseState, OrderRecord, PayoutFix,
    PoolCause, PositionKey, PositionRecord, PostingRecord, ReleaseKey, ReleaseRevision, Reserve,
    ReserveKey, Unexplained, held_order_client_key,
    RfqRecord, ScheduledTradingClose, SettlementClaimRecord, SharedResourceKey,
    SourceArchiveUnavailable, SourceLineage, SourceResolution, SourceRevision, StreamTickKey,
    StreamTickState, View, WordState,
};
pub use terms::{
    AssetExchange, ExchangeRule, BrokerageSessionSpec, CancelForm, CancelQuery, CapitalEnvironmentSpec, CashHistorySpec,
    CancelValue, ContractDiscoveryQuery, ConversionEndpointSpec, PeriodEnd, PeriodStart, RestingRewardSpec, TransferEndpointSpec, TransferSlot, CANCEL_SLOT_KEY,
    ContractSpecRule, EndpointDecision, FeeFormulaSpec, FeedManifestSpec, FeedPriority,
    GoverningRootKind, GoverningRootSpec, NtpServerSpec, OrderEndpointConfig, OrderEndpointRule, OrderFeeFoldSpec, QuoteForm,
    OrderTransport, PaginationSpec, PostingFormulaSpec, RateQuotaSpec, RateSource, RebateSpec,
    RebateTiming, ResolvedVenueTerms, RestEndpointSpec, RestHostKind, SharedBookMirrorRule,
    SymbolExtractSpec, TermCitation, TermCondition, TermRole, TermScope, TimeWindowQuery,
    VenueTermRecord, VenueTermRule, WsAuthMode, WsNumbered, WsStreamSpec, WsSubscribe,
};
