//! Canonical domain events emitted by typed venue/source decoders and folded into [`crate::View`].

use exact::conservation::{CoverageRequirement, HistoryCoverage, Occurrence, PostingTerm};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::Q;
use exact::schema::{BookExtent, BookLevel, Digest, FixBasis, Leg, Param, Side, SourceVersion};
use exact::unit::UnitSpec;

use crate::terms::VenueTermRecord;

/// Host receipt clock stamp accompanying each event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stamp {
    pub wall_ns: u64,
    pub monotonic_ns: u64,
}

/// A native order amount in its stated dimension. A quote budget and an executed base
/// quantity may belong to one order without being the same quantity or unit.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderSize {
    pub amount: Q,
    pub unit: UnitSpec,
}

impl OrderSize {
    pub fn in_asset(amount: Q, asset: Asset) -> Self {
        Self { amount, unit: UnitSpec::of(exact::unit::Dimension::Asset { asset },
            exact::unit::Denominator::One, exact::num::PosQ::one()) }
    }

    /// Native contract quantity names its instrument through the listing. A partial order
    /// message may omit the listing; the fold binds that field from the same native order.
    pub fn for_listing(amount: Q, listing: &Agreement) -> Self {
        Self::in_asset(amount, Asset::of(listing.id().clone()))
    }
}

/// Positive MECE level mutation semantics for an order-book update.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LevelOp {
    /// Signed additive change to resting quantity at `price` (e.g. Kalshi `orderbook_delta`).
    AddDelta,
    /// Absolute new resting quantity at `price`; `0` removes the level (e.g. Coinbase `l2_data`).
    SetLevel,
}

/// One price-level mutation within an atomic [`Event::BookUpdates`] frame batch.
#[derive(Clone, PartialEq, Eq)]
pub struct LevelUpdate {
    pub side: Side,
    pub price: Q,
    pub qty: Q,
    pub op: LevelOp,
}

/// Positive MECE lifecycle transition kind for an agreement, market, or event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum LifecycleKind {
    Created,
    Activated,
    Halted,
    Resumed,
    Closed,
    Finalized,
    CorporateAction,
}

/// Positive MECE request-for-quote (RFQ) lifecycle action.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RfqAction {
    Created,
    Deleted,
    QuoteCreated,
    QuoteAccepted,
    QuoteExecuted,
}

/// Positive MECE dispatch outcome for an [`Event::OrderDispatched`].
///
/// Only `PreSendRefused` and `VenueRejected` prove no order exposure exists at the venue;
/// `Accepted` and `WireUncertain` retain reserves until venue state resolves them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DispatchOutcome {
    PreSendRefused,
    Accepted,
    VenueRejected,
    WireUncertain,
}

/// Positive reconciliation-window state establishing the opening balance of an account ledger.
#[derive(Clone, PartialEq, Eq)]
pub enum ReconciliationWindow {
    /// Neither a complete genesis traversal nor a witnessed opening has been established yet.
    Unestablished,
    /// A recorded cursor traversal ended. This is acquisition progress and supplies no opening
    /// balance or inception assertion by itself.
    CompleteTraversal,
    /// Legacy explicitly asserted zero opening. New acquisition uses source-bound
    /// `AccountFact::InceptionCoverage`; receipt of an EOF frame never supplies this variant.
    CompleteFromGenesis,
    /// Witnessed opening balance at `effective_from`; postings strictly after `effective_from`
    /// reconcile against `opening`.
    FromWitnessedOpening {
        opening: Q,
        effective_from: Option<UtcInstant>,
    },
}

/// Positive account evidence consumed by the exact conservation kernel. Acquisition progress is
/// not a world fact: only the completed, source-supported coverage assertion enters here.
#[derive(Clone, PartialEq, Eq)]
pub enum AccountFact {
    StatementCashTransaction { transaction: Box<crate::statement::StatementCashTransaction> },
    NativeAccountScope { scope: Box<crate::source::NativeAccountScope> },
    IssuerTransferReceipt { receipt: Box<crate::source::IssuerTransferReceipt> },
    CustodyMovement { movement: Box<crate::source::CustodyMovement> },
    IssuerCustodyConversion { receipt: Box<crate::source::IssuerCustodyConversion> },
    ValueAttestation { value: Box<crate::source::AccountValue> },
    BalanceComponent { component: Box<crate::source::BalanceComponent> },
    BalanceComponentInventory { inventory: Box<crate::source::BalanceComponentInventory> },
    OrderFeeStatement { statement: Box<crate::source::OrderFeeStatement> },
    ExecutionFeeAssessment { assessment: Box<crate::source::ExecutionFeeAssessment> },
    CustodyAccount { identity: Box<crate::source::CustodyAccount> },
    QuoteOrderCommitment { commitment: Box<crate::source::QuoteOrderCommitment> },
    QuoteExecution { execution: Box<crate::source::QuoteExecution> },
    OrderCashLeg { leg: Box<crate::source::OrderCashLeg> },
    MarketPositionStatement {
        statement: Box<crate::source::MarketPositionStatement>,
    },
    IssuerTradeQuote { quote: Box<crate::source::IssuerTradeQuote> },
    QuotedTrade {
        trade: Box<crate::source::QuotedTrade>,
    },
    WalletTradePosting {
        posting: Box<crate::source::WalletTradePosting>,
    },
    FeePostingInputs {
        posting: Box<crate::source::FeePostingInputs>,
    },
    AttestationSource {
        source: SourceVersion,
    },
    /// Independently decoded occurrence inputs awaiting the applicable published formula.
    PostingInputs {
        posting: crate::source::PostingInputs,
    },
    /// Binds occurrence values to the retained native wire record, not merely its receipt time.
    OccurrenceSource {
        occurrence_id: u64,
        source: SourceVersion,
        record_id: String,
    },
    InceptionCoverage {
        /// Stable identity of this completed acquisition, scoped to `(origin, account, asset)`.
        /// The acquisition retains this identity across retries and restart; redelivery must
        /// never allocate a new identity from its receipt cut.
        completion_id: u64,
        required: Vec<CoverageRequirement>,
        observed: Vec<HistoryCoverage>,
        /// Tape cut of the keeper attestation whose history this coverage establishes.
        attestation_cut: u64,
        /// Retained governing scope, request/response lineage and bound keeper attestation.
        sources: Vec<SourceVersion>,
    },
    /// An occurrence is recorded independently of the keeper amount it is later compared with.
    Occurrence {
        occurrence: Occurrence,
    },
    /// Original published term, independently bound to its immutable governing source.
    PostingTerm {
        term: PostingTerm,
        source: SourceVersion,
    },
    /// The keeper cash posting's references to its cause and applicable published term.
    PostingCause {
        posting_id: String,
        occurrence_id: u64,
        term_id: u64,
        order_id: Option<String>,
    },
    /// Native cumulative execution statement retained independently of its interpretation.
    /// A canceled remainder is never a cumulative executed quantity.
    OrderStatement {
        order_id: String,
        client_order_id: String,
        terminal: bool,
        executed_quantity: Option<Q>,
        source: SourceVersion,
    },
    /// The matching engine canceled this remaining quantity. This closes future executable
    /// quantity only; it supplies neither lifetime executions nor complete cash postings.
    OrderCancellation {
        order_id: String,
        client_order_id: String,
        canceled_quantity: Q,
        effective_at: UtcInstant,
        source: SourceVersion,
    },
    /// A keeper's complete settlement record for an order: all its posting IDs and the remaining
    /// continuation requirement. A terminal order status alone must never emit this event.
    OrderPostingClosure {
        client_order_id: String,
        posting_ids: Vec<String>,
        remaining_debit: Q,
    },
}

/// Native instrument quantities belong to an account and instrument, independent of cash currency.
/// The inventory pins every constituent attestation by tape cut; coverage separately binds the
/// completed history to that inventory. An EOF packet alone establishes neither assertion.
#[derive(Clone, PartialEq, Eq)]
pub enum PositionFact {
    /// A complete issuer inventory attests that an omitted instrument has no holding. The
    /// source receipt is pinned explicitly because the proof may finish after the raw page.
    AbsentFromInventory {
        listing: Agreement,
        inventory_source: SourceVersion,
        source_cut: u64,
        source_stamp: Stamp,
    },
    PostingInputs {
        posting: crate::source::PostingInputs,
    },
    OccurrenceSource {
        occurrence_id: u64,
        source: SourceVersion,
        record_id: String,
    },
    Posting {
        listing: Agreement,
        posting_id: String,
        quantity: Q,
    },
    Attestation {
        listing: Agreement,
        quantity: Q,
    },
    Inventory {
        attestations: Vec<(Agreement, u64)>,
    },
    /// A historical issuer inventory interpreted when its governing scope becomes available.
    /// Original observation coordinates remain distinct from this evidence's later receipt.
    InventoryObserved {
        attestations: Vec<(Agreement, u64)>,
        inventory_source: SourceVersion,
        source_cut: u64,
        source_stamp: Stamp,
    },
    InceptionCoverage {
        required: Vec<CoverageRequirement>,
        observed: Vec<HistoryCoverage>,
        inventory_cut: u64,
        sources: Vec<SourceVersion>,
    },
    Occurrence {
        occurrence: Occurrence,
    },
    PostingTerm {
        term: PostingTerm,
        source: SourceVersion,
    },
    PostingCause {
        listing: Agreement,
        posting_id: String,
        occurrence_id: u64,
        term_id: u64,
    },
}

/// Venue-stated underlying measurement a determination rests on (e.g. Kalshi `expiration_value`),
/// retaining exact verbatim bytes alongside exact rational `Q` when the bytes parse as a decimal.
///
/// Unifying this stated value to its real-world underlying coordinate belongs strictly to `D3`
/// (System One) over the governing rule text — never to `codec` (zero fabricated world `Quantity`
/// or `UnitSpec` gauge, and never stored inside `ListingDeclared` constituting terms).
#[derive(Clone, PartialEq, Eq)]
pub struct StatedValue {
    pub text: String,
    pub value: Option<Q>,
}

/// One typed domain occurrence across every connected venue, external primary source, and desk act.
#[derive(Clone, PartialEq, Eq)]
pub enum Event {
    /// A venue or publisher declares a tradable listing with its governing parameters and legs.
    ListingDeclared {
        listing: Agreement,
        constituting_source: Source,
        params: Vec<Param>,
        legs: Vec<Leg>,
    },
    /// Shared governing terms on a parent agreement (e.g. Kalshi series or event) above listings.
    AgreementTerms {
        agreement: Agreement,
        params: Vec<Param>,
    },
    AgreementTermsRevision {
        agreement: Agreement,
        revision: Box<crate::source::AgreementTermsRevision>,
    },
    /// Source-observed current parameters. This does not state an effective-date interval.
    AgreementTermsObservation {
        agreement: Agreement,
        observation: Box<crate::AgreementTermsObservation>,
    },
    AgreementTermsHistory(Box<crate::AgreementTermsHistory>),
    /// Document-stated venue term record (fee formula, order fold, rebate, balance precision,
    /// least fill, contract spec, or order endpoints) carrying archived document SHA-256,
    /// verbatim passage, and effective dates.
    VenueTermDeclared(VenueTermRecord),
    /// Full L2 depth snapshot (`BookExtent::Full`) or top-of-book quote (`BookExtent::Top`).
    /// Full depth and top quotes occupy independent coordinates in `View` and never overwrite each
    /// other.
    BookSnapshot {
        origin: String,
        stream_id: u64,
        listing: Agreement,
        extent: BookExtent,
        bids: Vec<BookLevel>,
        asks: Vec<BookLevel>,
        sequence: Option<u64>,
    },
    /// Atomic batch of price-level updates belonging to one frame/sequence on a full L2 book.
    BookUpdates {
        origin: String,
        stream_id: u64,
        listing: Agreement,
        updates: Vec<LevelUpdate>,
        sequence: Option<u64>,
    },
    /// Public trade print on a listing.
    TradePrint {
        origin: String,
        listing: Agreement,
        side: Option<Side>,
        price: Q,
        qty: Q,
        trade_id: String,
    },
    /// Request-for-quote (RFQ) or quote lifecycle signal on a listing (Kalshi `communications`,
    /// PMUS `ws/private` `rfqEvent`, or REST RFQ polls). Public creations/deletions are rolling;
    /// accepted/executed quotes are permanent.
    RfqSignal {
        origin: String,
        listing: Agreement,
        rfq_id: String,
        action: RfqAction,
        side: Option<Side>,
        qty: Option<Q>,
        price: Option<Q>,
    },
    /// Official payout determination or settlement fix for a listing.
    Determination {
        listing: Agreement,
        value: Q,
        unit: UnitSpec,
        basis: Option<FixBasis>,
        label: String,
        preliminary: bool,
        /// Optional venue-stated underlying value supporting this determination (verbatim text +
        /// exact rational when decimal; categorical/sports markets carry `value: None`).
        stated_underlying: Option<StatedValue>,
    },
    /// Venue settlement-finality notice promoting an already-recorded preliminary determination to
    /// final (`preliminary = false`), e.g. Kalshi WS `market_lifecycle_v2` `"settled"`.
    SettlementFinalized { listing: Agreement },
    /// Continuous measurement stream tick (index/benchmark ticks such as CF Benchmarks, live
    /// sports scores/milestones with true measured values, physical/sensor streams). Orthogonal to
    /// periodic official releases and lifecycle transitions.
    StreamTick {
        party: Party,
        quantity: Quantity,
        stream_label: String,
        value: Q,
        unit: UnitSpec,
        valid_at: Option<UtcInstant>,
    },
    /// Authoritative periodic official release (e.g. BLS CPI, NWS observation, SEC filing) with
    /// explicit `period` and `revision_seq` (`0` = first print, `1+` = subsequent revision) so
    /// payout laws distinguishing first-release vs. revised values stay exact.
    OfficialRelease {
        party: Party,
        quantity: Quantity,
        period: String,
        value: Q,
        unit: UnitSpec,
        revision_seq: u32,
        published_at: Option<UtcInstant>,
        valid_at: Option<UtcInstant>,
    },
    /// Contract, market, or event lifecycle transition (created, activated, halted, resumed,
    /// closed, finalized, corporate action). `Halted`, `Closed`, and `Finalized` immediately
    /// invalidate live resting books for `target`.
    LifecycleSignal {
        origin: String,
        target: Agreement,
        kind: LifecycleKind,
        detail: String,
        effective_at: Option<UtcInstant>,
    },
    /// Authoritative time-authority reading (e.g. Cloudflare NTPv4) carrying explicit wall-clock
    /// offset and round-trip uncertainty bound (`±uncertainty_ns`).
    ClockReading {
        authority: Party,
        server_utc: UtcInstant,
        offset_ns: Option<i64>,
        uncertainty_ns: Option<u64>,
    },
    /// Keeper balance attestation on explicit orthogonal accounting coordinates.
    /// Each venue populates only the coordinates it actually states (`None` = unstated).
    BalanceAttested {
        origin: String,
        account: String,
        asset: Asset,
        total_cash: Option<Q>,
        available: Option<Q>,
        hold: Option<Q>,
        net_liquidation: Option<Q>,
    },
    /// Keeper instrument position attestation for `(origin, account, listing)` at exact rational
    /// quantity, optional valuation currency, cost basis, and separate realized/unrealized PnL.
    PositionAttested {
        origin: String,
        account: String,
        asset: Option<Asset>,
        listing: Agreement,
        qty: Q,
        cost_basis: Option<Q>,
        realized_pnl: Option<Q>,
        unrealized_pnl: Option<Q>,
    },
    /// One signed cash posting (fill debit/credit, fee, settlement, rebate, deposit, withdrawal).
    CashPosting {
        origin: String,
        account: String,
        asset: Asset,
        posting_id: String,
        amount: Q,
        kind: String,
        effective_at: Option<UtcInstant>,
    },
    /// Account evidence retained on the same logical timeline as postings and attestations.
    AccountEvidence {
        origin: String,
        account: String,
        asset: Asset,
        fact: AccountFact,
    },
    /// A keeper's original report, with its own account, report scope, and native clocks.
    /// Historical statement values never become current balances merely upon receipt.
    AccountStatement {
        origin: String,
        account: String,
        statement: Box<crate::KeeperStatement>,
    },
    /// A completed native current-order traversal, retaining its original observation
    /// interval and exact account members. Local pending submissions remain separate.
    OrderInventory {
        origin: String,
        account: String,
        inventory: Box<crate::NativeOrderInventory>,
    },
    /// Private native position evidence. No cash quote currency is inferred or required.
    PositionEvidence {
        origin: String,
        account: String,
        fact: PositionFact,
    },

    /// Establishes one balance-affecting stream's coverage of a reconciliation window (e.g.
    /// cursor-to-EOF genesis traversal or witnessed opening) for `(origin, account, asset)`.
    /// Reconciliation activates only once EVERY stream in `required_streams` has completed for the
    /// same window basis.
    HistoryWindow {
        origin: String,
        account: String,
        asset: Asset,
        stream: String,
        required_streams: Vec<String>,
        window: ReconciliationWindow,
    },
    /// One confirmed execution fill on an order in an explicit quote/settlement `asset`.
    Fill {
        origin: String,
        account: String,
        asset: Asset,
        listing: Agreement,
        order_id: String,
        trade_id: String,
        side: Side,
        price: Q,
        qty: Q,
        fee: Q,
    },
    /// Authoritative order state update from a venue in an explicit quote/settlement `asset`.
    OrderState {
        origin: String,
        account: String,
        asset: Asset,
        listing: Agreement,
        order_id: String,
        client_order_id: String,
        side: Side,
        /// Explicit native intent/price-field coordinates. A partial status may omit them;
        /// directional side alone does not supply a missing native intent.
        context: Vec<(String, String)>,
        limit: Q,
        size: OrderSize,
        filled: Option<OrderSize>,
        terminal: bool,
        status: String,
    },
    /// An issuer served exact bytes/digest of a governing source document, carrying explicit
    /// publication/effective timestamps, version tag, and amendment-supersedes lineage so legal
    /// precedence never depends on fetch order.
    SourceServed {
        source: Source,
        digest: Digest,
        version_tag: Option<String>,
        published_at: Option<UtcInstant>,
        effective_at: Option<UtcInstant>,
        supersedes: Option<Digest>,
        content_type: Option<String>,
        body: Option<Vec<u8>>,
        /// Declared byte length of an immutable content-addressed blob stored under `digest`.
        body_len: Option<u64>,
        /// True strictly once the fold verifies the content-addressed blob's SHA-256 and
        /// declared `body_len` (false until verified on disk).
        body_stored: bool,
    },
    /// Genuine external-world unavailability explicitly returned by an issuer archive (e.g. HTTP
    /// 404/410), kept strictly distinct from unfetched pipeline obligations.
    SourceUnavailable {
        source: Source,
        status_code: u16,
        detail: String,
        observed_utc: Option<UtcInstant>,
    },
    /// Operator maintenance state transition invalidating open books on that origin.
    Maintenance { origin: String, active: bool },
    /// Operator authorization word binding the worst-case loss cap for a live run (immutable once
    /// established).
    WordStated {
        bound_asset: Asset,
        bound_loss: Q,
        acting: Vec<String>,
    },
    /// Durable order intent recorded (`F_FULLFSYNC`) before leaving the wire.
    OrderSubmitted {
        client_order_id: String,
        origin: String,
        account: String,
        asset: Asset,
        worst_debit: Q,
        worst_loss: Q,
    },
    /// Outcome recorded after attempting or withholding an `OrderSubmitted`.
    OrderDispatched {
        client_order_id: String,
        origin: String,
        account: String,
        outcome: DispatchOutcome,
    },
    /// Prospective forecast recorded strictly before the listing's settlement determination,
    /// carrying `model_training_cut` (`<= cut`) so future-trained models cannot score retroactively.
    ForecastIssued {
        cut: u64,
        model_training_cut: u64,
        weights_sha256: [u8; 32],
        listing: Agreement,
        probabilities: Vec<Q>,
    },
}

/// Ordered byte key for indexing `exact::name::Scoped` identifiers in `BTreeMap`s.
pub fn scoped_key(id: &Scoped) -> (Vec<u8>, Vec<u8>) {
    (id.registry().to_vec(), id.code().to_vec())
}

impl Event {
    /// Whether this domain event carries permanent account, custody, provenance, determination,
    /// settlement, lifecycle, clock, or authoritative observation state that MUST never be dropped
    /// by rolling market-data retention.
    ///
    /// Only transient order-book snapshots/deltas (`BookSnapshot`, `BookUpdates`) and public trade
    /// prints (`TradePrint`) are rolling-eligible, and even those are promoted verbatim if pinned
    /// as evidence by any permanent decision, forecast, or order.
    pub fn is_permanent(&self) -> bool {
        match self {
            Event::BookSnapshot { .. } | Event::BookUpdates { .. } | Event::TradePrint { .. } => {
                false
            }
            Event::RfqSignal { action, .. } => {
                matches!(action, RfqAction::QuoteAccepted | RfqAction::QuoteExecuted)
            }
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AgreementTermsRevision { .. }
            | Event::AgreementTermsObservation { .. }
            | Event::AgreementTermsHistory(_)
            | Event::VenueTermDeclared(_)
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. }
            | Event::AccountStatement { .. }
            | Event::OrderInventory { .. }
            | Event::PositionEvidence { .. }
            | Event::HistoryWindow { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => true,
        }
    }
}
