//! Canonical domain events emitted by typed venue/source decoders and folded into [`crate::View`].

use exact::conservation::{Occurrence, PostingTerm};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::{Mag, Q};
use exact::schema::{BookExtent, BookLevel, Digest, FixBasis, Leg, Param, Side, SourceVersion};
use exact::unit::UnitSpec;

use crate::terms::VenueTermRecord;

/// Host receipt clock stamp accompanying each event.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Stamp {
    pub wall_ns: u64,
    pub monotonic_ns: u64,
}

/// Figures stated for one position in its attested currency. An entry
/// price per underlying unit, a broker average cost per contract, and the
/// principal still attached to the whole position have different units.
/// The remaining position fee and total fees paid are separate figures.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct PositionBasis {
    pub principal: Option<Q>,
    pub average_cost: Option<Q>,
    pub entry_price: Option<Q>,
    pub position_fee_cost: Option<Q>,
    pub fees_paid: Option<Q>,
}

/// Original four-way order intent distinguishing long-side vs. short-side open/close actions
/// (`BUY_LONG`, `SELL_LONG`, `BUY_SHORT`, `SELL_SHORT`) rather than collapsing buying NO
/// (`BuyShort`) and selling existing YES (`SellLong`) into two-way `Side::Sell`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum OrderIntent {
    /// Buy long (YES / base) exposure; cash debit.
    BuyLong,
    /// Sell long (YES / base) exposure (close long or open short YES); cash credit.
    SellLong,
    /// Buy short (NO / inverse) exposure; cash debit of NO price (`F - yes_price`).
    BuyShort,
    /// Sell short (NO / inverse) exposure (close long NO); cash credit of NO price (`F - yes_price`).
    SellShort,
}

impl OrderIntent {
    /// YES-normalized order-book / net-position direction corresponding to this intent.
    pub const fn yes_side(self) -> Side {
        match self {
            OrderIntent::BuyLong | OrderIntent::SellShort => Side::Buy,
            OrderIntent::SellLong | OrderIntent::BuyShort => Side::Sell,
        }
    }

    /// Map a two-way spot/single-contract side (`Buy` / `Sell`) into its native long-side intent.
    pub const fn from_two_way_side(side: Side) -> Self {
        match side {
            Side::Buy => OrderIntent::BuyLong,
            Side::Sell => OrderIntent::SellLong,
        }
    }

    /// True when the intent acts on the short (NO / inverse) claim leg.
    pub const fn is_short_leg(self) -> bool {
        matches!(self, OrderIntent::BuyShort | OrderIntent::SellShort)
    }

    /// True when the intent opens/increases exposure via a purchase (`BuyLong` or `BuyShort`).
    pub const fn is_buy(self) -> bool {
        matches!(self, OrderIntent::BuyLong | OrderIntent::BuyShort)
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

/// One leg selected inside a combinatorial RFQ or multi-leg quote (e.g., Kalshi MVE
/// `mveSelectedLegs` / `RfqBatchCreated` legs or PMUS `comboLegs`).
#[derive(Clone, PartialEq, Eq)]
pub struct RfqLegSelection {
    pub event_id: Option<String>,
    pub market_id: String,
    /// Scoped child [`Agreement`] in the venue's native market registry (`Some(...)` whenever
    /// decoded from a venue codec so consumers never synthesize venue registry strings).
    pub listing: Option<Agreement>,
    /// Selected outcome side (`Side::Buy` = YES / long, `Side::Sell` = NO / short, `None` if absent).
    pub side: Option<Side>,
    /// Stated YES settlement value when already fixed/published on the wire.
    pub yes_settlement_value: Option<Q>,
}

/// Lossless venue-agnostic combinatorial and quote metadata attached to [`Event::RfqSignal`].
///
/// Explicitly separates total spend budgets (`target_cost`) from unit prices, preserves `Some(0)`
/// vs `None` (`allowed_leg_misses`), preserves explicit `target_cost_excludes_fees` (`Some(true)`
/// / `Some(false)` distinct from `None` when omitted on SBE), preserves distinct `quote_id`
/// alongside `rfq_id`, and carries native/send timestamps with zero private cash inputs.
#[derive(Clone, Default, PartialEq, Eq)]
pub struct RfqDetails {
    pub quote_id: Option<String>,
    pub tick_size: Option<Q>,
    pub confirmation_deadline: Option<UtcInstant>,
    pub execution_deadline: Option<UtcInstant>,
    pub batch_id: Option<String>,
    pub batch_child_index: Option<u32>,
    pub collection_id: Option<String>,
    pub allowed_leg_misses: Option<u8>,
    pub legs: Vec<RfqLegSelection>,
    pub target_cost: Option<Q>,
    /// Explicit fee-inclusion mode for `target_cost` (`Some(true)` = principal-only with taker
    /// fees charged on top; `Some(false)` = target cost caps principal + fees; `None` = omitted
    /// by the wire schema such as Kalshi SBE `bc790e31`).
    pub target_cost_excludes_fees: Option<bool>,
    pub yes_bid: Option<Q>,
    pub yes_qty: Option<Q>,
    pub no_bid: Option<Q>,
    pub no_qty: Option<Q>,
    /// The quote creator's order. The requester has a distinct order.
    pub order_id: Option<String>,
    pub requester_order_id: Option<String>,
    pub client_order_id: Option<String>,
    pub native_ts: Option<UtcInstant>,
    pub sending_ts: Option<UtcInstant>,
    pub subaccount: Option<i64>,
}

/// Positive MECE request-for-quote (RFQ) lifecycle action.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RfqAction {
    Created,
    Deleted,
    QuoteCreated,
    QuoteAccepted,
    QuoteExecuted,
    QuoteConfirmed,
    QuoteDeleted,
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

/// Boxed payload for [`AccountFact::SettlementClaim`] keeping `AccountFact` and `Event` small.
#[derive(Clone, PartialEq, Eq)]
pub struct SettlementClaimInput {
    pub occurrence_id: u64,
    pub record_id: String,
    pub posting_id: String,
    pub listing: Agreement,
    pub before_quantity: Q,
    pub after_quantity: Q,
    pub yes_payout: Q,
    pub no_payout: Q,
    pub resolution_side: String,
    pub effective_at: Option<UtcInstant>,
    pub stated_cash_amount: Option<Q>,
}

/// A completed wallet transfer identifies its own posting and order. It
/// need not identify a particular execution within the order.
#[derive(Clone, PartialEq, Eq)]
pub struct WalletLeg {
    pub order_id: String,
    pub listing: Agreement,
    pub side: Side,
    pub price: Q,
    pub commission: Q,
}

/// Positive account evidence consumed by the exact conservation kernel. Acquisition progress is
/// not a world fact: only the completed, source-supported coverage assertion enters here.
#[derive(Clone, PartialEq, Eq)]
pub enum AccountFact {
    /// Obligations in this clearing account can consume the reporting pool.
    Recourse {
        origin: String,
        account: String,
        asset: Asset,
    },
    PhysicalFill {
        trade_id: String,
        base: Asset,
        quote_sized: bool,
    },
    WalletLeg {
        posting_id: String,
        leg: WalletLeg,
    },
    AttestationSource {
        source: SourceVersion,
    },
    /// Independently decoded occurrence inputs awaiting the applicable published formula.
    PostingInputs {
        posting: crate::source::PostingInputs,
    },
    /// Execution-prefix inputs for a fee whose published law depends on prior order fills.
    OrderFeeInputs(Box<crate::source::OrderFeeInputs>),
    /// A native posting names a fill and order. This is an identity edge,
    /// never an assertion that the fee schedule or amount is correct.
    ExecutionPosting {
        order_id: String,
        trade_id: String,
        posting_id: String,
    },
    /// A commission reported independently of execution, possibly before it.
    /// No commission is known until its own cash posting is present.
    SeparateCommission {
        trade_id: String,
        posting_id: String,
    },
    /// A session-local cancellation address is not a permanent keeper identity.
    OrderAddress {
        order_id: String,
        api_client: String,
        address: String,
    },
    /// Binds occurrence values to the retained native wire record, not merely its receipt time.
    OccurrenceSource {
        occurrence_id: u64,
        source: SourceVersion,
        record_id: String,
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
    /// The matching engine canceled this remaining quantity. This closes future executable
    /// quantity only; it supplies neither lifetime executions nor complete cash postings.
    OrderCancellation {
        order_id: String,
        client_order_id: String,
        canceled_quantity: Q,
        effective_at: UtcInstant,
        source: SourceVersion,
    },
    /// An order the venue states open in the account, which no submission on the tape names
    /// (one the desk entered before this tape began, or one entered elsewhere): custody holds it
    /// as the venue states it (ACCEPTANCE B2). Its bounds are the gate's own for its remaining
    /// quantity at its limit, so its hold is reserved, it can be cancelled, and it is released by
    /// the same closure as an order the desk sent. It is not the desk's submission.
    HeldOrder {
        client_order_id: String,
        order_id: String,
        order_intent: OrderIntent,
        listing: Agreement,
        qty: Q,
        adopted_filled: Q,
        limit: Q,
        worst_debit: Q,
        worst_loss: Q,
    },
    /// A keeper's complete settlement record for an order: all its posting IDs and the remaining
    /// continuation requirement. A terminal order status alone must never emit this event.
    OrderPostingClosure {
        client_order_id: String,
        posting_ids: Vec<String>,
        remaining_debit: Q,
    },
    /// Authoritative settlement/resolution notice binding a discharged claim (`before_quantity ->
    /// after_quantity`), its YES/NO payout rates, and retained occurrence identity to its cash
    /// application. When `stated_cash_amount` is `None` (e.g. PMUS `PositionResolution`, which
    /// states only position discharge and no cash field), cash is applied strictly once the
    /// account's causal fill intents establish the exact `(yes_claim, no_claim)` discharged.
    SettlementClaim(Box<SettlementClaimInput>),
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
    /// The receipt states the account's whole set of positions itself: the listed instruments,
    /// each as this receipt attests it, and no other. An inventory pinned to this receipt.
    WholeInventory {
        listings: Vec<Agreement>,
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

/// A posting's place in the order a venue states for the postings of one stream.
#[derive(Clone, PartialEq, Eq)]
pub enum PostingOrder {
    /// The venue numbers the stream's postings.
    Numbered { stream: String, number: Mag },
    /// The venue states the balance before and after each posting, so a posting follows the
    /// one whose after is its before.
    Chained { before: Q, after: Q },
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
    /// Strictly public market/contract metadata; private account quantities MUST use
    /// [`Event::AccountTerms`].
    AgreementTerms {
        agreement: Agreement,
        params: Vec<Param>,
    },
    /// Account-private terms or keeper metadata (per-account fee tiers, shard balances, rate
    /// allowances, order-group limits, margin windows/sweeps, hypothetical margin previews, and
    /// per-account event exposures). Stored strictly in private `View::account_terms` keyed by
    /// `(origin, account, scope)` — NEVER merged into public `View::agreements` or
    /// `View::resolved_listing()`, and carrying zero predictive subjects in `latent`.
    AccountTerms {
        /// A complete publication withdraws omitted quantities. Incremental
        /// callbacks amend only the quantities they carry.
        replace_scope: bool,
        origin: String,
        account: String,
        scope: Agreement,
        params: Vec<Param>,
    },
    /// Account-private lifecycle transition (e.g. Kalshi / Kalshi Margin `order_group_updates`).
    /// Stored strictly in private `View::account_lifecycles`, NEVER in public
    /// `View::lifecycle_signals`, and carrying zero predictive subjects in `latent`.
    AccountLifecycle {
        origin: String,
        account: String,
        target: Agreement,
        kind: LifecycleKind,
        detail: String,
        effective_at: Option<UtcInstant>,
    },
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
        /// Exchange-native execution timestamp when published on the wire (`None` if omitted).
        event_ts: Option<UtcInstant>,
        /// Exchange gateway sending timestamp when published on the wire (`None` if omitted).
        sending_ts: Option<UtcInstant>,
    },
    /// Request-for-quote (RFQ) or quote lifecycle signal on a listing (Kalshi `communications`,
    /// PMUS `ws/private` `rfqEvent`, or REST RFQ polls). Every RFQ frame reaches custody, which
    /// binds a quote of ours to the RFQ it answers, so it is kept like every custody record.
    RfqSignal {
        origin: String,
        listing: Agreement,
        rfq_id: String,
        action: RfqAction,
        side: Option<Side>,
        qty: Option<Q>,
        price: Option<Q>,
        details: Option<Box<RfqDetails>>,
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
    /// Each venue populates only the coordinates it actually states (`None` = unstated):
    /// `total_cash` is the cash before anything the venue holds against it, `available` what the
    /// venue says may be used after its holds, and `hold` what the venue says it holds. A figure
    /// the venue states net of its holds is `available`, never `total_cash`.
    BalanceAttested {
        origin: String,
        account: String,
        asset: Asset,
        total_cash: Option<Q>,
        available: Option<Q>,
        hold: Option<Q>,
        net_liquidation: Option<Q>,
        /// The venue's instant for these figures, at the resolution it states it: when it read
        /// them, or when they last changed. `None` where the venue states no instant.
        as_of: Option<UtcInstant>,
        /// The last posting these figures include, by its `posting_id`, where the venue names it.
        includes: Option<String>,
        /// Every other figure the venue states with these, by name.
        params: Vec<Param>,
    },
    /// Keeper instrument position attestation for `(origin, account, listing)` at exact rational
    /// quantity, optional valuation currency, cost basis, and separate realized/unrealized PnL.
    PositionAttested {
        origin: String,
        account: String,
        asset: Option<Asset>,
        listing: Agreement,
        qty: Q,
        basis: PositionBasis,
        realized_pnl: Option<Q>,
        unrealized_pnl: Option<Q>,
    },
    /// One signed cash posting (fill debit/credit, fee, settlement, rebate, deposit, withdrawal).
    /// `effective_at` is when the posting changed the balance (its booking instant), as the
    /// venue states it.
    CashPosting {
        origin: String,
        account: String,
        asset: Asset,
        posting_id: String,
        amount: Q,
        kind: String,
        effective_at: Option<UtcInstant>,
        /// Where the venue orders the postings of a stream, this posting's place in that order.
        /// `None` where the stream states no order.
        order: Option<PostingOrder>,
    },
    /// Account evidence retained on the same logical timeline as postings and attestations.
    AccountEvidence {
        origin: String,
        account: String,
        asset: Asset,
        fact: AccountFact,
    },
    /// Private native position evidence. No cash quote currency is inferred or required.
    PositionEvidence {
        origin: String,
        account: String,
        fact: PositionFact,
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
        intent: OrderIntent,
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
        intent: OrderIntent,
        limit: Q,
        qty: Q,
        filled: Option<Q>,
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
    /// Private account-scoped documentary evidence (e.g. authenticated raw venue frames or
    /// private history request/response artifacts) retained strictly for custody & conservation
    /// provenance. Stored in `View::account_evidence_lineages()`, completely isolated from public
    /// governing `View::source_lineages()`, `View::source_resolution()`, `reading::Corpus`, and
    /// `rust/latent` predictive heads (`Subject::of_event = []`).
    AccountSourceServed {
        origin: String,
        account: String,
        source: Source,
        digest: Digest,
        body: Option<Vec<u8>>,
        body_len: Option<u64>,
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
    /// The operator's standing mandate, naming the origins the desk acts on.
    WordStated { acting: Vec<String> },
    /// Durable order intent recorded (`F_FULLFSYNC`) before leaving the wire, carrying exact
    /// original order intent, listing, wire-body digest/length, and retained governing term
    /// revisions so the projected reserve preserves its full cumulative debit cap provenance.
    OrderSubmitted {
        client_order_id: String,
        origin: String,
        account: String,
        asset: Asset,
        worst_debit: Q,
        worst_loss: Q,
        order_intent: Option<OrderIntent>,
        listing: Option<Agreement>,
        body_sha256: Option<Digest>,
        body_bytes: u64,
        governing_term_sources: Vec<SourceVersion>,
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
        listing: Agreement,
        probabilities: Vec<Q>,
    },
}

impl Event {
    /// The entity whose standing declaration this event is, and a digest of everything the
    /// event says: `None` for an event that is not a declaration (a book, a print, an account
    /// fact). Two events with the same entity and digest say the same thing, so recording the
    /// second adds nothing. The digest is over the event's whole byte form, which states every
    /// field, so a field added to a declaration changes its digest without anyone remembering
    /// to include it.
    pub fn declares(&self) -> Option<(Vec<u8>, [u8; 32])> {
        let (kind, id) = match self {
            Event::ListingDeclared { listing, .. } => (b'L', listing.id()),
            Event::AgreementTerms { agreement, .. } => (b'A', agreement.id()),
            Event::Determination { listing, .. } => (b'D', listing.id()),
            Event::LifecycleSignal { target, .. } => (b'S', target.id()),
            Event::VenueTermDeclared(_)
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::OrderState { .. }
            | Event::Fill { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::ForecastIssued { .. } => return None,
        };
        let entity = declaration_key(kind, id);
        Some((entity, self.declaration_digest()))
    }

    /// SHA-256 digest of this event's canonical byte encoding, used by [`Self::declares`] and
    /// unchanged-declaration elision without recomputing [`declaration_key`].
    pub(crate) fn declaration_digest(&self) -> [u8; 32] {
        use crate::encoding::Encoded;
        use sha2::Digest as _;
        let mut said = Vec::new();
        self.encode(&mut said);
        sha2::Sha256::digest(&said).into()
    }

    /// Canonical order- and duplicate-invariant SHA-256 digest of governing declaration fields for
    /// [`crate::SemanticGuard`] verification (`ListingDeclared` and `AgreementTerms`). Keeps the
    /// last value per `(registry, code)` parameter key (matching `View` upsert semantics) and
    /// sorts canonically by `(registry, code)` so wire param reordering or duplicate keys never
    /// spuriously breach a live guard while any governing field edit flips the digest fail-closed.
    pub fn semantic_guard_digest(&self) -> Option<(Vec<u8>, [u8; 32])> {
        match self {
            Event::ListingDeclared {
                listing,
                constituting_source,
                params,
                legs,
            } => Some((
                declaration_key(b'L', listing.id()),
                canonical_listing_digest(listing, constituting_source, params, legs),
            )),
            Event::AgreementTerms { agreement, params } => Some((
                declaration_key(b'A', agreement.id()),
                canonical_agreement_digest(agreement, params),
            )),
            Event::Determination { .. }
            | Event::LifecycleSignal { .. }
            | Event::VenueTermDeclared(_)
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::OrderState { .. }
            | Event::Fill { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::ForecastIssued { .. } => None,
        }
    }
}

fn hash_canonical_encoded_params<'a>(
    params: impl IntoIterator<Item = &'a [u8]>,
    count: usize,
    hash: &mut sha2::Sha256,
) {
    use sha2::Digest as _;
    hash.update(
        u64::try_from(count)
            .expect("param count fits u64")
            .to_le_bytes(),
    );
    for bytes in params {
        hash.update(
            u64::try_from(bytes.len())
                .expect("param bytes fit u64")
                .to_le_bytes(),
        );
        hash.update(bytes);
    }
}

fn encode_legs(legs: &[Leg], out: &mut Vec<u8>) {
    use crate::encoding::Encoded;
    out.extend_from_slice(
        &u64::try_from(legs.len())
            .expect("leg count fits u64")
            .to_le_bytes(),
    );
    for leg in legs {
        leg.encode(out);
    }
}

/// Canonical order- and duplicate-invariant SHA-256 digest of a standing listing's merged
/// `(listing, constituting_source, params, legs)` state for [`crate::SemanticGuard`].
pub fn canonical_listing_digest(
    listing: &Agreement,
    constituting_source: &Source,
    params: &[Param],
    legs: &[Leg],
) -> [u8; 32] {
    use crate::encoding::Encoded;
    use sha2::Digest as _;
    let mut buf = Vec::new();
    let mut hash = sha2::Sha256::new();
    hash.update(b"semarb:semantic-guard-decl:v1");
    hash.update(*b"L");
    listing.encode(&mut buf);
    hash.update(&buf);
    buf.clear();
    constituting_source.encode(&mut buf);
    hash.update(&buf);
    let mut canonical: std::collections::BTreeMap<(&[u8], &[u8]), Vec<u8>> =
        std::collections::BTreeMap::new();
    for p in params {
        buf.clear();
        p.encode(&mut buf);
        canonical.insert(
            (p.quantity.id().registry(), p.quantity.id().code()),
            buf.clone(),
        );
    }
    hash_canonical_encoded_params(
        canonical.values().map(Vec::as_slice),
        canonical.len(),
        &mut hash,
    );
    buf.clear();
    encode_legs(legs, &mut buf);
    hash.update(&buf);
    hash.finalize().into()
}

/// Canonical order- and duplicate-invariant SHA-256 digest of a standing agreement's merged
/// `(agreement, params)` state for [`crate::SemanticGuard`].
pub fn canonical_agreement_digest(agreement: &Agreement, params: &[Param]) -> [u8; 32] {
    use crate::encoding::Encoded;
    use sha2::Digest as _;
    let mut buf = Vec::new();
    let mut hash = sha2::Sha256::new();
    hash.update(b"semarb:semantic-guard-decl:v1");
    hash.update(*b"A");
    agreement.encode(&mut buf);
    hash.update(&buf);
    let mut canonical: std::collections::BTreeMap<(&[u8], &[u8]), Vec<u8>> =
        std::collections::BTreeMap::new();
    for p in params {
        buf.clear();
        p.encode(&mut buf);
        canonical.insert(
            (p.quantity.id().registry(), p.quantity.id().code()),
            buf.clone(),
        );
    }
    hash_canonical_encoded_params(
        canonical.values().map(Vec::as_slice),
        canonical.len(),
        &mut hash,
    );
    hash.finalize().into()
}

/// Canonical merged standing declaration state mirroring [`crate::View::apply_ledger`] upsert
/// semantics for zero-lock live guards (`intake::guards::GuardBook`). Partial-subset restatements
/// (e.g. `rest/markets` after `rest/events`, or `ws/markets` `quote_currency` after
/// `rest/incentives`) leave the merged state and digest invariant, while any governing field
/// addition or mutation flips [`StandingDeclaration::digest`] fail-closed.
#[derive(Clone)]
pub enum StandingDeclaration {
    Listing {
        listing_bytes: Vec<u8>,
        constituting_source_bytes: Vec<u8>,
        params: std::collections::BTreeMap<(Vec<u8>, Vec<u8>), Vec<u8>>,
        legs_bytes: Vec<u8>,
    },
    Agreement {
        agreement_bytes: Vec<u8>,
        params: std::collections::BTreeMap<(Vec<u8>, Vec<u8>), Vec<u8>>,
    },
}

impl StandingDeclaration {
    /// Construct from a `ListingDeclared` or `AgreementTerms` event, returning `(decl_key, self)`.
    pub fn from_event(event: &Event) -> Option<(Vec<u8>, Self)> {
        use crate::encoding::Encoded;
        match event {
            Event::ListingDeclared {
                listing,
                constituting_source,
                params,
                legs,
            } => {
                let mut listing_bytes = Vec::new();
                listing.encode(&mut listing_bytes);
                let mut constituting_source_bytes = Vec::new();
                constituting_source.encode(&mut constituting_source_bytes);
                let mut legs_bytes = Vec::new();
                encode_legs(legs, &mut legs_bytes);
                let mut map = std::collections::BTreeMap::new();
                let mut buf = Vec::new();
                for p in params {
                    buf.clear();
                    p.encode(&mut buf);
                    map.insert(
                        (
                            p.quantity.id().registry().to_vec(),
                            p.quantity.id().code().to_vec(),
                        ),
                        buf.clone(),
                    );
                }
                Some((
                    declaration_key(b'L', listing.id()),
                    Self::Listing {
                        listing_bytes,
                        constituting_source_bytes,
                        params: map,
                        legs_bytes,
                    },
                ))
            }
            Event::AgreementTerms { agreement, params } => {
                let mut agreement_bytes = Vec::new();
                agreement.encode(&mut agreement_bytes);
                let mut map = std::collections::BTreeMap::new();
                let mut buf = Vec::new();
                for p in params {
                    buf.clear();
                    p.encode(&mut buf);
                    map.insert(
                        (
                            p.quantity.id().registry().to_vec(),
                            p.quantity.id().code().to_vec(),
                        ),
                        buf.clone(),
                    );
                }
                Some((
                    declaration_key(b'A', agreement.id()),
                    Self::Agreement {
                        agreement_bytes,
                        params: map,
                    },
                ))
            }
            Event::Determination { .. }
            | Event::LifecycleSignal { .. }
            | Event::VenueTermDeclared(_)
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::OrderState { .. }
            | Event::Fill { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::ForecastIssued { .. } => None,
        }
    }

    /// Merge `event` into this standing declaration using the exact same upsert semantics as
    /// [`crate::View::apply_ledger`]. Returns `true` iff standing state actually changed.
    pub fn merge_event(&mut self, event: &Event) -> bool {
        use crate::encoding::Encoded;
        let mut buf = Vec::new();
        match (self, event) {
            (
                Self::Listing {
                    constituting_source_bytes,
                    params: existing_params,
                    legs_bytes,
                    ..
                },
                Event::ListingDeclared {
                    constituting_source,
                    params,
                    legs,
                    ..
                },
            ) => {
                let mut changed = false;
                buf.clear();
                constituting_source.encode(&mut buf);
                if *constituting_source_bytes != buf {
                    constituting_source_bytes.clear();
                    constituting_source_bytes.extend_from_slice(&buf);
                    changed = true;
                }
                if !legs.is_empty() {
                    buf.clear();
                    encode_legs(legs, &mut buf);
                    if *legs_bytes != buf {
                        legs_bytes.clear();
                        legs_bytes.extend_from_slice(&buf);
                        changed = true;
                    }
                }
                for p in params {
                    let key = (
                        p.quantity.id().registry().to_vec(),
                        p.quantity.id().code().to_vec(),
                    );
                    buf.clear();
                    p.encode(&mut buf);
                    if existing_params.get(&key).map(Vec::as_slice) != Some(buf.as_slice()) {
                        existing_params.insert(key, buf.clone());
                        changed = true;
                    }
                }
                changed
            }
            (
                Self::Agreement {
                    params: existing_params,
                    ..
                },
                Event::AgreementTerms { params, .. },
            ) => {
                let mut incoming = std::collections::BTreeMap::new();
                for p in params {
                    let key = (
                        p.quantity.id().registry().to_vec(),
                        p.quantity.id().code().to_vec(),
                    );
                    buf.clear();
                    p.encode(&mut buf);
                    incoming.insert(key, buf.clone());
                }
                let changed = incoming
                    .iter()
                    .any(|(k, v)| existing_params.get(k) != Some(v));
                if changed {
                    if params.iter().any(|p| p.quantity.id().code() == b"question") {
                        existing_params.retain(|(_, k), _| k.as_slice() != b"question_time");
                    }
                    existing_params.extend(incoming);
                }
                changed
            }
            (Self::Listing { .. }, Event::AgreementTerms { .. })
            | (Self::Agreement { .. }, Event::ListingDeclared { .. })
            | (
                Self::Listing { .. } | Self::Agreement { .. },
                Event::Determination { .. }
                | Event::LifecycleSignal { .. }
                | Event::VenueTermDeclared(_)
                | Event::AccountTerms { .. }
                | Event::AccountLifecycle { .. }
                | Event::BookSnapshot { .. }
                | Event::BookUpdates { .. }
                | Event::TradePrint { .. }
                | Event::RfqSignal { .. }
                | Event::SettlementFinalized { .. }
                | Event::StreamTick { .. }
                | Event::OfficialRelease { .. }
                | Event::ClockReading { .. }
                | Event::BalanceAttested { .. }
                | Event::PositionAttested { .. }
                | Event::CashPosting { .. }
                | Event::OrderState { .. }
                | Event::Fill { .. }
                | Event::SourceServed { .. }
                | Event::AccountSourceServed { .. }
                | Event::SourceUnavailable { .. }
                | Event::Maintenance { .. }
                | Event::WordStated { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::AccountEvidence { .. }
                | Event::PositionEvidence { .. }
                | Event::ForecastIssued { .. },
            ) => false,
        }
    }

    /// Canonical SHA-256 digest matching [`canonical_listing_digest`] /
    /// [`canonical_agreement_digest`] bit-for-bit.
    pub fn digest(&self) -> [u8; 32] {
        use sha2::Digest as _;
        let mut hash = sha2::Sha256::new();
        hash.update(b"semarb:semantic-guard-decl:v1");
        match self {
            Self::Listing {
                listing_bytes,
                constituting_source_bytes,
                params,
                legs_bytes,
            } => {
                hash.update(*b"L");
                hash.update(listing_bytes);
                hash.update(constituting_source_bytes);
                hash_canonical_encoded_params(
                    params.values().map(Vec::as_slice),
                    params.len(),
                    &mut hash,
                );
                hash.update(legs_bytes);
            }
            Self::Agreement {
                agreement_bytes,
                params,
            } => {
                hash.update(*b"A");
                hash.update(agreement_bytes);
                hash_canonical_encoded_params(
                    params.values().map(Vec::as_slice),
                    params.len(),
                    &mut hash,
                );
            }
        }
        hash.finalize().into()
    }
}


/// The entity named by the last declaration of this kind, including after retirement.
pub fn declaration_key(kind: u8, id: &Scoped) -> Vec<u8> {
    use crate::encoding::Encoded;
    let mut entity = vec![kind];
    id.encode(&mut entity);
    entity
}

/// Ordered byte key for indexing `exact::name::Scoped` identifiers in `BTreeMap`s.
impl Event {
    /// Whether this event states the market: a book, a top of book, a print or a
    /// published series' tick. The market's cells hold these ([`crate::market::Market`]); the
    /// ledger view holds the rest.
    pub fn is_market(&self) -> bool {
        matches!(
            self,
            Event::BookSnapshot { .. }
                | Event::BookUpdates { .. }
                | Event::TradePrint { .. }
                | Event::StreamTick { .. }
        )
    }
}

pub fn scoped_key(id: &Scoped) -> (Vec<u8>, Vec<u8>) {
    (id.registry().to_vec(), id.code().to_vec())
}

/// Whether a domain event enters Plane 1 Custody ([`crate::View::custody`]).
///
/// Exhaustive over every [`Event`] variant (zero wildcards), so any new event variant must state
/// explicitly whether custody always keeps it, keeps it only when its target agreement is pinned
/// (directly named by our accounts/orders or an ancestor of a pinned listing), or never keeps it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CustodyScope<'a> {
    /// Always applied in custody mode: authority/word, clocks, venue terms, maintenance, governing
    /// sources, and all account, order, position, fill, cash, and evidence records.
    Always,
    /// Applied in custody mode only when the named agreement (a listing or a parent agreement in a
    /// pinned listing's inheritance chain) is pinned.
    IfPinned(&'a Agreement),
    /// Never applied in custody mode: public market data, streams, official releases, forecasts.
    Never,
}

impl Event {
    /// Whether Plane 1 Custody keeps this event ([`CustodyScope`]).
    ///
    /// Reuses [`Event::pins`] as the single source of truth for account-referenced listings:
    /// every `Always` event is folded (and pins every listing it names), every `IfPinned(a)` event
    /// is applied only when `a` is already pinned (skipping unpinned catalog declarations in O(1)
    /// without interning names or digests), and every `Never` event is dropped before touching
    /// ledger or market state.
    pub fn custody_scope(&self) -> CustodyScope<'_> {
        match self {
            Event::WordStated { .. }
            | Event::ClockReading { .. }
            | Event::VenueTermDeclared(_)
            | Event::Maintenance { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::AccountSourceServed { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::RfqSignal { .. } => CustodyScope::Always,
            Event::ListingDeclared { listing, .. }
            | Event::Determination { listing, .. }
            | Event::SettlementFinalized { listing } => CustodyScope::IfPinned(listing),
            Event::AgreementTerms { agreement, .. } => CustodyScope::IfPinned(agreement),
            Event::LifecycleSignal { target, .. } => CustodyScope::IfPinned(target),
            Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::ForecastIssued { .. } => CustodyScope::Never,
        }
    }

    /// The listings this event names on behalf of one of our accounts or orders: a position, a
    /// fill, an order, a posting's or a fee's inputs, a held order, a settlement claim. Our custody
    /// may need any of their terms at a later step (a settlement's posting, a fee's terms), so a
    /// listing named here never retires from the state ([`crate::View::is_retired`]). Public
    /// catalog and market data name none. Every variant states its own, so one added later states
    /// whether it pins.
    pub fn pins<'a>(&'a self, pin: &mut impl FnMut(&'a Agreement)) {
        match self {
            Event::AccountTerms { scope, .. } => pin(scope),
            Event::AccountLifecycle { target, .. } => pin(target),
            Event::PositionAttested { listing, .. }
            | Event::Fill { listing, .. }
            | Event::OrderState { listing, .. } => pin(listing),
            Event::OrderSubmitted { listing, .. } => {
                if let Some(listing) = listing {
                    pin(listing);
                }
            }
            Event::AccountEvidence { fact, .. } => fact.pins(pin),
            Event::PositionEvidence { fact, .. } => fact.pins(pin),
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::VenueTermDeclared(_)
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::CashPosting { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => {}
        }
    }

    /// The listing this event ends, where it ends one: a final determination, a settlement's
    /// finality, or a finalized lifecycle. Nothing is traded on it after.
    pub fn ends(&self) -> Option<&Agreement> {
        match self {
            Event::Determination { listing, preliminary: false, .. } | Event::SettlementFinalized { listing } => {
                Some(listing)
            }
            Event::LifecycleSignal { target, kind: LifecycleKind::Finalized, .. } => Some(target),
            Event::Determination { preliminary: true, .. }
            | Event::LifecycleSignal { .. }
            | Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::VenueTermDeclared(_)
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => None,
        }
    }

    /// The listing this event restates, where it restates one: its declaration, standing
    /// agreement terms attached directly to its key, a lifecycle signal, or a forecast of it.
    /// For a retired listing such an event changes nothing ([`crate::View::is_retired`]). A
    /// determination or a settlement's finality is not one: it refines the listing's outcome,
    /// which retirement keeps, so a venue's later statement of the value it settled on (Kalshi's
    /// `expiration_value`, read after its lifecycle stream's settle) or a conflicting final still
    /// reaches it.
    pub fn restates_listing(&self) -> Option<&Agreement> {
        match self {
            Event::ListingDeclared { listing, .. } | Event::ForecastIssued { listing, .. } => Some(listing),
            Event::AgreementTerms { agreement, .. } => Some(agreement),
            Event::LifecycleSignal { target, .. } => Some(target),
            Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::VenueTermDeclared(_)
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::ClockReading { .. }
            | Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::CashPosting { .. }
            | Event::AccountEvidence { .. }
            | Event::PositionEvidence { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. } => None,
        }
    }
}

impl AccountFact {
    /// The listings this fact names for the account ([`Event::pins`]).
    pub fn pins<'a>(&'a self, pin: &mut impl FnMut(&'a Agreement)) {
        match self {
            AccountFact::WalletLeg { leg, .. } => pin(&leg.listing),
            AccountFact::PostingInputs { posting } => pin(&posting.listing),
            AccountFact::OrderFeeInputs(inputs) => pin(&inputs.listing),
            AccountFact::HeldOrder { listing, .. } => pin(listing),
            AccountFact::SettlementClaim(claim) => pin(&claim.listing),
            AccountFact::Recourse { .. }
            | AccountFact::PhysicalFill { .. }
            | AccountFact::AttestationSource { .. }
            | AccountFact::ExecutionPosting { .. }
            | AccountFact::SeparateCommission { .. }
            | AccountFact::OrderAddress { .. }
            | AccountFact::OccurrenceSource { .. }
            | AccountFact::Occurrence { .. }
            | AccountFact::PostingTerm { .. }
            | AccountFact::PostingCause { .. }
            | AccountFact::OrderCancellation { .. }
            | AccountFact::OrderPostingClosure { .. } => {}
        }
    }
}

impl PositionFact {
    /// The listings this fact names for the account ([`Event::pins`]).
    pub fn pins<'a>(&'a self, pin: &mut impl FnMut(&'a Agreement)) {
        match self {
            PositionFact::AbsentFromInventory { listing, .. }
            | PositionFact::Posting { listing, .. }
            | PositionFact::Attestation { listing, .. }
            | PositionFact::PostingCause { listing, .. } => pin(listing),
            PositionFact::PostingInputs { posting } => pin(&posting.listing),
            PositionFact::Inventory { attestations } => {
                for (listing, _) in attestations {
                    pin(listing);
                }
            }
            PositionFact::WholeInventory { listings } => {
                for listing in listings {
                    pin(listing);
                }
            }
            PositionFact::OccurrenceSource { .. } | PositionFact::Occurrence { .. } | PositionFact::PostingTerm { .. } => {}
        }
    }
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
                matches!(action, RfqAction::QuoteAccepted | RfqAction::QuoteConfirmed | RfqAction::QuoteExecuted)
            }
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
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
            | Event::PositionEvidence { .. }
            | Event::Fill { .. }
            | Event::OrderState { .. }
            | Event::SourceServed { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => true,
        }
    }
}
