//! The canonical idiomatic `std` `View` folded deterministically from `Event`s.
//!
//! Live and replay run the identical `View::apply` transition, producing identical state to the
//! bit. All exact-rational financial checks delegate to `#![no_std]` `exact::{cumulative, fees,
//! funding}`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
mod depth;
mod funding;
pub mod keeper;
mod physical;
pub use depth::DepthSide;
mod recovery;
mod stored;
pub use recovery::{CapitalRelease, ClaimCash};

use exact::certificate::{check_cancel_relief, RejectReason, Verdict};
use exact::conservation::{
    check_explained, check_posting_term,
    check_posting_uniqueness, conservation_admits, releasable_after_reconciliation, sum_postings,
    Coordinate, CoverageRequirement, HistoryCoverage, Occurrence, PostingKey, PostingTerm,
    TermPosting,
};
use exact::cumulative::{cumulative, Cumulative};
use exact::fees::{reconcile_cash, CashCheck};
use exact::funding::{established_or_lower, funded, less_debits, Funded, FundingInvalid};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::{Cmp, Int, Mag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::{
    BookExtent, BookLevel, Digest, FixBasis, Leg, Param, ParamValue, Side, SourceVersion,
};
use exact::unit::UnitSpec;

use crate::event::{
    scoped_key, AccountFact, DispatchOutcome, Event, LevelOp, LevelUpdate, LifecycleKind,
    OrderIntent, PositionFact, ReconciliationWindow, RfqAction, RfqDetails, SettlementClaimInput,
    Stamp, StatedValue,
};
use crate::source::{OccurrenceSource, OrderFeeInputs, PostingInputs};
use crate::terms::{
    build_term_context, endpoint_rule_matches, instantiate_fee_schedule, is_term_active_at,
    scope_specificity, utc_from_wall_ns, CapitalEnvironmentSpec, CashHistorySpec, ContractSpecRule,
    EndpointDecision, FeeFormulaSpec, FeedManifestSpec, OrderEndpointConfig, OrderFeeFoldSpec,
    RateQuotaSpec, RateSource, RebateSpec, ResolvedVenueTerms, SharedBookMirrorRule, TermRole,
    VenueTermRecord, VenueTermRule,
};

/// Canonical `BTreeMap` key for any `exact::name::Scoped` identifier `(registry, code)`.
pub type Key = (Vec<u8>, Vec<u8>);

/// Canonical account-asset key `(origin, account_id, asset_key)`.
pub type AccountKey = (String, String, Key);

/// Canonical account-private term/lifecycle key `(origin, account_id, scope_key)`.
pub type AccountTermKey = (String, String, Key);

/// Canonical book key `(origin, listing_key)`.
pub type BookKey = (String, Key);

/// Per-socket-connection book key `(origin, listing_key, stream_id)` where `stream_id` is a
/// monotonically allocated connection epoch never reused across reconnects.
pub type SocketBookKey = (String, Key, u64);

/// Canonical continuous stream tick key `(party_key, quantity_key, stream_label)`.
pub type StreamTickKey = (Key, Key, String);

/// Canonical periodic official release key `(party_key, quantity_key, period)`.
pub type ReleaseKey = (Key, Key, String);

/// Canonical reserve key `(origin, account, client_order_id)`.
pub type ReserveKey = (String, String, String);

/// Canonical instrument position key `(origin, account, listing_key)`.
pub type PositionKey = (String, String, Key);

/// Keeper-attested instrument position held orthogonally from cash ledgers.
#[derive(Clone)]
pub struct PositionRecord {
    pub origin: String,
    pub account: String,
    pub asset: Option<Asset>,
    pub listing: Agreement,
    pub qty: Q,
    pub cost_basis: Option<Q>,
    pub realized_pnl: Option<Q>,
    pub unrealized_pnl: Option<Q>,
    pub cut: u64,
    pub stamp: Stamp,
}

/// Active request-for-quote (RFQ) record observed on live venue communications streams.
#[derive(Clone)]
pub struct RfqRecord {
    pub origin: String,
    pub listing: Agreement,
    pub rfq_id: String,
    pub action: RfqAction,
    pub side: Option<Side>,
    pub qty: Option<Q>,
    pub price: Option<Q>,
    pub details: RfqDetails,
    pub cut: u64,
    pub stamp: Stamp,
}

/// Ordered key uniquely identifying one concrete acquisition obligation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ObligationKey {
    ParentAgreement(Key),
    GoverningSource(Key),
    GoverningBody(Key, Vec<u8>),
    HistoryStream(String, String, Key, String),
}

/// Identified acquisition obligation naming the exact missing artifact or history stream.
#[derive(Clone, PartialEq, Eq)]
pub enum ObligationKind {
    /// Parent agreement (event/series) referenced by a listing has not been acquired yet.
    ParentAgreementMissing { agreement: Agreement },
    /// Governing source URL/artifact referenced by a listing or agreement has not been fetched.
    GoverningSourceUnfetched { source: Source, url: Option<String> },
    /// Governing source version/digest is known, but immutable body bytes are not yet held.
    GoverningBodyMissing {
        source: Source,
        digest: Digest,
        url: Option<String>,
    },
    /// Balance-affecting history stream has not completed its required inception traversal.
    HistoryStreamIncomplete {
        origin: String,
        account: String,
        asset: Asset,
        stream: String,
    },
}

/// Concrete identified acquisition obligation with the exact dependent listings/accounts waiting on it.
#[derive(Clone, PartialEq, Eq)]
pub struct AcquisitionObligation {
    pub key: ObligationKey,
    pub kind: ObligationKind,
    pub dependents: BTreeSet<String>,
}

/// Derived zero-count invariant summary computed strictly from identified obligations and
/// normative conflicts (never mutated independently of identified records).
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AcquisitionGapSummary {
    pub parent_agreements_missing: usize,
    pub governing_sources_unfetched: usize,
    pub governing_bodies_missing: usize,
    pub history_streams_incomplete: usize,
    pub normative_conflicts: usize,
}

impl AcquisitionGapSummary {
    pub fn total_acquisition_gaps(&self) -> usize {
        self.parent_agreements_missing
            + self.governing_sources_unfetched
            + self.governing_bodies_missing
            + self.history_streams_incomplete
    }

    pub fn is_closed(&self) -> bool {
        self.total_acquisition_gaps() == 0 && self.normative_conflicts == 0
    }
}

/// One declared listing in the world view.
#[derive(Clone)]
pub struct Listing {
    pub agreement: Agreement,
    pub constituting_source: Source,
    pub params: Vec<Param>,
    pub legs: Vec<Leg>,
    pub records: Vec<Mag>,
    /// Identified unresolved acquisition obligations (missing parent agreements, unfetched
    /// governing sources, or missing bodies) affecting this listing. Empty when closed.
    pub obligations: Vec<ObligationKind>,
}

impl Listing {
    /// Origin qualification is part of the agreement registry, not a
    /// search for a first listing with matching display text.
    pub fn belongs_to(&self, origin: &str) -> bool {
        stored::registry_belongs_to(self.agreement.id().registry(), origin)
    }
}

/// Stored parent agreement terms alongside the cuts that established them.
#[derive(Clone, Default)]
struct AgreementEntry {
    params: Vec<Param>,
    records: Vec<Mag>,
}

/// Canonical executable liquidity-resource identity $\rho(q)$ (`LiquidityRepresentation.lean`).
///
/// Separates **sharing a capacity resource** ($u_r = \sum_{q:\rho(q)=r} a_q x_q \le d_r$) from
/// **deleting native execution alternatives**: every native listing retains its own book, native
/// contract/side/permission/fee/collateral path, observation history, and lifecycle retirement,
/// while provenance-cited [`SharedBookMirrorRule`]s map mirrored quotes onto the identical
/// [`SharedResourceKey`] so shared capacity is never double-counted.
#[derive(Clone, PartialEq, Eq)]
pub struct SharedResourceKey {
    pub origin: String,
    pub canonical_listing: Agreement,
    pub canonical_side: Side,
    pub canonical_price: Q,
}

/// Full L2 resting order book for one `(origin, listing)`.
///
/// Levels are strictly positive (`qty > 0`), unique by price, and sorted (`bids` descending,
/// `asks` ascending). Sequence continuity is tracked per `(stream_id)` and invalidated on
/// underflow or operator maintenance. Every listing retains its native observation history and
/// execution routes; shared capacity across mirrored listings is resolved via
/// [`View::shared_liquidity_resource`].
#[derive(Clone)]
pub struct Book {
    pub origin: String,
    pub stream_id: u64,
    pub listing: Agreement,
    pub extent: BookExtent,
    pub bids: DepthSide,
    pub asks: DepthSide,
    pub last_sequence: Option<u64>,
    /// Physical cut of the full snapshot on a verified delivery sequence.
    sequence_run: Option<u64>,
    sending_wall_ns: Option<u64>,
    pub epoch: u64,
    pub updated_at: Stamp,
    pub cut: u64,
    /// Snapshot and accepted delta records needed to reconstruct this exact native book.
    /// A new full snapshot starts a new lineage; incremental updates never discard its base.
    pub records: Vec<Mag>,
}

/// Top-of-book quote from ticker feeds — stored orthogonally from full L2 [`Book`] so a ticker
/// never overwrites an L2 depth ladder or clears its sequence.
#[derive(Clone)]
pub struct TopQuote {
    pub stream_id: u64,
    pub origin: String,
    pub listing: Agreement,
    pub bids: Vec<BookLevel>,
    pub asks: Vec<BookLevel>,
    pub sequence: Option<u64>,
    pub epoch: u64,
    pub updated_at: Stamp,
    pub cut: u64,
}

fn invert_canonical_code(code: &str, rule: &SharedBookMirrorRule) -> Option<String> {
    let bytes = code.as_bytes();
    let msuf = rule.mirror_suffix.as_bytes();
    if bytes.len() <= msuf.len() {
        return None;
    }
    if &bytes[bytes.len() - msuf.len()..] != msuf {
        return None;
    }
    let prefix = match std::str::from_utf8(&bytes[..bytes.len() - msuf.len()]) {
        Ok(s) => s,
        Err(_) => return None,
    };
    Some(format!("{prefix}{}", rule.canonical_suffix))
}

fn level_order(a: &Q, b: &Q, descending: bool) -> std::cmp::Ordering {
    let ord = match a.compare(b) {
        Cmp::Less => std::cmp::Ordering::Less,
        Cmp::Equal => std::cmp::Ordering::Equal,
        Cmp::Greater => std::cmp::Ordering::Greater,
    };
    if descending {
        ord.reverse()
    } else {
        ord
    }
}

/// A complete decoded public frame. Normalization is independent of the
/// current epoch, socket priority and listing lifecycle. Publication isn't.
/// The original event vectors stay in wire order for FoldOutcome.
pub struct PreparedBooks {
    events: Vec<Event>,
    snapshots: VecDeque<(DepthSide, DepthSide)>,
}

impl PreparedBooks {
    pub fn new(events: Vec<Event>) -> Self {
        let mut snapshots = VecDeque::new();
        for event in &events {
            if let Event::BookSnapshot { bids, asks, extent: BookExtent::Full, .. } = event {
                snapshots.push_back((DepthSide::from_wire(bids, true), DepthSide::from_wire(asks, false)));
            }
        }
        Self { events, snapshots }
    }

    /// Publish one indivisible, unsequenced public receipt at its original
    /// cut. The worker never clones the book, history, View or session.
    pub fn publish(mut self, view: &mut View, cut: u64, stamp: Stamp) -> Vec<Event> {
        for event in &self.events {
            let levels = if matches!(event, Event::BookSnapshot { extent: BookExtent::Full, .. }) {
                Some(self.snapshots.pop_front().expect("one ladder per snapshot"))
            } else { None };
            view.apply_event(cut, stamp, event, false, None, levels);
        }
        if self.events.is_empty() { view.advance(cut, stamp); }
        self.events
    }
}

fn clean_and_sort_levels(raw: &[BookLevel], descending: bool) -> Vec<BookLevel> {
    // Stable price order, last positive observation per price wins.
    let mut levels: Vec<_> = raw
        .iter()
        .rev()
        .filter(|l| l.qty.is_positive())
        .cloned()
        .collect();
    levels.sort_by(|a, b| level_order(&a.price, &b.price, descending));
    levels.dedup_by(|a, b| a.price == b.price);
    levels
}

impl Book {
    /// Only the session-aware fold observes intervening messages for other
    /// instruments and subscription controls. Raw event application is not
    /// evidence of a continuous feed.
    pub fn sequence_run(&self) -> Option<u64> { self.sequence_run }

    /// Publisher gateway clock, not exchange arrival or the local receipt.
    pub fn sending_wall_ns(&self) -> Option<u64> { self.sending_wall_ns }
    /// Exclusive batch. On underflow the caller discards this entire socket
    /// book before returning; no partially applied batch can be published.
    fn apply_updates(&mut self, updates: &[LevelUpdate]) -> bool {
        for u in updates {
            let (levels, descending) = match u.side {
                Side::Buy => (&mut self.bids, true),
                Side::Sell => (&mut self.asks, false),
            };
            if !levels.update(u, descending) { return false; }
        }
        true
    }
}

/// Official payout determination / settlement fix for a listing.
#[derive(Clone)]
pub struct PayoutFix {
    pub listing: Agreement,
    pub value: Q,
    pub unit: UnitSpec,
    pub basis: Option<FixBasis>,
    pub label: String,
    pub preliminary: bool,
    pub disputed: bool,
    pub stated_underlying: Option<StatedValue>,
    pub record: Mag,
    pub stamp: Stamp,
}

/// Continuous stream tick state (index/benchmark ticks, live scores/milestones with true measured
/// values). Orthogonal to periodic official releases and lifecycle transitions.
#[derive(Clone)]
pub struct StreamTickState {
    pub party: Party,
    pub quantity: Quantity,
    pub stream_label: String,
    pub value: Q,
    pub unit: UnitSpec,
    pub valid_at: Option<UtcInstant>,
    pub stamp: Stamp,
    pub cut: u64,
}

/// One immutable release revision recorded for a periodic official release.
#[derive(Clone, PartialEq, Eq)]
pub struct ReleaseRevision {
    pub revision_seq: u32,
    pub value: Q,
    pub unit: UnitSpec,
    pub published_at: Option<UtcInstant>,
    pub valid_at: Option<UtcInstant>,
    pub stamp: Stamp,
    pub cut: u64,
}

/// Authoritative periodic official release state preserving first-print (`first_print`) vs.
/// ordered revision lineage (`revisions`, `latest_value`).
#[derive(Clone)]
pub struct OfficialReleaseState {
    pub party: Party,
    pub quantity: Quantity,
    pub period: String,
    pub first_print: Q,
    pub latest_value: Q,
    pub unit: UnitSpec,
    pub valid_at: Option<UtcInstant>,
    pub revisions: Vec<ReleaseRevision>,
    pub stamp: Stamp,
    pub cut: u64,
}

/// One recorded lifecycle transition on an agreement, market, or event.
#[derive(Clone, PartialEq, Eq)]
pub struct LifecycleRecord {
    pub origin: String,
    pub target: Agreement,
    pub kind: LifecycleKind,
    pub detail: String,
    pub effective_at: Option<UtcInstant>,
    pub stamp: Stamp,
    pub cut: u64,
}

/// Continuously measured wall-clock truth from a time authority carrying explicit offset and
/// round-trip uncertainty bound (`±uncertainty_ns`).
#[derive(Clone, PartialEq, Eq)]
pub struct ClockTruth {
    pub authority: Party,
    pub server_utc: UtcInstant,
    pub offset_ns: Option<i64>,
    pub uncertainty_ns: Option<u64>,
    pub stamp: Stamp,
    pub cut: u64,
}

/// One deduplicated cash posting preserving kind, effective time, and cut.
#[derive(Clone)]
pub struct PostingRecord {
    pub posting_id: String,
    pub amount: Q,
    pub kind: String,
    pub effective_at: Option<UtcInstant>,
    pub cut: u64,
    /// The posting's place in its stream's order, where the keeper states one.
    pub order: Option<crate::event::PostingOrder>,
}

/// One statement of an account's total cash, as the keeper gave it in one reply, with the other
/// figures of that reply and how the keeper places it: by the instant it is stated at, or by
/// the last posting it includes.
#[derive(Clone, PartialEq, Eq)]
pub struct CashAttested {
    pub total_cash: Q,
    pub available: Option<Q>,
    pub hold: Option<Q>,
    pub as_of: Option<UtcInstant>,
    pub includes: Option<String>,
    /// When the statement was received, on this desk's wall clock.
    pub received_wall_ns: u64,
}

/// One deduplicated confirmed execution fill.
#[derive(Clone)]
pub struct FillRecord {
    pub trade_id: String,
    pub order_id: String,
    pub listing: Agreement,
    pub side: Side,
    pub intent: OrderIntent,
    pub price: Q,
    pub qty: Q,
    pub fee: Q,
    pub cut: u64,
}

/// Authoritative venue state for one order.
#[derive(Clone)]
pub struct OrderRecord {
    pub order_id: String,
    pub client_order_id: String,
    pub listing: Agreement,
    pub side: Side,
    pub intent: OrderIntent,
    pub limit: Q,
    pub qty: Q,
    pub filled: Option<Q>,
    /// An earlier observed count remains a lower bound when a cancellation omits the final
    /// cumulative count. Preserve its receipt cut even if execution messages have not arrived.
    pub stated_filled_lower_bound: Option<(Q, u64)>,
    pub terminal: bool,
    pub status: String,
    pub cut: u64,
}

/// Bound settlement claim discharged by a resolution notice, tracking its exact causal
/// `(yes_claim, no_claim)` decomposition and resulting cash application.
#[derive(Clone, PartialEq, Eq)]
pub struct SettlementClaimRecord {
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
    pub received_cut: u64,
    pub bound_yes_claim: Option<Q>,
    pub bound_no_claim: Option<Q>,
    pub applied_cash: Option<Q>,
}

#[derive(Clone, PartialEq, Eq)]
pub struct OrderCancellationRecord {
    pub order_id: String,
    pub client_order_id: Option<String>,
    pub canceled_quantity: Q,
    pub effective_at: UtcInstant,
    pub source: SourceVersion,
    pub received_cut: u64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OrderCancellationObligation {
    CancellationRecordMissing,
    RetainedCancellationSourceMissing,
    OrderIdentityUnbound,
    FinalExecutionCountAndQuantityLineage,
    CompletePostingClosure,
}

/// The recorded signed changes and keeper attestation for one instrument position.
#[derive(Clone)]
pub struct PositionLedger {
    pub listing: Agreement,
    pub postings: BTreeMap<String, Q>,
    /// The cut at which each posting was first received.
    pub received: BTreeMap<String, u64>,
    pub attestation: Option<PositionRecord>,
}

/// Native positions have one account-wide inventory, even when cash spans several currencies.
#[derive(Clone, Default)]
pub struct AccountPositions {
    pub positions: BTreeMap<Key, PositionLedger>,
    pub inventory: Option<BTreeMap<Key, u64>>,
    pub inventory_cut: Option<u64>,
    pub covered_inventory_cut: Option<u64>,
    /// The quantities of the inventory the history bound, by listing, and the cut at which that
    /// binding was received: a later inventory with the same quantities and no position posting
    /// received since is explained by it.
    pub covered_inventory: Option<BTreeMap<Key, Q>>,
    pub covered_at: Option<u64>,
    /// Every complete inventory received since custody began whose quantities differ from the
    /// one kept before it, by its cut: its receipt on the wall clock and its quantities.
    pub snapshots: BTreeMap<u64, (u64, BTreeMap<Key, Q>)>,
    pub latest_posting_cut: Option<u64>,
    last_quantity_change: u64,
    execution_span: Option<keeper::ExecutionSpan>,
    pub required: Vec<CoverageRequirement>,
    pub coverage: Vec<HistoryCoverage>,
    pub conflicts: Vec<String>,
    pub posting_terms: BTreeMap<(Key, String), PostingEvidence>,
    pub occurrences: BTreeMap<u64, Occurrence>,
    pub occurrence_sources: BTreeMap<u64, Vec<OccurrenceSource>>,
    pub posting_inputs: BTreeMap<String, PostingInputs>,
    pub evidence_cut: u64,
    pub coverage_sources: Vec<SourceVersion>,
    pub published_posting_terms: BTreeMap<u64, (PostingTerm, SourceVersion)>,
}

impl AccountPositions {
    /// The quantity of every listing of the inventory received at `cut`, from the attestations it
    /// pins; none unless that is the current inventory and every pinned attestation is held.
    fn inventory_quantities(&self, cut: u64) -> Option<BTreeMap<Key, Q>> {
        if self.inventory_cut != Some(cut) {
            return None;
        }
        let inventory = self.inventory.as_ref()?;
        let mut quantities = BTreeMap::new();
        for (key, pinned) in inventory {
            let record = self.positions.get(key)?.attestation.as_ref()?;
            if record.cut != *pinned {
                return None;
            }
            quantities.insert(key.clone(), record.qty.clone());
        }
        Some(quantities)
    }

    /// The current inventory states, listing for listing, the quantities of the inventory the
    /// history bound, and no position posting has been received since that binding: nothing
    /// moved, so the bound inventory still describes the account.
    pub fn unchanged_since_covered(&self) -> bool {
        let (Some(covered), Some(at), Some(cut)) =
            (self.covered_inventory.as_ref(), self.covered_at, self.inventory_cut)
        else {
            return false;
        };
        if self.latest_posting_cut.is_some_and(|posted| posted > at) {
            return false;
        }
        match self.inventory_quantities(cut) {
            Some(current) => current == *covered,
            None => false,
        }
    }

    fn attest(&mut self, record: PositionRecord) {
        let position = self
            .positions
            .entry(scoped_key(record.listing.id()))
            .or_insert_with(|| PositionLedger {
                listing: record.listing.clone(),
                postings: BTreeMap::new(),
                received: BTreeMap::new(),
                attestation: None,
            });
        let changed = match &position.attestation {
            Some(prior) => prior.qty != record.qty,
            None => !record.qty.is_zero(),
        };
        if changed {
            self.last_quantity_change = record.cut;
        }
        position.attestation = Some(record);
    }
}

#[derive(Clone, PartialEq, Eq)]
pub struct PostingEvidence {
    pub occurrence_id: u64,
    pub term_id: u64,
    pub order_id: Option<String>,
}

/// Immutable completed-acquisition evidence for one account and asset. Its map key is the
/// acquisition's stable completion identity; the receipt cut is never refreshed by redelivery.
#[derive(Clone, PartialEq, Eq)]
pub struct InceptionCompletion {
    pub required: Vec<CoverageRequirement>,
    pub observed: Vec<HistoryCoverage>,
    pub attestation_cut: u64,
    pub first_received_cut: u64,
    pub sources: Vec<SourceVersion>,
}

/// Physical receipts of current, covered keeper coordinates. Each entry is a
/// receipt sequence, not a keeper timestamp, amount, or permission to trade.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct KeeperCoverage {
    pub total: Option<u64>,
    pub available: Option<u64>,
    pub hold: Option<u64>,
    pub net_liquidation: Option<u64>,
    pub inventory: Option<u64>,
}

/// Complete windowed ledger for one `(origin, account, asset)`.
#[derive(Clone)]
pub struct AccountLedger {
    pub origin: String,
    pub account: String,
    pub asset: Asset,
    pub window: ReconciliationWindow,
    pub required_streams: BTreeSet<String>,
    pub completed_streams: BTreeSet<String>,
    pub postings: BTreeMap<String, PostingRecord>,
    pub fills: BTreeMap<String, FillRecord>,
    pub orders: BTreeMap<String, OrderRecord>,
    pub order_cancellations: BTreeMap<String, Vec<OrderCancellationRecord>>,
    pub attested_total_cash: Option<Q>,
    last_total_change: u64,
    pub attested_available: Option<Q>,
    pub attested_hold: Option<Q>,
    pub attested_net_liquidation: Option<Q>,
    /// Receipt of total cash. Only this coordinate binds cash-history coverage.
    pub attested_cut: Option<u64>,
    pub attested_stamp: Option<Stamp>,
    /// Other keeper coordinates can be delivered in separate frames. Their source
    /// versions are indexed by their own cuts in attestation_sources.
    pub available_cut: Option<u64>,
    pub available_stamp: Option<Stamp>,
    pub hold_cut: Option<u64>,
    pub hold_stamp: Option<Stamp>,
    pub net_liquidation_cut: Option<u64>,
    pub net_liquidation_stamp: Option<Stamp>,
    pub attestation_sources: BTreeMap<u64, SourceVersion>,
    /// Every statement of total cash, by the cut of its receipt. The conservation law checks the
    /// one a completion is anchored at, which need not be the latest.
    pub cash_attestations: BTreeMap<u64, CashAttested>,
    pub conflicts: Vec<String>,
    pub inception_completions: BTreeMap<u64, InceptionCompletion>,
    /// Most recently received distinct completion. Replaying any retained identity leaves this
    /// reference unchanged, including when a newer completion has already superseded it.
    pub active_inception_completion: Option<u64>,
    pub posting_terms: BTreeMap<String, PostingEvidence>,
    pub occurrences: BTreeMap<u64, Occurrence>,
    pub occurrence_sources: BTreeMap<u64, Vec<OccurrenceSource>>,
    pub posting_inputs: BTreeMap<String, PostingInputs>,
    pub evidence_cut: u64,
    pub published_posting_terms: BTreeMap<u64, (PostingTerm, SourceVersion)>,
    pub settlement_claims: BTreeMap<String, SettlementClaimRecord>,
    pub order_fee_inputs: BTreeMap<String, OrderFeeInputs>,
    /// Posting ID -> (keeper order ID, execution ID), scoped to this ledger.
    pub execution_postings: BTreeMap<String, (String, String)>,
    pub separate_commissions: BTreeMap<String, String>,
    /// Trade -> delivered asset and denomination of the native size.
    pub physical_fills: BTreeMap<String, (Asset, bool)>,
    pub wallet_legs: BTreeMap<String, crate::event::WalletLeg>,
    pub recourse: BTreeSet<AccountKey>,
}

impl AccountLedger {
    fn new(origin: String, account: String, asset: Asset) -> Self {
        Self {
            origin,
            account,
            asset,
            window: ReconciliationWindow::Unestablished,
            required_streams: BTreeSet::new(),
            completed_streams: BTreeSet::new(),
            postings: BTreeMap::new(),
            fills: BTreeMap::new(),
            orders: BTreeMap::new(),
            order_cancellations: BTreeMap::new(),
            attested_total_cash: None,
            last_total_change: 0,
            attested_available: None,
            attested_hold: None,
            attested_net_liquidation: None,
            attested_cut: None,
            attested_stamp: None,
            available_cut: None,
            available_stamp: None,
            hold_cut: None,
            hold_stamp: None,
            net_liquidation_cut: None,
            net_liquidation_stamp: None,
            attestation_sources: BTreeMap::new(),
            cash_attestations: BTreeMap::new(),
            conflicts: Vec::new(),
            inception_completions: BTreeMap::new(),
            active_inception_completion: None,
            posting_terms: BTreeMap::new(),
            occurrences: BTreeMap::new(),
            occurrence_sources: BTreeMap::new(),
            posting_inputs: BTreeMap::new(),
            evidence_cut: 0,
            published_posting_terms: BTreeMap::new(),
            settlement_claims: BTreeMap::new(),
            order_fee_inputs: BTreeMap::new(),
            execution_postings: BTreeMap::new(),
            separate_commissions: BTreeMap::new(),
            physical_fills: BTreeMap::new(),
            wallet_legs: BTreeMap::new(),
            recourse: BTreeSet::new(),
        }
    }

    /// Re-evaluate every settlement claim on `listing_key` against the ledger's recorded four-way
    /// fills, binding cash application strictly once causal fill intents establish the discharged
    /// `(yes_claim, no_claim)` decomposition. Returns the updated `(posting_id, effective_at,
    /// cut, applied_cash_opt)` entries.
    fn reconcile_settlement_claims_for(
        &mut self,
        listing_key: &Key,
    ) -> Vec<(String, Option<UtcInstant>, u64, Option<Q>)> {
        let mut yes_claim = Q::zero();
        let mut no_claim = Q::zero();
        let mut latest_fill_cut = 0u64;
        for fill in self.fills.values() {
            if scoped_key(fill.listing.id()) != *listing_key {
                continue;
            }
            if fill.cut > latest_fill_cut {
                latest_fill_cut = fill.cut;
            }
            match fill.intent {
                OrderIntent::BuyLong => yes_claim = yes_claim.add(&fill.qty),
                OrderIntent::SellLong => yes_claim = yes_claim.sub(&fill.qty),
                OrderIntent::BuyShort => no_claim = no_claim.add(&fill.qty),
                OrderIntent::SellShort => no_claim = no_claim.sub(&fill.qty),
            }
        }
        let mut updates = Vec::new();
        for claim in self.settlement_claims.values_mut() {
            if scoped_key(claim.listing.id()) != *listing_key {
                continue;
            }
            if let Some(explicit) = claim.stated_cash_amount.clone() {
                match self.postings.get(&claim.posting_id) {
                    Some(existing) if existing.amount != explicit => {
                        self.conflicts.push(format!(
                            "conflicting settlement posting {}",
                            claim.posting_id
                        ));
                    }
                    Some(_) => {
                        claim.applied_cash = Some(explicit.clone());
                        updates.push((
                            claim.posting_id.clone(),
                            claim.effective_at.clone(),
                            claim.received_cut,
                            Some(explicit),
                        ));
                    }
                    None => {
                        self.postings.insert(
                            claim.posting_id.clone(),
                            PostingRecord {
                                posting_id: claim.posting_id.clone(),
                                amount: explicit.clone(),
                                kind: "position_resolution".to_owned(),
                                effective_at: claim.effective_at.clone(),
                                cut: claim.received_cut,
                                order: None,
                            },
                        );
                        claim.applied_cash = Some(explicit.clone());
                        updates.push((
                            claim.posting_id.clone(),
                            claim.effective_at.clone(),
                            claim.received_cut,
                            Some(explicit),
                        ));
                    }
                }
                continue;
            }
            // No keeper-stated cash field on wire (e.g. PMUS PositionResolution): establish the
            // discharged claim strictly from recorded four-way fill intents (`yes_claim - no_claim
            // == before_quantity` with `after_quantity == 0`).
            if claim.after_quantity.is_zero() && yes_claim.sub(&no_claim) == claim.before_quantity {
                let cash = yes_claim
                    .mul(&claim.yes_payout)
                    .add(&no_claim.mul(&claim.no_payout));
                let posting_cut = claim.received_cut.max(latest_fill_cut);
                self.postings.insert(
                    claim.posting_id.clone(),
                    PostingRecord {
                        posting_id: claim.posting_id.clone(),
                        amount: cash.clone(),
                        kind: "position_resolution".to_owned(),
                        effective_at: claim.effective_at.clone(),
                        cut: posting_cut,
                        order: None,
                    },
                );
                let next_inputs = crate::source::PostingInputs {
                    occurrence_id: claim.occurrence_id,
                    record_id: claim.record_id.clone(),
                    posting_id: claim.posting_id.clone(),
                    kind: "settlement_cash".to_owned(),
                    listing: claim.listing.clone(),
                    inputs: vec![
                        ("yes_claim".to_owned(), yes_claim.clone()),
                        ("yes_payout".to_owned(), claim.yes_payout.clone()),
                        ("no_claim".to_owned(), no_claim.clone()),
                        ("no_payout".to_owned(), claim.no_payout.clone()),
                    ],
                    effective_at: claim.effective_at.clone(),
                    order_id: None,
                };
                if self.posting_inputs.get(&claim.posting_id) != Some(&next_inputs) {
                    self.posting_inputs
                        .insert(claim.posting_id.clone(), next_inputs);
                    self.occurrences.remove(&claim.occurrence_id);
                    self.posting_terms.remove(&claim.posting_id);
                }
                claim.bound_yes_claim = Some(yes_claim.clone());
                claim.bound_no_claim = Some(no_claim.clone());
                claim.applied_cash = Some(cash.clone());
                updates.push((
                    claim.posting_id.clone(),
                    claim.effective_at.clone(),
                    posting_cut,
                    Some(cash),
                ));
            } else if claim.applied_cash.is_some() {
                self.postings.remove(&claim.posting_id);
                self.posting_inputs.remove(&claim.posting_id);
                self.occurrences.remove(&claim.occurrence_id);
                self.posting_terms.remove(&claim.posting_id);
                claim.bound_yes_claim = None;
                claim.bound_no_claim = None;
                claim.applied_cash = None;
                updates.push((
                    claim.posting_id.clone(),
                    claim.effective_at.clone(),
                    claim.received_cut,
                    None,
                ));
            }
        }
        updates
    }

    /// Whether every required balance-affecting stream has completed for the active window basis.
    pub fn window_complete(&self) -> bool {
        !matches!(self.window, ReconciliationWindow::Unestablished)
            && !self.required_streams.is_empty()
            && self.required_streams.is_subset(&self.completed_streams)
    }

    /// Exact cash conservation check via `exact::fees::reconcile_cash`.
    /// Returns `CashCheck::Unestablished` unless EVERY required balance-affecting stream has
    /// completed for the reconciliation window AND `attested_total_cash` is present.
    pub fn reconcile(&self) -> CashCheck {
        let attested = match &self.attested_total_cash {
            Some(v) => Opt::Some { value: v.clone() },
            None => Opt::None,
        };
        let (opening, effective_from) = if !self.window_complete() {
            (Opt::None, None)
        } else {
            match &self.window {
                ReconciliationWindow::Unestablished | ReconciliationWindow::CompleteTraversal => {
                    (Opt::None, None)
                }
                ReconciliationWindow::CompleteFromGenesis => (Opt::Some { value: Q::zero() }, None),
                ReconciliationWindow::FromWitnessedOpening {
                    opening,
                    effective_from,
                } => (
                    Opt::Some {
                        value: opening.clone(),
                    },
                    effective_from.as_ref(),
                ),
            }
        };
        let amounts: Vec<Q> = self
            .postings
            .values()
            .filter(|p| match (effective_from, &p.effective_at) {
                (Some(cutoff), Some(ts)) => cutoff.strictly_before(ts),
                (Some(_), None) => false,
                (None, _) => true,
            })
            .map(|p| p.amount.clone())
            .collect();
        reconcile_cash(&opening, &amounts, &attested)
    }

    /// Exact cumulative fill-quantity consistency check for one order via `exact::cumulative`.
    /// Returns `None` when `order_id` is absent from this account's order table.
    pub fn check_order_cumulative(&self, order_id: &str) -> Option<Cumulative> {
        let order = self.orders.get(order_id)?;
        let fill_qtys: Vec<Q> = self
            .fills
            .values()
            .filter(|f| f.order_id == order_id)
            .map(|f| f.qty.clone())
            .collect();
        let stated_filled = match &order.filled {
            Some(q) => Opt::Some { value: q.clone() },
            None => Opt::None,
        };
        Some(cumulative(&stated_filled, order.terminal, &fill_qtys))
    }

    /// The available figure stated at a covered cut: in the reply that also stated the covered
    /// total, or the latest one where a report covers it.
    pub fn available_at(&self, cut: u64) -> Option<&Q> {
        match self.cash_attestations.get(&cut).and_then(|reply| reply.available.as_ref()) {
            Some(figure) => Some(figure),
            None => (Some(cut) == self.available_cut)
                .then_some(self.attested_available.as_ref())
                .flatten(),
        }
    }

    /// Every hold the keeper states is covered: either it states none, or the covered reply
    /// states one.
    pub fn holds_covered(&self, coverage: &KeeperCoverage) -> bool {
        self.hold_cut.is_none() || coverage.hold.is_some()
    }

    /// The order a posting is of, where the record links one: its fee inputs, its posting
    /// inputs, the cause its term is applied to, or the execution it posts.
    pub fn posting_order_id(&self, id: &str) -> Option<&str> {
        if let Some(inputs) = self.order_fee_inputs.get(id) {
            return Some(inputs.order_id.as_str());
        }
        if let Some(order) = self.posting_inputs.get(id).and_then(|inputs| inputs.order_id.as_deref()) {
            return Some(order);
        }
        if let Some(order) = self.posting_terms.get(id).and_then(|evidence| evidence.order_id.as_deref()) {
            return Some(order);
        }
        self.execution_postings.get(id).map(|(order, _)| order.as_str())
    }

    /// The statement of total cash received at `cut`, as placement reads it.
    fn stated(&self, cut: u64) -> Option<Stated<'_>> {
        let attested = self.cash_attestations.get(&cut)?;
        Some(Stated {
            cut,
            received_wall_ns: attested.received_wall_ns,
            as_of: attested.as_of.as_ref(),
        })
    }

    fn placeable<'a>(
        &'a self,
        id: &str,
        posting: &'a PostingRecord,
        own: &BTreeSet<String>,
    ) -> Placeable<'a> {
        Placeable {
            cut: posting.cut,
            booked: posting.effective_at.as_ref(),
            own: own.contains(id),
        }
    }

    /// The account's opening (ACCEPTANCE B2): the first statement of total cash received at or
    /// after custody began, relative to which every posting received so far is placed
    /// ([`place`]). A posting nothing places moves the opening to a later statement; it is never
    /// taken as part of the account's change.
    pub fn opening(
        &self,
        custody: u64,
        own: &BTreeSet<String>,
        clock: Option<ClockBound>,
    ) -> Option<u64> {
        'statements: for (cut, attested) in self.cash_attestations.range(custody..) {
            let stated = Stated {
                cut: *cut,
                received_wall_ns: attested.received_wall_ns,
                as_of: attested.as_of.as_ref(),
            };
            for (id, posting) in &self.postings {
                if !posting.amount.is_zero()
                    && place(&self.placeable(id, posting, own), &stated, clock)
                        == Placement::Unplaced
                {
                    continue 'statements;
                }
            }
            return Some(*cut);
        }
        None
    }

    /// The postings after the statement at `cut`, in posting-id order.
    pub fn after(
        &self,
        cut: u64,
        own: &BTreeSet<String>,
        clock: Option<ClockBound>,
    ) -> Vec<(&String, &PostingRecord)> {
        let Some(stated) = self.stated(cut) else {
            return Vec::new();
        };
        self.postings
            .iter()
            .filter(|(id, posting)| {
                place(&self.placeable(id, posting, own), &stated, clock) == Placement::After
            })
            .collect()
    }

    /// The conservation law from the account's opening (ACCEPTANCE B2): each total stated after
    /// it is the one before plus the postings after the opening received between the two, so
    /// every total is the opening's plus every posting since. A total they do not explain
    /// leaves the account pending (the posting that explains it has not arrived, or the account
    /// moved without one), never refuted, since nothing states the postings are complete. Nothing
    /// before the opening is a condition.
    fn check_opening_cash(
        &self,
        custody: Option<u64>,
        own: &BTreeSet<String>,
        clock: Option<ClockBound>,
    ) -> Verdict<Q> {
        if !self.conflicts.is_empty() {
            return Verdict::Rejected {
                reason: RejectReason::AccountConflict,
            };
        }
        let Some(opening) = custody.and_then(|custody| self.opening(custody, own, clock)) else {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        };
        let Some(attested) = self.cash_attestations.get(&opening) else {
            return Verdict::Rejected {
                reason: RejectReason::AttestationMissing,
            };
        };
        let mut after: Vec<&PostingRecord> = self
            .after(opening, own, clock)
            .into_iter()
            .map(|(_, posting)| posting)
            .collect();
        after.sort_by_key(|posting| posting.cut);
        let mut previous = attested.total_cash.clone();
        let mut next = 0;
        for (cut, later) in self.cash_attestations.range(opening + 1..) {
            let mut between = Vec::new();
            while let Some(posting) = after.get(next).filter(|posting| posting.cut < *cut) {
                between.push(posting.amount.clone());
                next += 1;
            }
            if !conservation_admits(&check_explained(
                Coordinate::Cash,
                &previous,
                &between,
                &later.total_cash,
            )) {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            }
            previous = later.total_cash.clone();
        }
        Verdict::Established { checked: previous }
    }
}

/// Where a posting stands relative to a statement of an account.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Placement {
    /// The statement reflects it.
    Within,
    /// It came after the statement, which does not reflect it.
    After,
    /// Nothing stated places it on either side.
    Unplaced,
}

/// The measured distance between this desk's wall clock and UTC, and where on that clock custody
/// of the origin began.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClockBound {
    pub custody_wall_ns: u64,
    /// The largest distance from UTC that a reading of the wall clock has, as measured: the
    /// offset's magnitude plus its uncertainty, from the tightest time authority.
    pub bound_ns: u64,
}

/// A posting as placement reads it: its receipt, the venue's booking instant where stated, and
/// whether it is of an order the desk sent.
pub struct Placeable<'a> {
    pub cut: u64,
    pub booked: Option<&'a UtcInstant>,
    pub own: bool,
}

/// A statement as placement reads it: its receipt, on the cut and on the desk's wall clock, and
/// the venue's instant for its figures where it states one.
pub struct Stated<'a> {
    pub cut: u64,
    pub received_wall_ns: u64,
    pub as_of: Option<&'a UtcInstant>,
}

/// Where `posting` stands relative to `stated`.
///
/// On one clock the venue's own instants decide: booked strictly before the statement's instant,
/// the posting is within it; strictly after, after it; otherwise nothing places it. Off that
/// clock, receipt decides what it can. A posting received before the statement, or in the same
/// reply, was booked before the venue served the statement, so it is within. A posting of an order the desk sent came after
/// the statement: the desk orders only on a statement it holds. Of the rest, a booking instant
/// before custody began, by the measured bound, is within any statement received since, and one
/// after the statement's receipt, by the bound, is after it. Nothing else places a posting.
pub fn place(posting: &Placeable, stated: &Stated, clock: Option<ClockBound>) -> Placement {
    if let (Some(at), Some(booked)) = (stated.as_of, posting.booked) {
        if at.clock() == booked.clock() {
            return if booked.strictly_before(at) {
                Placement::Within
            } else if at.strictly_before(booked) {
                Placement::After
            } else {
                Placement::Unplaced
            };
        }
    }
    if posting.cut <= stated.cut {
        return Placement::Within;
    }
    if posting.own {
        return Placement::After;
    }
    match (posting.booked, clock) {
        (Some(booked), Some(clock)) => {
            // A bound past either end of the wall clock's range places nothing on that side.
            let begun = clock
                .custody_wall_ns
                .checked_sub(clock.bound_ns)
                .map(utc_from_wall_ns);
            let received = stated
                .received_wall_ns
                .checked_add(clock.bound_ns)
                .map(utc_from_wall_ns);
            if begun.is_some_and(|begun| booked.strictly_before(&begun)) {
                Placement::Within
            } else if received.is_some_and(|received| received.strictly_before(booked)) {
                Placement::After
            } else {
                Placement::Unplaced
            }
        }
        (Some(_), None) | (None, _) => Placement::Unplaced,
    }
}

/// One immutable revision of an issuer governing source document.
#[derive(Clone, PartialEq, Eq)]
pub struct SourceRevision {
    pub version: SourceVersion,
    pub version_tag: Option<String>,
    pub published_at: Option<UtcInstant>,
    pub effective_at: Option<UtcInstant>,
    pub observed_at: Stamp,
    pub observed_cut: u64,
    pub record: Mag,
    pub supersedes: Option<Digest>,
    pub content_type: Option<String>,
    pub body: Option<crate::source::RetainedSourceDocument>,
    pub body_len: Option<u64>,
    pub body_stored: bool,
}

impl SourceRevision {
    /// Source admission uses only bytes whose digest and recorded length were checked. The
    /// blob-storage flag records physical availability; it does not replace retained evidence.
    pub fn has_body(&self) -> bool {
        self.body.is_some()
    }
}

/// Genuine normative conflict where two or more distinct digests compete for the same source
/// without an issuer-declared amendment order.
#[derive(Clone, PartialEq, Eq)]
pub struct NormativeConflict {
    pub source: Source,
    pub competing: Vec<SourceRevision>,
    pub detected_cut: u64,
}

/// Explicit external-world unavailability returned by an issuer archive (e.g. HTTP 404/410).
#[derive(Clone, PartialEq, Eq)]
pub struct SourceArchiveUnavailable {
    pub status_code: u16,
    pub detail: String,
    pub observed_utc: Option<UtcInstant>,
    pub observed_cut: u64,
}

/// Ordered issuer amendment lineage (`RevisionLog`) for one governing source, separating ordered
/// issuer amendments (by publication/effective timestamp or explicit `supersedes` link — never by
/// fetch order) from genuine normative conflicts.
#[derive(Clone)]
pub struct SourceLineage {
    pub source: Source,
    pub revisions: Vec<SourceRevision>,
    pub active_index: usize,
    pub conflicts: Vec<NormativeConflict>,
    pub unavailable: Option<SourceArchiveUnavailable>,
}

fn compare_revision_precedence(a: &SourceRevision, b: &SourceRevision) -> Option<Cmp> {
    if b.supersedes.as_ref() == Some(&a.version.digest) {
        return Some(Cmp::Less);
    }
    if a.supersedes.as_ref() == Some(&b.version.digest) {
        return Some(Cmp::Greater);
    }
    if let (Some(pa), Some(pb)) = (&a.published_at, &b.published_at) {
        let ord = pa.ticks_ns().compare(pb.ticks_ns());
        if !matches!(ord, Cmp::Equal) {
            return Some(ord);
        }
    }
    if let (Some(ea), Some(eb)) = (&a.effective_at, &b.effective_at) {
        let ord = ea.ticks_ns().compare(eb.ticks_ns());
        if !matches!(ord, Cmp::Equal) {
            return Some(ord);
        }
    }
    None
}

impl SourceLineage {
    fn new_with_revision(rev: SourceRevision) -> Self {
        let source = rev.version.source.clone();
        Self {
            source,
            revisions: vec![rev],
            active_index: 0,
            conflicts: Vec::new(),
            unavailable: None,
        }
    }

    pub fn active(&self) -> Option<&SourceRevision> {
        self.revisions.get(self.active_index)
    }

    pub fn has_conflict(&self) -> bool {
        !self.conflicts.is_empty()
    }

    /// Record one issuer-served revision into canonical publication/amendment order (never using
    /// fetch arrival order to override legal precedence).
    fn record_revision(&mut self, incoming: SourceRevision) {
        self.unavailable = None;
        if let Some(existing) = self
            .revisions
            .iter_mut()
            .find(|r| r.version.digest == incoming.version.digest)
        {
            if existing.version_tag.is_none() {
                existing.version_tag = incoming.version_tag;
            }
            if existing.published_at.is_none() {
                existing.published_at = incoming.published_at;
            }
            if existing.effective_at.is_none() {
                existing.effective_at = incoming.effective_at;
            }
            if existing.supersedes.is_none() {
                existing.supersedes = incoming.supersedes;
            }
            if existing.content_type.is_none() {
                existing.content_type = incoming.content_type;
            }
            if existing.body.is_none() {
                existing.body = incoming.body;
            }
            if existing.body_len.is_none() {
                existing.body_len = incoming.body_len;
            }
            if incoming.body_stored {
                existing.body_stored = true;
            }
            return;
        }

        let Some(active) = self.revisions.get(self.active_index).cloned() else {
            self.revisions.push(incoming);
            self.active_index = 0;
            return;
        };

        match compare_revision_precedence(&active, &incoming) {
            Some(Cmp::Less) => {
                // Incoming revision strictly supersedes / postdates active revision: advance head
                // cleanly (clearing prior conflicts only if incoming explicitly supersedes them).
                let supersedes_conflict = incoming.supersedes.is_some();
                self.revisions.push(incoming);
                self.active_index = self.revisions.len() - 1;
                if supersedes_conflict {
                    self.conflicts.clear();
                }
            }
            Some(Cmp::Greater) => {
                // Out-of-order fetch of an older historical revision: insert chronologically
                // before active without downgrading the governing head!
                let insert_pos = self.active_index;
                self.revisions.insert(insert_pos, incoming);
                self.active_index += 1;
            }
            Some(Cmp::Equal) | None => {
                // Two distinct digests with no issuer-established amendment precedence: retain
                // both competing interpretations explicitly as a genuine normative conflict.
                let detected_cut = incoming.observed_cut;
                self.revisions.push(incoming.clone());
                if let Some(existing_conflict) = self.conflicts.last_mut() {
                    if !existing_conflict
                        .competing
                        .iter()
                        .any(|r| r.version.digest == incoming.version.digest)
                    {
                        existing_conflict.competing.push(incoming);
                    }
                } else {
                    self.conflicts.push(NormativeConflict {
                        source: self.source.clone(),
                        competing: vec![active, incoming],
                        detected_cut,
                    });
                }
            }
        }
    }

    pub fn resolution(&self) -> SourceResolution {
        if !self.conflicts.is_empty() {
            let competing: Vec<SourceVersion> = self
                .conflicts
                .iter()
                .flat_map(|c| c.competing.iter().map(|r| r.version.clone()))
                .collect();
            return SourceResolution::NormativeConflict { competing };
        }
        if let Some(active) = self.active() {
            return SourceResolution::Active {
                version: active.version.clone(),
                record: active.record.clone(),
                has_body: active.has_body(),
                revision_count: self.revisions.len(),
            };
        }
        if let Some(unavail) = &self.unavailable {
            return SourceResolution::Unavailable {
                status_code: unavail.status_code,
                detail: unavail.detail.clone(),
            };
        }
        SourceResolution::Unacquired
    }
}

/// Positive MECE source resolution read from [`SourceLineage`].
#[derive(Clone, PartialEq, Eq)]
pub enum SourceResolution {
    Active {
        version: SourceVersion,
        record: Mag,
        has_body: bool,
        revision_count: usize,
    },
    NormativeConflict {
        competing: Vec<SourceVersion>,
    },
    Unavailable {
        status_code: u16,
        detail: String,
    },
    Unacquired,
}

/// The operator's standing mandate: the origins the desk acts on, and where the mandate began.
/// It states no amount. What an order may commit is what its pool holds, by
/// [`View::check_funded`]. The latest word states the acting origins.
#[derive(Clone)]
pub struct WordState {
    pub acting: Vec<String>,
    pub started_cut: u64,
    /// Where custody of each origin began: the cut and wall instant of the first word that named
    /// it as acting. That instant is the origin's trading inception (ACCEPTANCE B2).
    pub custody: BTreeMap<String, (u64, u64)>,
}

/// Active worst-case cash & loss reserve held against an open, unproven, or filled-awaiting-balance
/// submitted order, retaining wire-body provenance and governing term revisions active at submit.
#[derive(Clone)]
pub struct Reserve {
    pub client_order_id: String,
    pub origin: String,
    pub account: String,
    pub asset: Asset,
    pub worst_debit: Q,
    pub original_debit: Q,
    pub worst_loss: Q,
    pub order_intent: Option<OrderIntent>,
    pub listing: Option<Agreement>,
    pub body_sha256: Option<Digest>,
    pub body_bytes: u64,
    pub governing_term_sources: Vec<SourceVersion>,
    /// Last confirmed dispatch outcome (`Accepted` / `WireUncertain`). Prevents duplicate or stale
    /// `PreSendRefused` / `VenueRejected` records from ever wiping an active/in-flight reserve.
    pub dispatch_status: Option<DispatchOutcome>,
    /// Set once a terminal fill arrives; buying-power reserve stays held until a newer
    /// `BalanceAttested` (`cut > terminal_cut`) confirms the balance reflects the fill debit.
    pub terminal_filled_cut: Option<u64>,
}

#[derive(Clone)]
struct OrderPostingClosure {
    asset: Asset,
    posting_ids: Vec<String>,
    remaining_debit: Q,
}

/// Durable prospective forecast recorded strictly before settlement.
#[derive(Clone)]
pub struct ForecastRecord {
    pub cut: u64,
    pub model_training_cut: u64,
    pub listing: Agreement,
    pub probabilities: Vec<Q>,
    pub stamp: Stamp,
}

/// Canonical status of a listing's public scheduled trading close instant, derived strictly from
/// declared venue trading-close evidence (`term:close time`). Never inferred from observation
/// wall-clock, settlement measurement `window_end`, or administrative `end_date`/`expiration_time`.
#[derive(Clone, PartialEq, Eq)]
pub enum ScheduledTradingClose {
    /// Venue evidence declares one unambiguous scheduled trading close instant.
    Declared(UtcInstant),
    /// Resolved declarations contain multiple distinct trading close instants without supersession.
    Conflicting(Vec<UtcInstant>),
    /// Venue evidence does not declare a scheduled trading close instant.
    Absent,
}

impl Listing {
    /// Preserve independent declarations, including a conflicting public close.
    fn declare_instant_from(&mut self, field: &[u8], target: &[u8]) -> bool {
        let source = Quantity::of(Scoped::of(b"term", field));
        let mut found = false;
        for index in 0..self.params.len() {
            let param = &self.params[index];
            if param.quantity != source || !matches!(param.value, ParamValue::Instant { .. }) {
                continue;
            }
            let declared = Param {
                quantity: Quantity::of(Scoped::of(b"term", target)),
                value: param.value.clone(),
            };
            if !self.params.contains(&declared) {
                self.params.push(declared);
            }
            found = true;
        }
        found
    }

    fn bind_broker_close(&mut self, has_schedule: bool) {
        let field = |name: &[u8]| {
            self.params
                .iter()
                .find(|p| p.quantity.id().code() == name)
                .map(|p| &p.value)
        };
        let Some(ParamValue::Instant { value: broker }) = field(b"broker last trade") else {
            return;
        };
        let named = field(b"question_time");
        let session = matches!(
            field(b"broker session boundary"),
            Some(ParamValue::Flag { value: true })
        );
        // The same timestamp can be reported by both calendars and by
        // field 4. A different question time then requires the product law.
        let confirmed = matches!(named, Some(ParamValue::Instant { value })
        if broker.ticks_ns() == value.ticks_ns());
        if confirmed || !(has_schedule || session && named.is_some()) {
            self.declare_instant_from(b"broker last trade", b"close time");
        }
    }

    /// A schedule can equate the observation time with the close. Strikes
    /// and answer sides on that observation then share one event identity.
    fn fixing(&self, term: &VenueTermRecord, underlier: &str) -> Option<Agreement> {
        let when = self.unique_instant(b"resolution time")?;
        if !matches!(self.scheduled_trading_close(), ScheduledTradingClose::Declared(close)
            if close.ticks_ns() == when.ticks_ns())
        {
            return None;
        }
        let Int::Of {
            sign: Sign::Pos,
            mag,
        } = when.ticks_ns()
        else {
            return None;
        };
        let Mag::Small { value: ns } = mag.as_mag() else {
            return None;
        };
        let field = Quantity::of(Scoped::of(b"term", underlier.as_bytes()));
        let mut ids = self.params.iter().filter(|p| p.quantity == field);
        let ParamValue::Scalar {
            value: Q::Of {
                sign: Sign::Pos,
                size,
            },
        } = &ids.next()?.value
        else {
            return None;
        };
        if !size.denom().is_one() || ids.next().is_some() {
            return None;
        }
        let Mag::Small { value: id } = size.numer().as_mag() else {
            return None;
        };
        let key = format!(
            "{}:{}:{}:{id}:{ns}",
            term.origin.len(),
            term.origin,
            term.id
        );
        Some(Agreement::of(Scoped::of(b"fixing", key.as_bytes())))
    }

    /// Resolve this listing's canonical scheduled trading close instant strictly from explicit
    /// `term:close time` instant parameters (never falling back to `window_end`, `end_date`,
    /// `expiration_time`, or wall clock).
    pub fn scheduled_trading_close(&self) -> ScheduledTradingClose {
        let close_q = Quantity::of(Scoped::of(b"term", b"close time"));
        let mut distinct: Vec<UtcInstant> = Vec::new();
        for param in &self.params {
            if param.quantity == close_q {
                if let ParamValue::Instant { value } = &param.value {
                    if !distinct
                        .iter()
                        .any(|prev| prev.ticks_ns() == value.ticks_ns())
                    {
                        distinct.push(value.clone());
                    }
                }
            }
        }
        match distinct.len() {
            0 => ScheduledTradingClose::Absent,
            1 => ScheduledTradingClose::Declared(distinct.remove(0)),
            _ => {
                distinct.sort_by(|a, b| match a.ticks_ns().compare(b.ticks_ns()) {
                    Cmp::Less => std::cmp::Ordering::Less,
                    Cmp::Equal => std::cmp::Ordering::Equal,
                    Cmp::Greater => std::cmp::Ordering::Greater,
                });
                ScheduledTradingClose::Conflicting(distinct)
            }
        }
    }

    /// Resolve this listing's declared settlement measurement window end (`term:window_end`),
    /// distinct from scheduled trading close (`term:close time`) and administrative `term:end_date`.
    pub fn declared_settlement_window_end(&self) -> Option<UtcInstant> {
        self.unique_instant(b"window_end")
    }

    fn unique_instant(&self, field: &[u8]) -> Option<UtcInstant> {
        let quantity = Quantity::of(Scoped::of(b"term", field));
        let mut found: Option<UtcInstant> = None;
        for param in &self.params {
            if param.quantity == quantity {
                if let ParamValue::Instant { value } = &param.value {
                    match &found {
                        None => found = Some(value.clone()),
                        Some(prev) if prev.ticks_ns() == value.ticks_ns() => {}
                        Some(_) => return None,
                    }
                }
            }
        }
        found
    }
}

/// One canonical world view folded from events.
#[derive(Default, Clone)]
pub struct View {
    cut: u64,
    session_start: u64,
    /// For each entity, the digest of the last declaration recorded for it
    /// ([`Event::declares`]).
    declared: BTreeMap<Vec<u8>, [u8; 32]>,
    /// Latest physical decision sequence and its exclusive valuation cut.
    decision_receipt: Option<(u64, u64)>,
    last_stamp: Option<Stamp>,
    /// Every name and inline passage the stored listings and agreements hold, once.
    names: stored::Names,
    listings: BTreeMap<Key, stored::StoredListing>,
    /// Each stored listing's (code, registry) by number, so a listing is found by its code
    /// without reading every listing.
    listing_codes: BTreeSet<(u32, u32)>,
    agreements: BTreeMap<Key, stored::StoredAgreement>,
    /// Account-private terms keyed strictly by `(origin, account, scope_key)` — never merged into
    /// public `agreements` or `resolved_listing()`.
    account_terms: BTreeMap<AccountTermKey, AgreementEntry>,
    keeper_reports: keeper::Reports,
    /// Account-private lifecycle transitions (e.g. order-group updates) keyed strictly by
    /// `(origin, account, target_key)` — never merged into public `lifecycle_signals`.
    account_lifecycles: BTreeMap<AccountTermKey, Vec<LifecycleRecord>>,
    /// Source-attributed, effective-dated venue terms loaded from `rows/sources/*.json` or tape,
    /// keyed by `(origin, term_id)`.
    venue_terms: BTreeMap<(String, String), VenueTermRecord>,
    venue_term_records: BTreeMap<(String, String), Vec<Mag>>,
    liquidity_reservations: BTreeMap<ReserveKey, crate::liquidity::RecordedLiquidityReservation>,
    liquidity_reservation_conflicts: BTreeSet<ReserveKey>,
    liquidity_dispatches: BTreeMap<ReserveKey, Vec<(u64, DispatchOutcome)>>,
    /// Reverse ownership index, independent of which socket is published.
    socket_books: BTreeSet<(String, u64, Key)>,
    /// Every full socket book is owned exactly once. Published books live
    /// in full_books, the other sockets in alternate_books. Switching moves
    /// the coherent book, including its history, without copying either.
    alternate_books: BTreeMap<SocketBookKey, Book>,
    full_books: BTreeMap<BookKey, Book>,
    top_quotes: BTreeMap<BookKey, TopQuote>,
    origin_epoch: BTreeMap<String, u64>,
    maintenance_active: BTreeMap<String, bool>,
    payout_fixes: BTreeMap<Key, PayoutFix>,
    stream_ticks: BTreeMap<StreamTickKey, StreamTickState>,
    official_releases: BTreeMap<ReleaseKey, OfficialReleaseState>,
    observations:
        BTreeMap<crate::release::Series, Vec<std::sync::Arc<crate::release::Observation>>>,
    lifecycle_signals: BTreeMap<Key, Vec<LifecycleRecord>>,
    clock_truths: BTreeMap<Key, ClockTruth>,
    accounts: BTreeMap<AccountKey, AccountLedger>,
    account_positions: BTreeMap<(String, String), AccountPositions>,
    open_rfqs: BTreeMap<(String, String), RfqRecord>,
    source_lineages: BTreeMap<Key, SourceLineage>,
    /// Private account-scoped documentary evidence (`Event::AccountSourceServed`), completely
    /// isolated from public governing `source_lineages`, `reading::Corpus`, and `rust/latent`.
    account_evidence_lineages: BTreeMap<Key, SourceLineage>,
    word: Option<WordState>,
    open_reserves: BTreeMap<ReserveKey, Reserve>,
    order_posting_closures: BTreeMap<ReserveKey, OrderPostingClosure>,
    recoveries: recovery::Recoveries,
    /// Map `(origin, account, exchange_order_id) -> client_order_id` populated from order statuses
    /// so late exchange fills and cancel-relief checks resolve their custody reserve deterministically.
    order_id_to_client: BTreeMap<(String, String, String), String>,
    // (origin, account, API client, native address) -> permanent order identities.
    order_addresses: BTreeMap<(String, String, String, String), BTreeSet<String>>,
    /// Conservative sentinel retaining `(asset, worst_loss)` for orders released on an observed
    /// terminal zero-fill status; if a late exchange `Fill` arrives afterward (e.g. Kalshi
    /// terminal-before-fills ordering), its `worst_loss` is immediately promoted to
    /// `committed_filled_loss` so `--word` exposure can never leak.
    released_zero_fill_reserves: BTreeMap<ReserveKey, (Asset, Q)>,
    /// Cumulative worst-case loss committed by filled orders that already exited `open_reserves`,
    /// preserving the `--word` loss bound across terminal fills and restarts.
    committed_filled_loss: BTreeMap<ReserveKey, (Asset, Q)>,
    forecasts: Vec<ForecastRecord>,
    trade_prints: u64,
}

fn upsert_params(target: &mut Vec<Param>, incoming: &[Param]) {
    for p in incoming {
        if let Some(slot) = target.iter_mut().find(|old| old.quantity == p.quantity) {
            slot.value = p.value.clone();
        } else {
            target.push(p.clone());
        }
    }
}

fn push_unique_record(records: &mut Vec<Mag>, rec: Mag) {
    if !records.iter().any(|r| r == &rec) {
        records.push(rec);
    }
}

fn valid_probabilities(probs: &[Q]) -> bool {
    if probs.is_empty() {
        return false;
    }
    let mut sum = Q::zero();
    for p in probs {
        if p.is_negative() || matches!(p.compare(&Q::one()), Cmp::Greater) {
            return false;
        }
        sum = sum.add(p);
    }
    sum == Q::one()
}

impl View {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn cut(&self) -> Mag {
        Mag::from_u64(self.cut)
    }

    pub fn cut_u64(&self) -> u64 {
        self.cut
    }

    /// The digest of the last declaration recorded for `entity` ([`Event::declares`]): whether
    /// a declaration would say anything this state has not already been told.
    pub fn last_declared(&self, entity: &[u8]) -> Option<&[u8; 32]> {
        self.declared.get(entity)
    }

    pub fn record_decision_receipt(&mut self, seq: u64, valuation: u64) {
        self.decision_receipt = Some((seq, valuation));
    }

    pub fn decision_receipt(&self) -> Option<(u64, u64)> {
        self.decision_receipt
    }

    pub fn last_stamp(&self) -> Option<Stamp> {
        self.last_stamp
    }

    /// Current deterministic UTC instant from the latest non-zero tape receipt stamp in `View`.
    pub fn current_utc(&self) -> Option<UtcInstant> {
        self.last_stamp
            .filter(|s| s.wall_ns > 0)
            .map(|s| utc_from_wall_ns(s.wall_ns))
    }

    pub fn venue_terms(&self) -> &BTreeMap<(String, String), VenueTermRecord> {
        &self.venue_terms
    }

    pub fn venue_term_records(&self, origin: &str, term_id: &str) -> &[Mag] {
        match self
            .venue_term_records
            .get(&(origin.to_owned(), term_id.to_owned()))
        {
            Some(records) => records.as_slice(),
            None => &[],
        }
    }

    /// The order identity is immutable, including its original source-bound resource use.
    /// Identical replay is idempotent. A conflicting duplicate remains a recorded conflict.
    pub fn record_liquidity_reservation(
        &mut self,
        key: ReserveKey,
        reservation: crate::liquidity::RecordedLiquidityReservation,
    ) -> Result<(), crate::liquidity::LiquidityReservationConflict> {
        if self.liquidity_reservation_conflicts.contains(&key) {
            return Err(crate::liquidity::LiquidityReservationConflict { key });
        }
        match self.liquidity_reservations.get(&key) {
            Some(existing) if existing != &reservation => {
                self.liquidity_reservation_conflicts.insert(key.clone());
                Err(crate::liquidity::LiquidityReservationConflict { key })
            }
            Some(_) => Ok(()),
            None => {
                self.liquidity_reservations.insert(key, reservation);
                Ok(())
            }
        }
    }

    pub fn liquidity_reservations(
        &self,
    ) -> &BTreeMap<ReserveKey, crate::liquidity::RecordedLiquidityReservation> {
        &self.liquidity_reservations
    }

    pub fn liquidity_reservation_conflicts(&self) -> &BTreeSet<ReserveKey> {
        &self.liquidity_reservation_conflicts
    }

    pub fn liquidity_dispatches(&self) -> &BTreeMap<ReserveKey, Vec<(u64, DispatchOutcome)>> {
        &self.liquidity_dispatches
    }

    pub fn trade_print_count(&self) -> u64 {
        self.trade_prints
    }

    /// Exact public governing document version retained on this replay (strictly excluding private
    /// account frames stored in `account_evidence_lineages`).
    pub fn retained_governing_document(
        &self,
        version: &SourceVersion,
    ) -> Option<&crate::source::RetainedSourceDocument> {
        self.source_lineages
            .get(&scoped_key(version.source.id()))?
            .revisions
            .iter()
            .find(|revision| revision.version == *version)?
            .body
            .as_ref()
    }

    /// Exact private account documentary evidence version retained on this replay.
    pub fn retained_account_evidence(
        &self,
        version: &SourceVersion,
    ) -> Option<&crate::source::RetainedSourceDocument> {
        self.account_evidence_lineages
            .get(&scoped_key(version.source.id()))?
            .revisions
            .iter()
            .find(|revision| revision.version == *version)?
            .body
            .as_ref()
    }

    /// Exact document version retained on this replay for conservation verification, across both
    /// public governing documents (posting laws) and private account evidence (raw occurrence,
    /// attestation, and history-walk frames). A digest-only observation cannot establish it.
    pub fn retained_source(
        &self,
        version: &SourceVersion,
    ) -> Option<&crate::source::RetainedSourceDocument> {
        self.retained_governing_document(version)
            .or_else(|| self.retained_account_evidence(version))
    }

    pub fn has_retained_source(&self, version: &SourceVersion) -> bool {
        self.retained_source(version).is_some()
    }

    pub fn is_in_maintenance(&self, origin: &str) -> bool {
        matches!(self.maintenance_active.get(origin), Some(true))
    }

    fn advance_clock(&mut self, cut: u64, stamp: Stamp) {
        if cut >= self.cut {
            if let Some(next) = cut.checked_add(1) {
                self.cut = next;
            }
        }
        self.last_stamp = Some(match self.last_stamp {
            Some(prev) => Stamp {
                wall_ns: prev.wall_ns.max(stamp.wall_ns),
                monotonic_ns: prev.monotonic_ns.max(stamp.monotonic_ns),
            },
            None => stamp,
        });
    }

    /// Advance the cut and timestamp for a record that carries no domain events.
    pub fn advance(&mut self, cut: u64, stamp: Stamp) {
        self.advance_clock(cut, stamp);
    }

    /// Apply one canonical domain `Event` at `cut` and `stamp`.
    pub fn apply(&mut self, cut: u64, stamp: Stamp, event: &Event) {
        self.apply_delivery(cut, stamp, event, false, None);
    }

    /// Apply an event after resolving its transport sequence at session scope.
    pub fn apply_delivery(&mut self, cut: u64, stamp: Stamp, event: &Event, sequenced: bool, sending_wall_ns: Option<u64>) {
        self.apply_event(cut, stamp, event, sequenced, sending_wall_ns, None);
    }

    fn apply_event(&mut self, cut:u64, stamp:Stamp, event:&Event, sequenced:bool, sending_wall_ns:Option<u64>, prepared:Option<(DepthSide,DepthSide)>) {
        // The exclusive high watermark proves this receipt is new on the
        // ordered path. Preserve exact deduplication for replayed cuts too.
        let fresh_cut = cut >= self.cut && cut != u64::MAX;
        self.advance_clock(cut, stamp);
        let rec_mag = Mag::from_u64(cut);
        if let Some((entity, digest)) = event.declares() {
            self.declared.insert(entity, digest);
        }

        match event {
            Event::ListingDeclared {
                listing,
                constituting_source,
                params,
                legs,
            } => {
                let key = scoped_key(listing.id());
                let source = self.names.name(constituting_source.id());
                let stated: Vec<stored::StoredParam> =
                    params.iter().map(|p| self.names.store_param(p)).collect();
                let stated_legs: Vec<stored::StoredLeg> =
                    legs.iter().map(|l| self.names.store_leg(l)).collect();
                match self.listings.get_mut(&key) {
                    Some(existing) => {
                        let changed = existing.constituting_source != source
                            || stated.iter().any(|p| !existing.params.contains(p))
                            || (!stated_legs.is_empty() && existing.legs != stated_legs);
                        existing.constituting_source = source;
                        stored::upsert(&mut existing.params, stated);
                        if !stated_legs.is_empty() {
                            existing.legs = stated_legs;
                        }
                        if changed {
                            push_unique_record(&mut existing.records, rec_mag);
                        }
                    }
                    None => {
                        let mut deduped = Vec::new();
                        stored::upsert(&mut deduped, stated);
                        let agreement = self.names.name(listing.id());
                        self.listing_codes.insert((agreement.code, agreement.registry));
                        self.listings.insert(
                            key,
                            stored::StoredListing {
                                agreement,
                                constituting_source: source,
                                params: deduped,
                                legs: stated_legs,
                                records: vec![rec_mag],
                            },
                        );
                    }
                }
            }
            Event::AgreementTerms { agreement, params } => {
                let key = scoped_key(agreement.id());
                let stated: Vec<stored::StoredParam> =
                    params.iter().map(|p| self.names.store_param(p)).collect();
                let question_time = self.names.find(b"question_time");
                let entry = self.agreements.entry(key).or_default();
                let changed = stated.iter().any(|p| !entry.params.contains(p));
                // A question revision replaces all coordinates parsed from that
                // question, including when the new wording omits a precise time.
                if changed && params.iter().any(|p| p.quantity.id().code() == b"question") {
                    if let Some(question_time) = question_time {
                        entry.params.retain(|p| p.quantity.code != question_time);
                    }
                }
                stored::upsert(&mut entry.params, stated);
                if changed || entry.records.is_empty() {
                    push_unique_record(&mut entry.records, rec_mag);
                }
            }
            Event::AccountTerms {
                replace_scope,
                origin,
                account,
                scope,
                params,
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(scope.id()));
                let entry = self.account_terms.entry(key).or_default();
                let changed = (*replace_scope && entry.params.len() != params.len())
                    || params.iter().any(|p| !entry.params.contains(p));
                if *replace_scope {
                    entry.params.clear();
                }
                upsert_params(&mut entry.params, params);
                if changed || entry.records.is_empty() {
                    push_unique_record(&mut entry.records, rec_mag);
                }
            }
            Event::AccountLifecycle {
                origin,
                account,
                target,
                kind,
                detail,
                effective_at,
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(target.id()));
                self.account_lifecycles
                    .entry(key)
                    .or_default()
                    .push(LifecycleRecord {
                        origin: origin.clone(),
                        target: target.clone(),
                        kind: *kind,
                        detail: detail.clone(),
                        effective_at: effective_at.clone(),
                        stamp,
                        cut,
                    });
            }
            Event::VenueTermDeclared(record) => {
                push_unique_record(
                    self.venue_term_records
                        .entry((record.origin.clone(), record.id.clone()))
                        .or_default(),
                    rec_mag.clone(),
                );
                self.venue_terms
                    .insert((record.origin.clone(), record.id.clone()), record.clone());
            }
            Event::BookSnapshot {
                origin,
                stream_id,
                listing,
                extent,
                bids,
                asks,
                sequence,
            } => {
                if self.is_in_maintenance(origin) {
                    return;
                }
                let listing_key = scoped_key(listing.id());
                let key = (origin.clone(), listing_key.clone());
                let epoch = self.epoch_of(origin);
                match extent {
                    BookExtent::Full => {
                        let skey = (origin.clone(), listing_key, *stream_id);
                        let current = self
                            .full_books
                            .get(&key)
                            .filter(|book| book.stream_id == *stream_id)
                            .or_else(|| self.alternate_books.get(&skey));
                        let accept = match current {
                            Some(cur) if cur.epoch == epoch => match (cur.last_sequence, *sequence)
                            {
                                (Some(old), Some(new)) => new >= old,
                                (Some(_), None) => false,
                                (None, _) => true,
                            },
                            Some(_) | None => true,
                        };
                        if accept {
                            let (clean_bids, clean_asks) = match prepared {
                                Some(levels) => levels,
                                None => (DepthSide::from_wire(bids, true), DepthSide::from_wire(asks, false)),
                            };
                            let book = Book {
                                origin: origin.clone(),
                                stream_id: *stream_id,
                                listing: listing.clone(),
                                extent: BookExtent::Full,
                                bids: clean_bids,
                                asks: clean_asks,
                                last_sequence: *sequence,
                                sequence_run: (sequenced && sequence.is_some()).then_some(cut),
                                sending_wall_ns,
                                epoch,
                                updated_at: stamp,
                                cut,
                                records: vec![rec_mag.clone()],
                            };
                            self.alternate_books.remove(&skey);
                            self.socket_books
                                .insert((origin.clone(), *stream_id, skey.1));
                            self.publish_book(key, book);
                        }
                    }
                    BookExtent::Top => {
                        let accept = match self.top_quotes.get(&key) {
                            Some(cur) if cur.epoch == epoch => match (cur.sequence, *sequence) {
                                (Some(old), Some(new)) => new >= old,
                                (Some(_), None) | (None, _) => true,
                            },
                            Some(_) | None => true,
                        };
                        if accept {
                            self.top_quotes.insert(
                                key,
                                TopQuote {
                                    stream_id: *stream_id,
                                    origin: origin.clone(),
                                    listing: listing.clone(),
                                    bids: clean_and_sort_levels(bids, true),
                                    asks: clean_and_sort_levels(asks, false),
                                    sequence: *sequence,
                                    epoch,
                                    updated_at: stamp,
                                    cut,
                                },
                            );
                        }
                    }
                }
            }
            Event::BookUpdates {
                origin,
                stream_id,
                listing,
                updates,
                sequence,
            } => {
                if self.is_in_maintenance(origin) {
                    return;
                }
                let key = (origin.clone(), scoped_key(listing.id()));
                let epoch = self.epoch_of(origin);
                let active = self
                    .full_books
                    .get_mut(&key)
                    .filter(|b| b.stream_id == *stream_id);
                // Only an alternate socket needs a second key or an ownership transfer.
                let (book, alternate) = match active {
                    Some(b) => (b, None),
                    None => {
                        let skey = (key.0.clone(), key.1.clone(), *stream_id);
                        let Some(b) = self.alternate_books.get_mut(&skey) else {
                            return;
                        };
                        (b, Some(skey))
                    }
                };
                if book.epoch == epoch
                    && book
                        .last_sequence
                        .is_some_and(|old| sequence.is_none_or(|new| new <= old))
                {
                    return;
                }
                if book.epoch != epoch || !book.apply_updates(updates) {
                    self.drop_socket_book(key, *stream_id, true);
                    return;
                }
                if !sequenced {book.sequence_run = None;}
                book.sending_wall_ns = sending_wall_ns;
                book.last_sequence = *sequence;
                book.updated_at = stamp;
                book.cut = cut;
                if fresh_cut {
                    book.records.push(rec_mag);
                } else if book.records.last() != Some(&rec_mag) {
                    push_unique_record(&mut book.records, rec_mag);
                }
                if let Some(skey) = alternate {
                    let promoted = self
                        .alternate_books
                        .remove(&skey)
                        .expect("updated alternate book");
                    self.publish_book(key, promoted);
                }
            }
            Event::TradePrint { .. } => {
                if let Some(next) = self.trade_prints.checked_add(1) {
                    self.trade_prints = next;
                }
            }
            Event::RfqSignal {
                origin,
                listing,
                rfq_id,
                action,
                side,
                qty,
                price,
                details,
            } => {
                let rkey = (origin.clone(), rfq_id.clone());
                match action {
                    RfqAction::Deleted | RfqAction::QuoteExecuted => {
                        self.open_rfqs.remove(&rkey);
                    }
                    RfqAction::Created | RfqAction::QuoteCreated | RfqAction::QuoteAccepted => {
                        let mut merged = match details {
                            Some(d) => (**d).clone(),
                            None => RfqDetails::default(),
                        };
                        if let Some(prev) = self.open_rfqs.get(&rkey) {
                            if merged.legs.is_empty() && !prev.details.legs.is_empty() {
                                merged.legs = prev.details.legs.clone();
                            }
                            if merged.collection_id.is_none() {
                                merged.collection_id = prev.details.collection_id.clone();
                            }
                            if merged.allowed_leg_misses.is_none() {
                                merged.allowed_leg_misses = prev.details.allowed_leg_misses;
                            }
                            if merged.batch_id.is_none() {
                                merged.batch_id = prev.details.batch_id.clone();
                            }
                            if merged.batch_child_index.is_none() {
                                merged.batch_child_index = prev.details.batch_child_index;
                            }
                            if merged.target_cost.is_none() {
                                merged.target_cost = prev.details.target_cost.clone();
                            }
                        }
                        self.open_rfqs.insert(
                            rkey,
                            RfqRecord {
                                origin: origin.clone(),
                                listing: listing.clone(),
                                rfq_id: rfq_id.clone(),
                                action: *action,
                                side: *side,
                                qty: qty.clone(),
                                price: price.clone(),
                                details: merged,
                                cut,
                                stamp,
                            },
                        );
                    }
                }
            }
            Event::Determination {
                listing,
                value,
                unit,
                basis,
                label,
                preliminary,
                stated_underlying,
            } => {
                let key = scoped_key(listing.id());
                match self.payout_fixes.get_mut(&key) {
                    Some(existing) => {
                        if !existing.preliminary {
                            // Never let a preliminary determination overwrite a final settlement.
                            if !*preliminary {
                                if &existing.value != value || &existing.unit != unit {
                                    existing.disputed = true;
                                } else if existing.stated_underlying.is_none()
                                    && stated_underlying.is_some()
                                {
                                    existing.stated_underlying = stated_underlying.clone();
                                }
                            }
                            return;
                        }
                        existing.value = value.clone();
                        existing.unit = unit.clone();
                        existing.basis = *basis;
                        existing.label = label.clone();
                        existing.preliminary = *preliminary;
                        if stated_underlying.is_some() {
                            existing.stated_underlying = stated_underlying.clone();
                        }
                        existing.record = rec_mag;
                        existing.stamp = stamp;
                    }
                    None => {
                        self.payout_fixes.insert(
                            key,
                            PayoutFix {
                                listing: listing.clone(),
                                value: value.clone(),
                                unit: unit.clone(),
                                basis: *basis,
                                label: label.clone(),
                                preliminary: *preliminary,
                                disputed: false,
                                stated_underlying: stated_underlying.clone(),
                                record: rec_mag,
                                stamp,
                            },
                        );
                    }
                }
            }
            Event::SettlementFinalized { listing } => {
                let key = scoped_key(listing.id());
                if let Some(existing) = self.payout_fixes.get_mut(&key) {
                    existing.preliminary = false;
                    existing.record = rec_mag;
                    existing.stamp = stamp;
                }
            }
            Event::StreamTick {
                party,
                quantity,
                stream_label,
                value,
                unit,
                valid_at,
            } => {
                let key = (
                    scoped_key(party.id()),
                    scoped_key(quantity.id()),
                    stream_label.clone(),
                );
                match self.stream_ticks.get_mut(&key) {
                    Some(existing) => {
                        let older = match (&existing.valid_at, valid_at) {
                            (Some(cur_ts), Some(new_ts)) => new_ts.strictly_before(cur_ts),
                            _ => false,
                        };
                        if !older {
                            existing.value = value.clone();
                            existing.unit = unit.clone();
                            existing.valid_at = valid_at.clone();
                            existing.stamp = stamp;
                            existing.cut = cut;
                        }
                    }
                    None => {
                        self.stream_ticks.insert(
                            key,
                            StreamTickState {
                                party: party.clone(),
                                quantity: quantity.clone(),
                                stream_label: stream_label.clone(),
                                value: value.clone(),
                                unit: unit.clone(),
                                valid_at: valid_at.clone(),
                                stamp,
                                cut,
                            },
                        );
                    }
                }
            }
            Event::OfficialRelease {
                party,
                quantity,
                period,
                value,
                unit,
                revision_seq,
                published_at,
                valid_at,
            } => {
                let key = (
                    scoped_key(party.id()),
                    scoped_key(quantity.id()),
                    period.clone(),
                );
                let rev = ReleaseRevision {
                    revision_seq: *revision_seq,
                    value: value.clone(),
                    unit: unit.clone(),
                    published_at: published_at.clone(),
                    valid_at: valid_at.clone(),
                    stamp,
                    cut,
                };
                match self.official_releases.get_mut(&key) {
                    Some(existing) => {
                        if !existing.revisions.iter().any(|r| {
                            r.revision_seq == rev.revision_seq
                                && r.value == rev.value
                                && r.published_at == rev.published_at
                        }) {
                            existing.revisions.push(rev);
                            existing.revisions.sort_by_key(|r| r.revision_seq);
                        }
                        if let Some(first) = existing.revisions.first() {
                            existing.first_print = first.value.clone();
                        }
                        if let Some(last) = existing.revisions.last() {
                            existing.latest_value = last.value.clone();
                            existing.unit = last.unit.clone();
                            existing.valid_at = last.valid_at.clone();
                            existing.stamp = last.stamp;
                            existing.cut = last.cut;
                        }
                    }
                    None => {
                        self.official_releases.insert(
                            key,
                            OfficialReleaseState {
                                party: party.clone(),
                                quantity: quantity.clone(),
                                period: period.clone(),
                                first_print: value.clone(),
                                latest_value: value.clone(),
                                unit: unit.clone(),
                                valid_at: valid_at.clone(),
                                revisions: vec![rev],
                                stamp,
                                cut,
                            },
                        );
                    }
                }
            }
            Event::LifecycleSignal {
                origin,
                target,
                kind,
                detail,
                effective_at,
            } => {
                let key = scoped_key(target.id());
                self.lifecycle_signals
                    .entry(key.clone())
                    .or_default()
                    .push(LifecycleRecord {
                        origin: origin.clone(),
                        target: target.clone(),
                        kind: *kind,
                        detail: detail.clone(),
                        effective_at: effective_at.clone(),
                        stamp,
                        cut,
                    });
            }
            Event::ClockReading {
                authority,
                server_utc,
                offset_ns,
                uncertainty_ns,
            } => {
                let key = scoped_key(authority.id());
                self.clock_truths.insert(
                    key,
                    ClockTruth {
                        authority: authority.clone(),
                        server_utc: server_utc.clone(),
                        offset_ns: *offset_ns,
                        uncertainty_ns: *uncertainty_ns,
                        stamp,
                        cut,
                    },
                );
            }
            Event::BalanceAttested {
                origin,
                account,
                asset,
                total_cash,
                available,
                hold,
                net_liquidation,
                as_of,
                includes,
                ..
            } => {
                let asset_key = scoped_key(asset.id());
                let key = (origin.clone(), account.clone(), asset_key.clone());
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
                if let Some(v) = total_cash {
                    ledger.cash_attestations.insert(
                        cut,
                        CashAttested {
                            total_cash: v.clone(),
                            available: available.clone(),
                            hold: hold.clone(),
                            as_of: as_of.clone(),
                            includes: includes.clone(),
                            received_wall_ns: stamp.wall_ns,
                        },
                    );
                }
                if let Some(v) = total_cash {
                    if ledger.attested_total_cash.as_ref() != Some(v) {
                        ledger.last_total_change = cut;
                    }
                    ledger.attested_total_cash = Some(v.clone());
                    ledger.attested_cut = Some(cut);
                    ledger.attested_stamp = Some(stamp);
                }
                if let Some(v) = available {
                    ledger.attested_available = Some(v.clone());
                    ledger.available_cut = Some(cut);
                    ledger.available_stamp = Some(stamp);
                }
                if let Some(v) = hold {
                    ledger.attested_hold = Some(v.clone());
                    ledger.hold_cut = Some(cut);
                    ledger.hold_stamp = Some(stamp);
                }
                if let Some(v) = net_liquidation {
                    ledger.attested_net_liquidation = Some(v.clone());
                    ledger.net_liquidation_cut = Some(cut);
                    ledger.net_liquidation_stamp = Some(stamp);
                }

                // A later balance receipt does not prove that the order's fills, fees, and
                // adjustments are complete. Require positive posting and coverage evidence.
            }
            Event::PositionAttested {
                origin,
                account,
                asset,
                listing,
                qty,
                cost_basis,
                realized_pnl,
                unrealized_pnl,
            } => {
                self.account_positions
                    .entry((origin.clone(), account.clone()))
                    .or_default()
                    .attest(PositionRecord {
                        origin: origin.clone(),
                        account: account.clone(),
                        asset: asset.clone(),
                        listing: listing.clone(),
                        qty: qty.clone(),
                        cost_basis: cost_basis.clone(),
                        realized_pnl: realized_pnl.clone(),
                        unrealized_pnl: unrealized_pnl.clone(),
                        cut,
                        stamp,
                    });
            }
            Event::CashPosting {
                origin,
                account,
                asset,
                posting_id,
                amount,
                kind,
                effective_at,
                order,
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
                match ledger.postings.get(posting_id) {
                    Some(existing) => {
                        if existing.amount != *amount {
                            ledger
                                .conflicts
                                .push(format!("conflicting posting_id {posting_id}"));
                        }
                    }
                    None => {
                        ledger.postings.insert(
                            posting_id.clone(),
                            PostingRecord {
                                posting_id: posting_id.clone(),
                                amount: amount.clone(),
                                kind: kind.clone(),
                                effective_at: effective_at.clone(),
                                cut,
                                order: order.clone(),
                            },
                        );
                    }
                }
            }
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact,
            } => {
                self.apply_account_fact(origin, account, asset, fact, cut);
            }
            Event::PositionEvidence {
                origin,
                account,
                fact,
            } => {
                self.apply_position_fact(origin, account, fact, cut, stamp);
            }
            Event::HistoryWindow {
                origin,
                account,
                asset,
                stream,
                required_streams,
                window,
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
                if matches!(window, ReconciliationWindow::Unestablished) {
                    return;
                }
                for req in required_streams {
                    if !req.is_empty() {
                        ledger.required_streams.insert(req.clone());
                    }
                }
                match &ledger.window {
                    ReconciliationWindow::Unestablished => {
                        ledger.window = window.clone();
                        if !stream.is_empty() {
                            ledger.completed_streams.insert(stream.clone());
                        }
                    }
                    existing if existing == window => {
                        if !stream.is_empty() {
                            ledger.completed_streams.insert(stream.clone());
                        }
                    }
                    ReconciliationWindow::CompleteFromGenesis
                    | ReconciliationWindow::CompleteTraversal
                    | ReconciliationWindow::FromWitnessedOpening { .. } => {
                        // A new explicit basis (e.g. witnessed opening replacing genesis) resets
                        // stream completion tracking so all required streams must confirm the new
                        // basis.
                        ledger.window = window.clone();
                        ledger.completed_streams.clear();
                        if !stream.is_empty() {
                            ledger.completed_streams.insert(stream.clone());
                        }
                    }
                }
            }
            Event::Fill {
                origin,
                account,
                asset,
                listing,
                order_id,
                trade_id,
                side,
                intent,
                price,
                qty,
                fee,
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let listing_key = scoped_key(listing.id());
                {
                    let ledger = self.accounts.entry(key).or_insert_with(|| {
                        AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                    });
                    match ledger.fills.get(trade_id) {
                        Some(existing) => {
                            if existing.order_id != *order_id
                                || existing.listing != *listing
                                || existing.side != *side
                                || existing.qty != *qty
                                || existing.price != *price
                                || existing.fee != *fee
                                || existing.intent != *intent
                            {
                                ledger
                                    .conflicts
                                    .push(format!("conflicting trade_id {trade_id}"));
                            }
                        }
                        None => {
                            ledger.fills.insert(
                                trade_id.clone(),
                                FillRecord {
                                    trade_id: trade_id.clone(),
                                    order_id: order_id.clone(),
                                    listing: listing.clone(),
                                    side: *side,
                                    intent: *intent,
                                    price: price.clone(),
                                    qty: qty.clone(),
                                    fee: fee.clone(),
                                    cut,
                                },
                            );
                            if let Some(id) = ledger.separate_commissions.get(trade_id) {
                                ledger
                                    .execution_postings
                                    .insert(id.clone(), (order_id.clone(), trade_id.clone()));
                            }
                            ledger.reconcile_settlement_claims_for(&listing_key);
                            // Protect against terminal-before-fills out-of-order venue streams (e.g.
                            // Kalshi) WITHOUT prematurely releasing buying-power reserves on a
                            // non-terminal partial fill!
                            // - If the reserve was already released on a `terminal=true, filled=0`
                            //   status, restore `worst_loss` immediately into `committed_filled_loss`.
                            // - If the reserve is still open, stamp `terminal_filled_cut` ONLY if the
                            //   order has ALREADY reached `terminal == true` (zero open quantity left).
                            if qty.is_positive() {
                                let okey = (origin.clone(), account.clone(), order_id.clone());
                                let order_is_terminal =
                                    ledger.orders.get(order_id).is_some_and(|o| o.terminal);
                                let cid =
                                    self.order_id_to_client.get(&okey).cloned().or_else(|| {
                                        ledger
                                            .orders
                                            .get(order_id)
                                            .map(|o| o.client_order_id.clone())
                                            .filter(|c| !c.is_empty())
                                    });
                                if let Some(client_id) = cid {
                                    let rkey = (origin.clone(), account.clone(), client_id);
                                    if let Some(res) = self.open_reserves.get_mut(&rkey) {
                                        if order_is_terminal && res.terminal_filled_cut.is_none() {
                                            res.terminal_filled_cut = Some(cut);
                                        }
                                    } else if let Some(saved) =
                                        self.released_zero_fill_reserves.remove(&rkey)
                                    {
                                        self.committed_filled_loss.entry(rkey).or_insert(saved);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Event::OrderState {
                origin,
                account,
                asset,
                listing,
                order_id,
                client_order_id,
                side,
                intent,
                limit,
                qty,
                filled,
                terminal,
                status,
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
                let resolved_cid = if !client_order_id.is_empty() {
                    client_order_id.clone()
                } else {
                    match self.order_id_to_client.get(&(
                        origin.clone(),
                        account.clone(),
                        order_id.clone(),
                    )) {
                        Some(cid) => cid.clone(),
                        None => String::new(),
                    }
                };
                // Monotonic progression: never regress a terminal order back to non-terminal or
                // reduce cumulative filled quantity on stale polls. A terminal cancellation
                // that omits cumulative fills cannot turn an earlier count into a final count.
                // Its reduced quantity is not evidence of complete create/amend lineage.
                let cancellation_known = ledger.order_cancellations.contains_key(order_id);
                let previous_lower_bound = ledger
                    .orders
                    .get(order_id)
                    .and_then(|previous| previous.stated_filled_lower_bound.clone());
                let stated_filled_lower_bound = match (previous_lower_bound, filled) {
                    (Some((prior, at)), Some(current))
                        if !matches!(current.compare(&prior), Cmp::Greater) =>
                    {
                        Some((prior, at))
                    }
                    (_, Some(current)) => Some((current.clone(), cut)),
                    (prior, None) => prior,
                };
                let previous = ledger.orders.get(order_id);
                // Finality of the remaining interest and finality of CumQty
                // are independent. A duplicate receipt changes neither cut.
                let prior_final = previous.filter(|o| o.terminal && o.filled.is_some());
                let incoming_final = filled.as_ref().filter(|_| *terminal);
                let identified = !resolved_cid.is_empty();
                if identified
                    && (previous.is_some_and(|o| {
                        !o.client_order_id.is_empty() && o.client_order_id != resolved_cid
                    }) || ledger.order_cancellations.get(order_id).is_some_and(|rs| {
                        rs.iter().any(|r| {
                            r.client_order_id
                                .as_ref()
                                .is_some_and(|id| id != &resolved_cid)
                        })
                    }))
                {
                    ledger
                        .conflicts
                        .push(format!("conflicting client for order {order_id}"));
                }
                let final_count = prior_final
                    .and_then(|o| o.filled.as_ref())
                    .or(incoming_final);
                if final_count.is_some_and(|q| {
                    q.is_negative()
                        || incoming_final.is_some_and(|f| f != q)
                        || stated_filled_lower_bound
                            .as_ref()
                            .is_some_and(|(high, _)| high != q)
                }) {
                    ledger
                        .conflicts
                        .push(format!("conflicting terminal cumulative for {order_id}"));
                }
                // An independently repeated, fully specified terminal state
                // cannot rewrite the original order economics.
                if let (Some(o), Some(_)) = (prior_final, incoming_final) {
                    if !listing.id().code().is_empty()
                        && !o.listing.id().code().is_empty()
                        && (o.listing != *listing
                            || o.qty != *qty
                            || o.side != *side
                            || o.intent != *intent
                            || o.limit != *limit)
                    {
                        ledger
                            .conflicts
                            .push(format!("conflicting terminal terms for {order_id}"));
                    }
                }
                let stale = previous.is_some_and(|o| {
                    o.terminal && (!*terminal || incoming_final.is_none())
                        || !*terminal
                            && o.filled.as_ref().is_some_and(|q| {
                                filled.as_ref().is_none_or(|f| f.compare(q) == Cmp::Less)
                            })
                });
                if stale || prior_final.is_some_and(|o| !o.listing.id().code().is_empty()) {
                    if let Some(o) = ledger.orders.get_mut(order_id) {
                        o.stated_filled_lower_bound = stated_filled_lower_bound;
                        if identified && o.client_order_id.is_empty() {
                            o.client_order_id = resolved_cid.clone();
                            o.cut = cut;
                        }
                    }
                } else {
                    let (listing,side,intent,limit,qty) = match previous {
                        Some(o) if listing.id().code().is_empty() => (&o.listing,&o.side,&o.intent,&o.limit,&o.qty),
                        _ => (listing,side,intent,limit,qty),
                    };
                    let terminal = *terminal || cancellation_known;
                    let record = OrderRecord {
                        order_id: order_id.clone(),
                        client_order_id: resolved_cid.clone(),
                        listing: listing.clone(),
                        side: *side,
                        intent: *intent,
                        limit: limit.clone(),
                        qty: qty.clone(),
                        filled: if terminal {
                            final_count.cloned()
                        } else {
                            filled.clone()
                        },
                        stated_filled_lower_bound,
                        terminal,
                        status: if cancellation_known {
                            "canceled".to_owned()
                        } else {
                            status.clone()
                        },
                        cut,
                    };
                    ledger.orders.insert(order_id.clone(), record);
                }
                if identified {
                    self.order_id_to_client
                        .entry((origin.clone(), account.clone(), order_id.clone()))
                        .or_insert(resolved_cid.clone());
                    if ledger.orders.get(order_id).is_some_and(|o| o.terminal) {
                        let rkey = (origin.clone(), account.clone(), resolved_cid);
                        if let Some(res) = self.open_reserves.get_mut(&rkey) {
                            // Terminal order state closes executable quantity, not necessarily
                            // posting obligations. Even a zero-fill status can precede a late
                            // execution report; keep capacity until affirmative posting closure.
                            if res.terminal_filled_cut.is_none() {
                                res.terminal_filled_cut = Some(cut);
                            }
                        }
                    }
                }
            }
            Event::SourceServed {
                source,
                digest,
                version_tag,
                published_at,
                effective_at,
                supersedes,
                content_type,
                body,
                body_len,
                body_stored,
            } => {
                let key = scoped_key(source.id());
                let rev = SourceRevision {
                    version: SourceVersion {
                        source: source.clone(),
                        digest: digest.clone(),
                    },
                    version_tag: version_tag.clone(),
                    published_at: published_at.clone(),
                    effective_at: effective_at.clone(),
                    observed_at: stamp,
                    observed_cut: cut,
                    record: rec_mag,
                    supersedes: supersedes.clone(),
                    content_type: content_type.clone(),
                    body: body.as_ref().and_then(|bytes| {
                        if body_len.is_some_and(|length| {
                            !matches!(u64::try_from(bytes.len()), Ok(actual) if actual == length)
                        }) {
                            return None;
                        }
                        let document = crate::source::RetainedSourceDocument::from_bytes(
                            source.clone(),
                            bytes.clone(),
                        );
                        (document.version().digest == *digest).then_some(document)
                    }),
                    body_len: *body_len,
                    body_stored: *body_stored,
                };
                match self.source_lineages.get_mut(&key) {
                    Some(lineage) => lineage.record_revision(rev),
                    None => {
                        self.source_lineages
                            .insert(key, SourceLineage::new_with_revision(rev));
                    }
                }
            }
            Event::AccountSourceServed {
                source,
                digest,
                body,
                body_len,
                ..
            } => {
                let key = scoped_key(source.id());
                let rev = SourceRevision {
                    version: SourceVersion {
                        source: source.clone(),
                        digest: digest.clone(),
                    },
                    version_tag: None,
                    published_at: None,
                    effective_at: None,
                    observed_at: stamp,
                    observed_cut: cut,
                    record: rec_mag,
                    supersedes: None,
                    content_type: None,
                    body: body.as_ref().and_then(|bytes| {
                        if body_len.is_some_and(|length| {
                            !matches!(u64::try_from(bytes.len()), Ok(actual) if actual == length)
                        }) {
                            return None;
                        }
                        let document = crate::source::RetainedSourceDocument::from_bytes(
                            source.clone(),
                            bytes.clone(),
                        );
                        (document.version().digest == *digest).then_some(document)
                    }),
                    body_len: *body_len,
                    body_stored: false,
                };
                match self.account_evidence_lineages.get_mut(&key) {
                    Some(lineage) => lineage.record_revision(rev),
                    None => {
                        self.account_evidence_lineages
                            .insert(key, SourceLineage::new_with_revision(rev));
                    }
                }
            }
            Event::SourceUnavailable {
                source,
                status_code,
                detail,
                observed_utc,
            } => {
                let key = scoped_key(source.id());
                let unavail = SourceArchiveUnavailable {
                    status_code: *status_code,
                    detail: detail.clone(),
                    observed_utc: observed_utc.clone(),
                    observed_cut: cut,
                };
                match self.source_lineages.get_mut(&key) {
                    Some(lineage) => {
                        if lineage.revisions.is_empty() {
                            lineage.unavailable = Some(unavail);
                        }
                    }
                    None => {
                        self.source_lineages.insert(
                            key,
                            SourceLineage {
                                source: source.clone(),
                                revisions: Vec::new(),
                                active_index: 0,
                                conflicts: Vec::new(),
                                unavailable: Some(unavail),
                            },
                        );
                    }
                }
            }
            Event::Maintenance { origin, active } => {
                self.maintenance_active.insert(origin.clone(), *active);
                if *active {
                    let epoch = self.origin_epoch.entry(origin.clone()).or_insert(0);
                    if let Some(next) = epoch.checked_add(1) {
                        *epoch = next;
                    }
                    self.socket_books.retain(|(o, _, _)| o != origin);
                    self.alternate_books.retain(|(o, _, _), _| o != origin);
                    self.full_books.retain(|(o, _), _| o != origin);
                    self.top_quotes.retain(|(o, _), _| o != origin);
                }
            }
            Event::WordStated { acting } => {
                self.decision_receipt = None;
                // The first word starts the mandate. Each later word restates the acting
                // origins. Reserves and exposure are ledger state and are untouched by a word.
                if !acting.is_empty() {
                    let word = self.word.get_or_insert_with(|| WordState {
                        acting: Vec::new(),
                        started_cut: cut,
                        custody: BTreeMap::new(),
                    });
                    word.acting = acting.clone();
                    for origin in acting {
                        word.custody
                            .entry(origin.clone())
                            .or_insert((cut, stamp.wall_ns));
                    }
                }
            }
            Event::OrderSubmitted {
                client_order_id,
                origin,
                account,
                asset,
                worst_debit,
                worst_loss,
                order_intent,
                listing,
                body_sha256,
                body_bytes,
                governing_term_sources,
            } => {
                if client_order_id.is_empty()
                    || worst_debit.is_negative()
                    || worst_loss.is_negative()
                {
                    return;
                }
                let rkey = (origin.clone(), account.clone(), client_order_id.clone());
                if self.submission_cut(&rkey).is_none()
                    && !self.open_reserves.contains_key(&rkey)
                    && self.capital_release(&rkey).is_none()
                    && !self.committed_filled_loss.contains_key(&rkey)
                    && !self.released_zero_fill_reserves.contains_key(&rkey)
                {
                    self.open_reserves.insert(
                        rkey.clone(),
                        Reserve {
                            client_order_id: client_order_id.clone(),
                            origin: origin.clone(),
                            account: account.clone(),
                            asset: asset.clone(),
                            worst_debit: worst_debit.clone(),
                            original_debit: worst_debit.clone(),
                            worst_loss: worst_loss.clone(),
                            order_intent: *order_intent,
                            listing: listing.clone(),
                            body_sha256: body_sha256.clone(),
                            body_bytes: *body_bytes,
                            governing_term_sources: governing_term_sources.clone(),
                            dispatch_status: None,
                            terminal_filled_cut: None,
                        },
                    );
                    self.track_submission(&rkey, cut);
                }
            }
            Event::OrderDispatched {
                client_order_id,
                origin,
                account,
                outcome,
            } => {
                let rkey = (origin.clone(), account.clone(), client_order_id.clone());
                self.remember_dispatch(&rkey,*outcome);
                let dispatches = self.liquidity_dispatches.entry(rkey.clone()).or_default();
                if !dispatches.contains(&(cut, *outcome)) {
                    dispatches.push((cut, *outcome));
                }
                match outcome {
                    DispatchOutcome::PreSendRefused => {
                        // NEVER let a duplicate/stale PreSendRefused wipe an order that already
                        // reached Accepted, WireUncertain, or a terminal fill!
                        let safe_to_remove = matches!(
                            self.open_reserves.get(&rkey),
                            Some(res)
                                if res.dispatch_status.is_none()
                                    && res.terminal_filled_cut.is_none()
                        );
                        if safe_to_remove {
                            self.open_reserves.remove(&rkey);
                        }
                    }
                    DispatchOutcome::VenueRejected => {
                        // Release ONLY if the order never reached Accepted/WireUncertain and has no
                        // terminal fill (prevents duplicate/stale rejects wiping live/uncertain reserves).
                        let safe_to_remove = matches!(
                            self.open_reserves.get(&rkey),
                            Some(res)
                                if res.dispatch_status.is_none()
                                    && res.terminal_filled_cut.is_none()
                        );
                        if safe_to_remove {
                            self.open_reserves.remove(&rkey);
                        }
                    }
                    DispatchOutcome::Accepted => {
                        let zero_reserve = matches!(
                            self.open_reserves.get(&rkey),
                            Some(res) if res.worst_debit.is_zero() && res.worst_loss.is_zero()
                        );
                        if zero_reserve {
                            if let Some(res) = self.open_reserves.remove(&rkey) {
                                self.released_zero_fill_reserves
                                    .insert(rkey, (res.asset, res.worst_loss));
                            }
                        } else if let Some(res) = self.open_reserves.get_mut(&rkey) {
                            res.dispatch_status = Some(*outcome);
                        }
                    }
                    DispatchOutcome::WireUncertain => {
                        if let Some(res) = self.open_reserves.get_mut(&rkey) {
                            res.dispatch_status = Some(*outcome);
                        }
                    }
                }
            }
            Event::ForecastIssued {
                cut: issued_cut,
                model_training_cut,
                listing,
                probabilities,
            } => {
                let key = scoped_key(listing.id());
                // Strictly prospective and leak-free: reject if determination already exists,
                // if `model_training_cut > issued_cut` (future-trained weights), if `issued_cut >
                // cut`, or if distribution is invalid.
                if self.payout_fixes.contains_key(&key)
                    || *model_training_cut > *issued_cut
                    || *issued_cut > cut
                    || !valid_probabilities(probabilities)
                {
                    return;
                }
                self.forecasts.push(ForecastRecord {
                    cut: *issued_cut,
                    model_training_cut: *model_training_cut,
                    listing: listing.clone(),
                    probabilities: probabilities.clone(),
                    stamp,
                });
            }
        }
        if let Event::BalanceAttested {
            origin, account, ..
        }
        | Event::PositionAttested {
            origin, account, ..
        }
        | Event::CashPosting {
            origin, account, ..
        }
        | Event::AccountEvidence {
            origin, account, ..
        }
        | Event::PositionEvidence {
            origin, account, ..
        }
        | Event::AccountSourceServed {
            origin, account, ..
        }
        | Event::Fill {
            origin, account, ..
        }
        | Event::OrderState {
            origin, account, ..
        }
        | Event::OrderSubmitted {
            origin, account, ..
        } = event
        {
            self.refresh_account_reserves(origin, account);
            self.refresh_recovery(origin, account, cut);
        }
        if let Event::SourceServed { .. } = event {
            let accounts: BTreeSet<_> = self
                .order_posting_closures
                .keys()
                .map(|(origin, account, _)| (origin.clone(), account.clone()))
                .collect();
            for (origin, account) in accounts {
                self.refresh_account_reserves(&origin, &account);
                self.refresh_recovery(&origin, &account, cut);
            }
        }
    }

    fn select_contract(
        &self,
        listing: &Listing,
        context: &BTreeMap<String, String>,
        at: &UtcInstant,
    ) -> Result<Option<(&VenueTermRecord, &ContractSpecRule)>, &'static str> {
        let mut best = None;
        let mut tied = false;
        for ((origin, _), term) in &self.venue_terms {
            let VenueTermRule::ContractSpec(spec) = &term.rule else {
                continue;
            };
            if !listing.belongs_to(origin) || !is_term_active_at(term, at) {
                continue;
            }
            let Some(score) = scope_specificity(&term.scope, None, context) else {
                continue;
            };
            match best {
                Some((higher, _, _)) if score < higher => {}
                Some((equal, _, _)) if score == equal => tied = true,
                _ => {
                    best = Some((score, term, spec));
                    tied = false;
                }
            }
        }
        if tied {
            return Err("ambiguous_venue_terms");
        }
        let Some((_, term, spec)) = best else {
            return Ok(None);
        };
        if let Some(unit) = &spec.settlement_currency {
            if listing.params.iter().any(|p| {
                p.quantity.id().code() == b"quote_currency"
                    && !matches!(&p.value, ParamValue::Asset { asset } if asset == unit)
            }) {
                return Err("ambiguous_native_denomination");
            }
        }
        Ok(Some((term, spec)))
    }

    pub fn public_spec(
        &self,
        listing: &Listing,
    ) -> Result<Option<(&VenueTermRecord, &ContractSpecRule)>, String> {
        let code = String::from_utf8_lossy(listing.agreement.id().code());
        let context = build_term_context(&code, Some(listing), &[]);
        let at = self
            .current_utc()
            .ok_or("public payout has no recorded time")?;
        self.select_contract(listing, &context, &at)
            .map_err(str::to_owned)
    }

    fn product_schedules(
        &self,
        listing: &Listing,
        context: &BTreeMap<String, String>,
        at: &UtcInstant,
    ) -> Vec<&VenueTermRecord> {
        self.venue_terms
            .values()
            .filter(|term| {
                matches!(term.rule, VenueTermRule::TradingClose { .. })
                    && listing.belongs_to(&term.origin)
                    && is_term_active_at(term, at)
                    && scope_specificity(&term.scope, None, context).is_some()
            })
            .collect()
    }

    /// Dependencies of resolved fields, including publishers whose document
    /// has yet to arrive or has been withdrawn at this cut.
    pub fn contract_field_terms(&self, listing: &Listing) -> Vec<&VenueTermRecord> {
        let Some(at) = self.current_utc() else {
            return Vec::new();
        };
        let code = String::from_utf8_lossy(listing.agreement.id().code());
        let context = build_term_context(&code, Some(listing), &[]);
        let mut terms = self.product_schedules(listing, &context, &at);
        if let Ok(Some((term, _))) = self.select_contract(listing, &context, &at) {
            terms.push(term);
        }
        terms
    }

    fn bind_product_clocks(
        &self,
        listing: &mut Listing,
        context: &BTreeMap<String, String>,
        at: &UtcInstant,
    ) {
        let schedules = self.product_schedules(listing, context, at);
        let mut fixings = Vec::new();
        for term in &schedules {
            let VenueTermRule::TradingClose {
                field,
                fixing_underlier,
            } = &term.rule
            else {
                unreachable!("product schedule")
            };
            let Some(records) = self.publication_records(term) else {
                continue;
            };
            if listing.declare_instant_from(field.as_bytes(), b"close time") {
                if let Some(underlier) = fixing_underlier {
                    // The cited schedule names this field as the fixing.
                    // Keep it available even without a shared underlier ID.
                    listing.declare_instant_from(field.as_bytes(), b"resolution time");
                    fixings.push((*term, underlier));
                }
                for seq in records {
                    push_unique_record(&mut listing.records, seq);
                }
            }
        }
        listing.bind_broker_close(!schedules.is_empty());
        if let [(term, underlier)] = fixings.as_slice() {
            if let Some(agreement) = listing.fixing(term, underlier) {
                let event = Quantity::of(Scoped::of(b"term", b"event"));
                if let Some(parent) = listing.params.iter_mut().find(|p| p.quantity == event) {
                    parent.quantity = Quantity::of(Scoped::of(b"term", b"published event"));
                }
                listing.params.push(Param {
                    quantity: event,
                    value: ParamValue::Agreement { agreement },
                });
            }
        }
    }

    /// Resolve the contract's published fields at read time. A source
    /// withdrawal or specification correction therefore reaches existing
    /// listings without waiting for a second catalogue download.
    fn bind_contract_fields(&self, listing: &mut Listing) {
        let Some(at) = self.current_utc() else { return };
        let code = String::from_utf8_lossy(listing.agreement.id().code());
        let context = build_term_context(&code, Some(listing), &[]);
        self.bind_product_clocks(listing, &context, &at);
        let Ok(Some((term, spec))) = self.select_contract(listing, &context, &at) else {
            return;
        };
        if spec.settlement_currency.is_none()
            && spec.trading_close.is_empty()
            && spec.answer_side.is_empty()
        {
            return;
        }
        let Some(records) = self.publication_records(term) else {
            return;
        };
        let mut derived = false;
        for (scope, answer) in &spec.answer_side {
            if scope_specificity(scope, None, &context).is_none() {
                continue;
            }
            // An independent parent declaration can disagree with the native
            // contract. Keep both answers so the reader can detect that conflict.
            let side = Param {
                quantity: Quantity::of(Scoped::of(b"term", b"side")),
                value: ParamValue::Quantity {
                    quantity: Quantity::of(Scoped::of(b"side", answer.as_bytes())),
                },
            };
            if !listing.params.contains(&side) {
                listing.params.push(side);
                derived = true;
            }
        }
        if let Some(asset) = &spec.settlement_currency {
            if !listing
                .params
                .iter()
                .any(|p| p.quantity.id().code() == b"quote_currency")
            {
                listing.params.push(Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"quote_currency")),
                    value: ParamValue::Asset {
                        asset: asset.clone(),
                    },
                });
                derived = true;
            }
        }
        for (scope, field) in &spec.trading_close {
            if scope_specificity(scope, None, &context).is_some() {
                derived |= listing.declare_instant_from(field.as_bytes(), b"close time");
            }
        }
        if derived {
            for seq in records {
                push_unique_record(&mut listing.records, seq);
            }
        }
    }

    fn publication_records(&self, term: &VenueTermRecord) -> Option<Vec<Mag>> {
        if term.provenance.is_empty() {
            return None;
        }
        let mut records = Vec::new();
        for citation in &term.provenance {
            records.push(Mag::from_u64(self.term_publication(citation)?.observed_cut));
        }
        records.extend_from_slice(self.venue_term_records(&term.origin, &term.id));
        Some(records)
    }

    /// Combine the native declaration with terms stated on that same agreement, then traverse
    /// stated parents by FIFO BFS. Same-agreement disagreements remain visible; only parent
    /// inheritance follows listing -> direct parent -> grandparent precedence.
    fn resolved_listing(&self, raw: &stored::StoredListing) -> Listing {
        let mut params = raw.params.clone();
        let mut records = raw.records.clone();
        let mut obligations: Vec<ObligationKind> = Vec::new();
        let mut queue: VecDeque<stored::Name> = VecDeque::new();
        let native_key = self.names.key(raw.agreement);
        if let Some(entry) = self.agreements.get(&native_key) {
            for record in &entry.records {
                push_unique_record(&mut records, record.clone());
            }
            for parameter in &entry.params {
                if !params.contains(parameter) {
                    params.push(parameter.clone());
                }
            }
        }
        for p in &params {
            if let stored::Value::Agreement(agreement) = &p.value {
                queue.push_back(*agreement);
            }
        }
        let close_time = self.names.find(b"close time");
        let mut visited: Vec<Key> = vec![native_key];
        while let Some(parent) = queue.pop_front() {
            let pk = self.names.key(parent);
            if visited.iter().any(|k| k == &pk) {
                continue;
            }
            visited.push(pk.clone());
            if let Some(entry) = self.agreements.get(&pk) {
                for r in &entry.records {
                    push_unique_record(&mut records, r.clone());
                }
                for p in &entry.params {
                    if let stored::Value::Agreement(agreement) = &p.value {
                        queue.push_back(*agreement);
                    }
                    if !params.iter().any(|old| {
                        old.quantity == p.quantity
                            && (Some(p.quantity.code) != close_time || old.value == p.value)
                    }) {
                        params.push(p.clone());
                    }
                }
            } else if let Some(parent_listing) = self.listings.get(&pk) {
                for r in &parent_listing.records {
                    push_unique_record(&mut records, r.clone());
                }
                for p in &parent_listing.params {
                    if let stored::Value::Agreement(agreement) = &p.value {
                        queue.push_back(*agreement);
                    }
                    if !params.iter().any(|old| old.quantity == p.quantity) {
                        params.push(p.clone());
                    }
                }
            } else {
                let ob = ObligationKind::ParentAgreementMissing {
                    agreement: Agreement::of(self.names.scoped(parent)),
                };
                if !obligations.contains(&ob) {
                    obligations.push(ob);
                }
            }
        }
        let mut out = Listing {
            agreement: Agreement::of(self.names.scoped(raw.agreement)),
            constituting_source: Source::of(self.names.scoped(raw.constituting_source)),
            params: params.iter().map(|p| self.names.param(p)).collect(),
            legs: raw.legs.iter().map(|l| self.names.leg(l)).collect(),
            records,
            obligations: Vec::new(),
        };

        self.bind_contract_fields(&mut out);
        // Identify every referenced external governing source whose version or body is missing.
        for p in &out.params {
            if let ParamValue::Source { source } = &p.value {
                let url = if source.id().registry() == b"url" {
                    Some(String::from_utf8_lossy(source.id().code()).into_owned())
                } else {
                    None
                };
                match self.source_resolution(source) {
                    SourceResolution::Unacquired => {
                        let ob = ObligationKind::GoverningSourceUnfetched {
                            source: source.clone(),
                            url,
                        };
                        if !obligations.contains(&ob) {
                            obligations.push(ob);
                        }
                    }
                    SourceResolution::Active {
                        version,
                        has_body: false,
                        ..
                    } => {
                        let ob = ObligationKind::GoverningBodyMissing {
                            source: source.clone(),
                            digest: version.digest,
                            url,
                        };
                        if !obligations.contains(&ob) {
                            obligations.push(ob);
                        }
                    }
                    SourceResolution::Active { has_body: true, .. }
                    | SourceResolution::NormativeConflict { .. }
                    | SourceResolution::Unavailable { .. } => {}
                }
            }
        }

        out.obligations = obligations;
        out
    }

    /// Return all concrete identified acquisition obligations across every declared listing and
    /// account in `View` (preserving exact target, issuer/URL, stage, and dependent entities).
    pub fn acquisition_obligations(&self) -> Vec<AcquisitionObligation> {
        let mut by_key: BTreeMap<ObligationKey, AcquisitionObligation> = BTreeMap::new();
        for resolved in self.resolved_listings() {
            let dep = format!(
                "{}:{}",
                String::from_utf8_lossy(resolved.agreement.id().registry()),
                String::from_utf8_lossy(resolved.agreement.id().code()),
            );
            for ob in resolved.obligations {
                let key = match &ob {
                    ObligationKind::ParentAgreementMissing { agreement } => {
                        ObligationKey::ParentAgreement(scoped_key(agreement.id()))
                    }
                    ObligationKind::GoverningSourceUnfetched { source, .. } => {
                        ObligationKey::GoverningSource(scoped_key(source.id()))
                    }
                    ObligationKind::GoverningBodyMissing { source, digest, .. } => {
                        ObligationKey::GoverningBody(
                            scoped_key(source.id()),
                            digest.bytes().to_vec(),
                        )
                    }
                    ObligationKind::HistoryStreamIncomplete {
                        origin,
                        account,
                        asset,
                        stream,
                    } => ObligationKey::HistoryStream(
                        origin.clone(),
                        account.clone(),
                        scoped_key(asset.id()),
                        stream.clone(),
                    ),
                };
                let entry = by_key
                    .entry(key.clone())
                    .or_insert_with(|| AcquisitionObligation {
                        key,
                        kind: ob,
                        dependents: BTreeSet::new(),
                    });
                entry.dependents.insert(dep.clone());
            }
        }
        for ((origin, account, asset_key), ledger) in &self.accounts {
            let dep = format!(
                "{origin}:{account}:{}",
                String::from_utf8_lossy(&asset_key.1)
            );
            if ledger.required_streams.is_empty() {
                if !ledger.window_complete() {
                    let key = ObligationKey::HistoryStream(
                        origin.clone(),
                        account.clone(),
                        asset_key.clone(),
                        "*".to_owned(),
                    );
                    let entry =
                        by_key
                            .entry(key.clone())
                            .or_insert_with(|| AcquisitionObligation {
                                key,
                                kind: ObligationKind::HistoryStreamIncomplete {
                                    origin: origin.clone(),
                                    account: account.clone(),
                                    asset: ledger.asset.clone(),
                                    stream: "*".to_owned(),
                                },
                                dependents: BTreeSet::new(),
                            });
                    entry.dependents.insert(dep);
                }
            } else {
                for stream in &ledger.required_streams {
                    if !ledger.completed_streams.contains(stream) {
                        let key = ObligationKey::HistoryStream(
                            origin.clone(),
                            account.clone(),
                            asset_key.clone(),
                            stream.clone(),
                        );
                        let entry =
                            by_key
                                .entry(key.clone())
                                .or_insert_with(|| AcquisitionObligation {
                                    key,
                                    kind: ObligationKind::HistoryStreamIncomplete {
                                        origin: origin.clone(),
                                        account: account.clone(),
                                        asset: ledger.asset.clone(),
                                        stream: stream.clone(),
                                    },
                                    dependents: BTreeSet::new(),
                                });
                        entry.dependents.insert(dep.clone());
                    }
                }
            }
        }
        by_key.into_values().collect()
    }

    /// Derive the zero-count invariant summary strictly from the identified obligation table and
    /// active normative conflicts.
    pub fn acquisition_gap_summary(&self) -> AcquisitionGapSummary {
        let mut summary = AcquisitionGapSummary::default();
        for ob in self.acquisition_obligations() {
            match ob.kind {
                ObligationKind::ParentAgreementMissing { .. } => {
                    summary.parent_agreements_missing += 1;
                }
                ObligationKind::GoverningSourceUnfetched { .. } => {
                    summary.governing_sources_unfetched += 1;
                }
                ObligationKind::GoverningBodyMissing { .. } => {
                    summary.governing_bodies_missing += 1;
                }
                ObligationKind::HistoryStreamIncomplete { .. } => {
                    summary.history_streams_incomplete += 1;
                }
            }
        }
        summary.normative_conflicts = self
            .source_lineages
            .values()
            .filter(|l| l.has_conflict())
            .count();
        summary
    }

    /// Resolve each listing, including inherited records and acquisition obligations, in
    /// scoped-key order. Scans need not retain a second complete listing catalog.
    pub fn resolved_listings(&self) -> impl ExactSizeIterator<Item = Listing> + '_ {
        self.listings.values().map(|raw| self.resolved_listing(raw))
    }

    pub fn listings(&self) -> Vec<Listing> {
        self.resolved_listings().collect()
    }

    pub(crate) fn has_listing_key(&self, key: &Key) -> bool {
        self.listings.contains_key(key)
    }

    pub fn listing(&self, agreement: &Agreement) -> Option<Listing> {
        self.listings
            .get(&scoped_key(agreement.id()))
            .map(|l| self.resolved_listing(l))
    }

    /// Canonical public scheduled trading close instant for `agreement` (`term:close time` on the
    /// resolved listing), strictly separate from wall observation, settlement measurement
    /// `window_end`, and administrative `end_date`/`expiration_time`.
    pub fn scheduled_trading_close(&self, agreement: &Agreement) -> ScheduledTradingClose {
        match self.listing(agreement) {
            Some(listing) => listing.scheduled_trading_close(),
            None => ScheduledTradingClose::Absent,
        }
    }

    /// Canonical declared settlement measurement window end (`term:window_end`) for `agreement`,
    /// distinct from scheduled trading close and administrative `end_date`.
    pub fn declared_settlement_window_end(&self, agreement: &Agreement) -> Option<UtcInstant> {
        self.listing(agreement)
            .and_then(|listing| listing.declared_settlement_window_end())
    }

    pub fn books(&self) -> &BTreeMap<BookKey, Book> {
        &self.full_books
    }

    pub fn top_quotes(&self) -> &BTreeMap<BookKey, TopQuote> {
        &self.top_quotes
    }

    pub fn book(&self, origin: &str, agreement: &Agreement) -> Option<&Book> {
        self.full_books
            .get(&(origin.to_owned(), scoped_key(agreement.id())))
    }

    pub fn top_quote(&self, origin: &str, agreement: &Agreement) -> Option<&TopQuote> {
        self.top_quotes
            .get(&(origin.to_owned(), scoped_key(agreement.id())))
    }

    pub fn payout_fix(&self, agreement: &Agreement) -> Option<&PayoutFix> {
        self.payout_fixes.get(&scoped_key(agreement.id()))
    }

    pub fn payout_fixes(&self) -> &BTreeMap<Key, PayoutFix> {
        &self.payout_fixes
    }

    pub fn stream_ticks(&self) -> &BTreeMap<StreamTickKey, StreamTickState> {
        &self.stream_ticks
    }

    pub fn stream_ticks_of(&self, quantity: &Quantity) -> Vec<&StreamTickState> {
        let qk = scoped_key(quantity.id());
        self.stream_ticks
            .iter()
            .filter(|((_, rk, _), _)| *rk == qk)
            .map(|(_, state)| state)
            .collect()
    }

    pub fn observed_series(&self) -> impl Iterator<Item = &crate::release::Series> {
        self.observations
            .iter()
            .filter_map(|(k, rows)| rows.iter().any(|o| &o.series == k).then_some(k))
    }
    pub fn observations(
        &self,
        key: &crate::release::Series,
    ) -> &[std::sync::Arc<crate::release::Observation>] {
        match self.observations.get(key) {
            Some(rows) => rows,
            None => &[],
        }
    }
    pub fn record_observation(
        &mut self,
        obs: std::sync::Arc<crate::release::Observation>,
    ) -> Result<(), String> {
        let version = &obs.value.version;
        if obs.seq.checked_add(1) != Some(self.cut_u64())
            || self.retained_governing_document(version).is_none()
            || obs.fields.values().any(|p| &p.version != version)
        {
            return Err("release outside its public receipt".into());
        }
        for k in obs.series_keys() {
            self.observations
                .entry(k.clone())
                .or_default()
                .push(obs.clone());
        }
        Ok(())
    }
    pub fn official_releases(&self) -> &BTreeMap<ReleaseKey, OfficialReleaseState> {
        &self.official_releases
    }

    pub fn official_releases_of(&self, quantity: &Quantity) -> Vec<&OfficialReleaseState> {
        let qk = scoped_key(quantity.id());
        self.official_releases
            .iter()
            .filter(|((_, rk, _), _)| *rk == qk)
            .map(|(_, state)| state)
            .collect()
    }

    /// How much the state holds, map by map: each map's entries, and for the maps whose entries
    /// grow with every update, what they hold in all. For finding what grows the state.
    pub fn census(&self) -> Vec<(&'static str, u64)> {
        fn n(len: usize) -> u64 {
            u64::try_from(len).expect("a count fits u64")
        }
        let (names, name_bytes) = self.names.held();
        fn book_levels<K>(books: &BTreeMap<K, Book>) -> u64 {
            n(books.values().map(|b| b.bids.len() + b.asks.len()).sum())
        }
        fn book_records<K>(books: &BTreeMap<K, Book>) -> u64 {
            n(books.values().map(|b| b.records.len()).sum())
        }
        vec![
            ("declared", n(self.declared.len())),
            ("names", names),
            ("name_bytes", name_bytes),
            ("listings", n(self.listings.len())),
            ("listing_params", n(self.listings.values().map(|l| l.params.len()).sum())),
            ("listing_records", n(self.listings.values().map(|l| l.records.len()).sum())),
            ("agreements", n(self.agreements.len())),
            ("agreement_params", n(self.agreements.values().map(|a| a.params.len()).sum())),
            ("agreement_records", n(self.agreements.values().map(|a| a.records.len()).sum())),
            ("account_terms", n(self.account_terms.len())),
            ("account_lifecycle_records", n(self.account_lifecycles.values().map(Vec::len).sum())),
            ("venue_terms", n(self.venue_terms.len())),
            ("venue_term_records", n(self.venue_term_records.values().map(Vec::len).sum())),
            ("socket_books", n(self.socket_books.len())),
            ("full_books", n(self.full_books.len())),
            ("full_book_levels", book_levels(&self.full_books)),
            ("full_book_records", book_records(&self.full_books)),
            ("alternate_books", n(self.alternate_books.len())),
            ("alternate_book_levels", book_levels(&self.alternate_books)),
            ("alternate_book_records", book_records(&self.alternate_books)),
            ("top_quotes", n(self.top_quotes.len())),
            ("payout_fixes", n(self.payout_fixes.len())),
            ("stream_ticks", n(self.stream_ticks.len())),
            ("official_releases", n(self.official_releases.len())),
            ("observation_series", n(self.observations.len())),
            ("observations", n(self.observations.values().map(Vec::len).sum())),
            ("lifecycle_listings", n(self.lifecycle_signals.len())),
            ("lifecycle_records", n(self.lifecycle_signals.values().map(Vec::len).sum())),
            ("clock_truths", n(self.clock_truths.len())),
            ("accounts", n(self.accounts.len())),
            ("account_positions", n(self.account_positions.len())),
            ("open_rfqs", n(self.open_rfqs.len())),
            ("source_lineages", n(self.source_lineages.len())),
            ("account_evidence_lineages", n(self.account_evidence_lineages.len())),
            ("open_reserves", n(self.open_reserves.len())),
            ("order_addresses", n(self.order_addresses.len())),
            ("forecasts", n(self.forecasts.len())),
            ("trade_prints", self.trade_prints),
        ]
    }

    pub fn lifecycle_signals(&self) -> &BTreeMap<Key, Vec<LifecycleRecord>> {
        &self.lifecycle_signals
    }

    /// What `origin` last said of a listing's life: its newest lifecycle record there.
    ///
    /// Whether a listing may trade is read here when it is asked, by a decision or an
    /// admission. No lifecycle event removes a book: a halt leaves the book standing for the
    /// updates that follow it, and a book leaves the state when its feed stops carrying it
    /// (`retire_subscription`, `retire_stream_books`, `retire_all_session_books`).
    pub fn lifecycle(&self, origin: &str, listing: &Agreement) -> Option<&LifecycleRecord> {
        self.lifecycle_signals
            .get(&scoped_key(listing.id()))?
            .iter()
            .rev()
            .find(|record| record.origin == origin)
    }

    pub fn clock_truths(&self) -> &BTreeMap<Key, ClockTruth> {
        &self.clock_truths
    }

    /// Tightest measured wall-clock uncertainty bound (`±ns`) across authoritative time sources.
    pub fn clock_uncertainty_ns(&self) -> Option<u64> {
        self.clock_truths
            .values()
            .filter_map(|c| c.uncertainty_ns)
            .min()
    }

    pub fn accounts(&self) -> &BTreeMap<AccountKey, AccountLedger> {
        &self.accounts
    }

    fn apply_account_fact(
        &mut self,
        origin: &str,
        account: &str,
        asset: &Asset,
        fact: &AccountFact,
        cut: u64,
    ) {
        let key = (
            origin.to_owned(),
            account.to_owned(),
            scoped_key(asset.id()),
        );
        let ledger = self.accounts.entry(key).or_insert_with(|| {
            AccountLedger::new(origin.to_owned(), account.to_owned(), asset.clone())
        });
        ledger.evidence_cut = cut;
        match fact {
            AccountFact::Recourse {
                origin,
                account,
                asset,
            } => {
                ledger
                    .recourse
                    .insert((origin.clone(), account.clone(), scoped_key(asset.id())));
            }
            AccountFact::PhysicalFill {
                trade_id,
                base,
                quote_sized,
            } => {
                let link = (base.clone(), *quote_sized);
                if trade_id.is_empty()
                    || base == asset
                    || ledger
                        .physical_fills
                        .get(trade_id)
                        .is_some_and(|old| old != &link)
                {
                    ledger
                        .conflicts
                        .push(format!("conflicting physical fill {trade_id}"));
                } else {
                    ledger.physical_fills.insert(trade_id.clone(), link);
                }
            }
            AccountFact::WalletLeg { posting_id, leg } => {
                if posting_id.is_empty()
                    || leg.order_id.is_empty()
                    || ledger
                        .wallet_legs
                        .get(posting_id)
                        .is_some_and(|old| old != leg)
                {
                    ledger
                        .conflicts
                        .push(format!("conflicting wallet posting {posting_id}"));
                } else {
                    ledger.wallet_legs.insert(posting_id.clone(), leg.clone());
                }
            }
            AccountFact::AttestationSource { source } => {
                match ledger.attestation_sources.get(&cut) {
                    Some(existing) if existing != source => ledger
                        .conflicts
                        .push(format!("conflicting balance source at {cut}")),
                    Some(_) => {}
                    None => {
                        ledger.attestation_sources.insert(cut, source.clone());
                    }
                }
            }
            AccountFact::PostingInputs { posting } => {
                if ledger.order_fee_inputs.contains_key(&posting.posting_id) {
                    ledger.conflicts.push(format!(
                        "conflicting fee application {}",
                        posting.posting_id
                    ));
                }
                match ledger.posting_inputs.get(&posting.posting_id) {
                    Some(existing) if existing != posting => ledger.conflicts.push(format!(
                        "conflicting recorded inputs {}",
                        posting.posting_id
                    )),
                    Some(_) => {}
                    None => {
                        ledger
                            .posting_inputs
                            .insert(posting.posting_id.clone(), posting.clone());
                    }
                }
            }
            AccountFact::SeparateCommission {
                trade_id,
                posting_id,
            } => {
                if trade_id.is_empty()
                    || posting_id.is_empty()
                    || ledger
                        .separate_commissions
                        .iter()
                        .any(|(t, p)| (t == trade_id) != (p == posting_id))
                {
                    ledger
                        .conflicts
                        .push(format!("conflicting commission identity {trade_id}"));
                } else {
                    ledger
                        .separate_commissions
                        .insert(trade_id.clone(), posting_id.clone());
                    if let Some(fill) = ledger.fills.get(trade_id) {
                        ledger.execution_postings.insert(
                            posting_id.clone(),
                            (fill.order_id.clone(), trade_id.clone()),
                        );
                    }
                }
            }
            AccountFact::OrderAddress {
                order_id,
                api_client,
                address,
            } => {
                self.order_addresses
                    .entry((
                        origin.to_owned(),
                        account.to_owned(),
                        api_client.clone(),
                        address.clone(),
                    ))
                    .or_default()
                    .insert(order_id.clone());
            }
            AccountFact::ExecutionPosting {
                order_id,
                trade_id,
                posting_id,
            } => {
                let link = (order_id.clone(), trade_id.clone());
                if order_id.is_empty()
                    || trade_id.is_empty()
                    || posting_id.is_empty()
                    || ledger
                        .execution_postings
                        .get(posting_id)
                        .is_some_and(|original| original != &link)
                    || ledger
                        .fills
                        .get(trade_id)
                        .is_some_and(|f| f.order_id != *order_id)
                {
                    ledger
                        .conflicts
                        .push(format!("conflicting execution posting {posting_id}"));
                } else {
                    ledger.execution_postings.insert(posting_id.clone(), link);
                }
            }
            AccountFact::OrderFeeInputs(inputs) => {
                if ledger.posting_inputs.contains_key(&inputs.posting_id) {
                    ledger
                        .conflicts
                        .push(format!("conflicting fee application {}", inputs.posting_id));
                }
                match ledger.order_fee_inputs.get(&inputs.posting_id) {
                    Some(existing) if existing != inputs.as_ref() => ledger.conflicts.push(
                        format!("conflicting order fee inputs {}", inputs.posting_id),
                    ),
                    Some(_) => {}
                    None => {
                        ledger
                            .order_fee_inputs
                            .insert(inputs.posting_id.clone(), inputs.as_ref().clone());
                    }
                }
            }
            AccountFact::OccurrenceSource {
                occurrence_id,
                source,
                record_id,
            } => {
                let sources = ledger.occurrence_sources.entry(*occurrence_id).or_default();
                if sources
                    .iter()
                    .any(|existing| existing.record_id != *record_id)
                {
                    ledger.conflicts.push(format!(
                        "conflicting native occurrence identity {occurrence_id}"
                    ));
                } else if !sources.iter().any(|existing| existing.source == *source) {
                    sources.push(OccurrenceSource {
                        source: source.clone(),
                        record_id: record_id.clone(),
                        first_received_cut: cut,
                    });
                }
            }
            AccountFact::InceptionCoverage {
                completion_id,
                required,
                observed,
                attestation_cut,
                sources,
            } => match ledger.inception_completions.get(completion_id) {
                Some(existing)
                    if existing.required != *required
                        || existing.observed != *observed
                        || existing.attestation_cut != *attestation_cut
                        || existing.sources != *sources =>
                {
                    ledger
                        .conflicts
                        .push(format!("conflicting inception completion {completion_id}"));
                }
                Some(_) => {}
                None => {
                    ledger.inception_completions.insert(
                        *completion_id,
                        InceptionCompletion {
                            required: required.clone(),
                            observed: observed.clone(),
                            attestation_cut: *attestation_cut,
                            first_received_cut: cut,
                            sources: sources.clone(),
                        },
                    );
                    ledger.active_inception_completion = Some(*completion_id);
                }
            },
            AccountFact::Occurrence { occurrence } => {
                match ledger.occurrences.get(&occurrence.id) {
                    Some(existing) if existing != occurrence => {
                        ledger
                            .conflicts
                            .push(format!("conflicting occurrence {}", occurrence.id));
                    }
                    Some(_) => {}
                    None => {
                        ledger.occurrences.insert(occurrence.id, occurrence.clone());
                    }
                }
            }
            AccountFact::PostingTerm { term, source } => {
                let published = (term.clone(), source.clone());
                match ledger.published_posting_terms.get(&term.id) {
                    Some(existing) if existing != &published => {
                        ledger
                            .conflicts
                            .push(format!("conflicting published term {}", term.id));
                    }
                    Some(_) => {}
                    None => {
                        ledger.published_posting_terms.insert(term.id, published);
                    }
                }
            }
            AccountFact::PostingCause {
                posting_id,
                occurrence_id,
                term_id,
                order_id,
            } => {
                let key = posting_id.clone();
                let evidence = PostingEvidence {
                    occurrence_id: *occurrence_id,
                    term_id: *term_id,
                    order_id: order_id.clone(),
                };
                match ledger.posting_terms.get(&key) {
                    Some(existing) if existing != &evidence => {
                        ledger
                            .conflicts
                            .push(format!("conflicting posting term {posting_id}"));
                    }
                    Some(_) => {}
                    None => {
                        ledger.posting_terms.insert(key, evidence);
                    }
                }
            }
            AccountFact::OrderCancellation {
                order_id,
                client_order_id,
                canceled_quantity,
                effective_at,
                source,
            } => {
                if order_id.is_empty() || canceled_quantity.is_negative() {
                    ledger
                        .conflicts
                        .push("invalid order cancellation quantity or identity".to_owned());
                    return;
                }
                let resolved_client = if client_order_id.is_empty() {
                    match ledger.orders.get(order_id) {
                        Some(order) if !order.client_order_id.is_empty() => {
                            Some(order.client_order_id.clone())
                        }
                        Some(_) | None => None,
                    }
                } else {
                    Some(client_order_id.clone())
                };
                let records = ledger
                    .order_cancellations
                    .entry(order_id.clone())
                    .or_default();
                if records.iter().any(|record| {
                    record.effective_at == *effective_at
                        && record.canceled_quantity != *canceled_quantity
                }) {
                    ledger
                        .conflicts
                        .push(format!("conflicting cancellation quantity for {order_id}"));
                } else if !records.iter().any(|record| record.source == *source) {
                    records.push(OrderCancellationRecord {
                        order_id: order_id.clone(),
                        client_order_id: resolved_client.clone(),
                        canceled_quantity: canceled_quantity.clone(),
                        effective_at: effective_at.clone(),
                        source: source.clone(),
                        received_cut: cut,
                    });
                }
                if let Some(order) = ledger.orders.get_mut(order_id) {
                    if resolved_client.as_ref().is_some_and(|id| {
                        !order.client_order_id.is_empty() && id != &order.client_order_id
                    }) {
                        ledger
                            .conflicts
                            .push(format!("conflicting cancellation client for {order_id}"));
                    }
                    if !order.terminal {
                        order.terminal = true;
                        order.filled = None;
                        order.cut = cut;
                    }
                    order.status = "canceled".to_owned();
                }
                if let Some(client) = resolved_client {
                    if let Some(reserve) =
                        self.open_reserves
                            .get_mut(&(origin.to_owned(), account.to_owned(), client))
                    {
                        reserve.terminal_filled_cut.get_or_insert(cut);
                    }
                }
            }
            AccountFact::OrderPostingClosure {
                client_order_id,
                posting_ids,
                remaining_debit,
            } => {
                let rkey = (
                    origin.to_owned(),
                    account.to_owned(),
                    client_order_id.clone(),
                );
                self.order_posting_closures.insert(
                    rkey,
                    OrderPostingClosure {
                        asset: asset.clone(),
                        posting_ids: posting_ids.clone(),
                        remaining_debit: remaining_debit.clone(),
                    },
                );
            }
            AccountFact::SettlementClaim(claim) => {
                let SettlementClaimInput {
                    occurrence_id,
                    record_id,
                    posting_id,
                    listing,
                    before_quantity,
                    after_quantity,
                    yes_payout,
                    no_payout,
                    resolution_side,
                    effective_at,
                    stated_cash_amount,
                } = claim.as_ref();
                let listing_key = scoped_key(listing.id());
                let mut changed_claim = false;
                match ledger.settlement_claims.get(posting_id) {
                    Some(existing)
                        if existing.occurrence_id != *occurrence_id
                            || existing.record_id != *record_id
                            || existing.listing != *listing
                            || existing.before_quantity != *before_quantity
                            || existing.after_quantity != *after_quantity
                            || existing.yes_payout != *yes_payout
                            || existing.no_payout != *no_payout
                            || existing.resolution_side != *resolution_side
                            || existing.stated_cash_amount != *stated_cash_amount =>
                    {
                        ledger
                            .conflicts
                            .push(format!("conflicting settlement claim {posting_id}"));
                    }
                    Some(_) => {}
                    None => {
                        ledger.settlement_claims.insert(
                            posting_id.clone(),
                            SettlementClaimRecord {
                                occurrence_id: *occurrence_id,
                                record_id: record_id.clone(),
                                posting_id: posting_id.clone(),
                                listing: listing.clone(),
                                before_quantity: before_quantity.clone(),
                                after_quantity: after_quantity.clone(),
                                yes_payout: yes_payout.clone(),
                                no_payout: no_payout.clone(),
                                resolution_side: resolution_side.clone(),
                                effective_at: effective_at.clone(),
                                stated_cash_amount: stated_cash_amount.clone(),
                                received_cut: cut,
                                bound_yes_claim: None,
                                bound_no_claim: None,
                                applied_cash: None,
                            },
                        );
                        changed_claim = true;
                    }
                }
                if changed_claim {
                    ledger.reconcile_settlement_claims_for(&listing_key);
                }
            }
        }
    }

    fn apply_position_fact(
        &mut self,
        origin: &str,
        account: &str,
        fact: &PositionFact,
        cut: u64,
        stamp: Stamp,
    ) {
        let inventory_source_retained = match fact {
            PositionFact::AbsentFromInventory {
                inventory_source, ..
            } => self.has_retained_source(inventory_source),
            PositionFact::PostingInputs { .. }
            | PositionFact::OccurrenceSource { .. }
            | PositionFact::Posting { .. }
            | PositionFact::Attestation { .. }
            | PositionFact::Inventory { .. }
            | PositionFact::InceptionCoverage { .. }
            | PositionFact::Occurrence { .. }
            | PositionFact::PostingTerm { .. }
            | PositionFact::PostingCause { .. } => true,
        };
        let custody = self.custody_start(origin);
        let ledger = self
            .account_positions
            .entry((origin.to_owned(), account.to_owned()))
            .or_default();
        ledger.evidence_cut = cut;
        match fact {
            PositionFact::AbsentFromInventory {
                listing,
                source_cut,
                source_stamp,
                ..
            } => {
                if *source_cut > cut || !inventory_source_retained {
                    ledger
                        .conflicts
                        .push("invalid position inventory source cut".to_owned());
                } else {
                    ledger.attest(PositionRecord {
                        origin: origin.to_owned(),
                        account: account.to_owned(),
                        asset: None,
                        listing: listing.clone(),
                        qty: Q::zero(),
                        cost_basis: None,
                        realized_pnl: None,
                        unrealized_pnl: None,
                        cut: *source_cut,
                        stamp: *source_stamp,
                    });
                }
            }
            PositionFact::PostingInputs { posting } => {
                match ledger.posting_inputs.get(&posting.posting_id) {
                    Some(existing) if existing != posting => ledger.conflicts.push(format!(
                        "conflicting position inputs {}",
                        posting.posting_id
                    )),
                    Some(_) => {}
                    None => {
                        ledger
                            .posting_inputs
                            .insert(posting.posting_id.clone(), posting.clone());
                    }
                }
            }
            PositionFact::OccurrenceSource {
                occurrence_id,
                source,
                record_id,
            } => {
                let sources = ledger.occurrence_sources.entry(*occurrence_id).or_default();
                if sources
                    .iter()
                    .any(|existing| existing.record_id != *record_id)
                {
                    ledger.conflicts.push(format!(
                        "conflicting position occurrence identity {occurrence_id}"
                    ));
                } else if !sources.iter().any(|existing| existing.source == *source) {
                    sources.push(OccurrenceSource {
                        source: source.clone(),
                        record_id: record_id.clone(),
                        first_received_cut: cut,
                    });
                }
            }
            PositionFact::Posting {
                listing,
                posting_id,
                quantity,
            } => {
                let position = ledger
                    .positions
                    .entry(scoped_key(listing.id()))
                    .or_insert_with(|| PositionLedger {
                        listing: listing.clone(),
                        postings: BTreeMap::new(),
                        received: BTreeMap::new(),
                        attestation: None,
                    });
                match position.postings.get(posting_id) {
                    Some(existing) if existing != quantity => ledger
                        .conflicts
                        .push(format!("conflicting position posting {posting_id}")),
                    Some(_) => {}
                    None => {
                        position
                            .postings
                            .insert(posting_id.clone(), quantity.clone());
                        position.received.insert(posting_id.clone(), cut);
                        ledger.latest_posting_cut = Some(cut);
                    }
                }
            }
            PositionFact::Attestation { listing, quantity } => {
                ledger.attest(PositionRecord {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: None,
                    listing: listing.clone(),
                    qty: quantity.clone(),
                    cost_basis: None,
                    realized_pnl: None,
                    unrealized_pnl: None,
                    cut,
                    stamp,
                });
            }
            PositionFact::Inventory { attestations } => {
                let inventory: BTreeMap<_, _> = attestations
                    .iter()
                    .map(|(listing, at)| (scoped_key(listing.id()), *at))
                    .collect();
                if inventory.len() != attestations.len() {
                    ledger
                        .conflicts
                        .push("duplicate instrument in position inventory".to_owned());
                }
                if ledger.inventory.as_ref().is_some_and(|prior| prior.keys().any(|key| {
                    !inventory.contains_key(key) && ledger.positions.get(key)
                        .and_then(|position| position.attestation.as_ref())
                        .is_some_and(|a| !a.qty.is_zero())
                })) {
                    ledger.last_quantity_change = cut;
                }
                ledger.inventory = Some(inventory);
                ledger.inventory_cut = Some(cut);
                // A complete inventory since custody began states the account's positions; one
                // equal to the last kept states nothing new.
                if custody.is_some_and(|(start, _)| cut >= start) {
                    if let Some(quantities) = ledger.inventory_quantities(cut) {
                        if ledger
                            .snapshots
                            .values()
                            .next_back()
                            .is_none_or(|(_, last)| *last != quantities)
                        {
                            ledger.snapshots.insert(cut, (stamp.wall_ns, quantities));
                        }
                    }
                }
            }
            PositionFact::InceptionCoverage {
                required,
                observed,
                inventory_cut,
                sources,
            } => {
                ledger.required = required.clone();
                ledger.coverage = observed.clone();
                ledger.covered_inventory_cut = Some(*inventory_cut);
                ledger.coverage_sources = sources.clone();
                ledger.covered_at = Some(cut);
                ledger.covered_inventory = ledger.inventory_quantities(*inventory_cut);
            }
            PositionFact::Occurrence { occurrence } => {
                match ledger.occurrences.get(&occurrence.id) {
                    Some(existing) if existing != occurrence => ledger
                        .conflicts
                        .push(format!("conflicting position occurrence {}", occurrence.id)),
                    Some(_) => {}
                    None => {
                        ledger.occurrences.insert(occurrence.id, occurrence.clone());
                    }
                }
            }
            PositionFact::PostingTerm { term, source } => {
                let published = (term.clone(), source.clone());
                match ledger.published_posting_terms.get(&term.id) {
                    Some(existing) if existing != &published => ledger
                        .conflicts
                        .push(format!("conflicting position term {}", term.id)),
                    Some(_) => {}
                    None => {
                        ledger.published_posting_terms.insert(term.id, published);
                    }
                }
            }
            PositionFact::PostingCause {
                listing,
                posting_id,
                occurrence_id,
                term_id,
            } => {
                let key = (scoped_key(listing.id()), posting_id.clone());
                let evidence = PostingEvidence {
                    occurrence_id: *occurrence_id,
                    term_id: *term_id,
                    order_id: None,
                };
                match ledger.posting_terms.get(&key) {
                    Some(existing) if existing != &evidence => ledger
                        .conflicts
                        .push(format!("conflicting position cause {posting_id}")),
                    Some(_) => {}
                    None => {
                        ledger.posting_terms.insert(key, evidence);
                    }
                }
            }
        }
    }

    /// Native positions are checked once per account, independently of cash currency.
    pub fn account_positions(&self, origin: &str, account: &str) -> Option<&AccountPositions> {
        self.account_positions
            .get(&(origin.to_owned(), account.to_owned()))
    }

    pub fn all_account_positions(&self) -> &BTreeMap<(String, String), AccountPositions> {
        &self.account_positions
    }

    /// The account's positions from their opening (ACCEPTANCE B2): the first complete inventory
    /// received since custody began relative to which every position posting received so far is
    /// placed ([`place`]). Every inventory kept after it, and the current one, states for each
    /// listing the opening's quantity plus the position postings after the opening received
    /// before it; one they do not explain leaves the account pending. Each posting after the
    /// opening is held to the term that governs it. Nothing before the opening is a condition.
    pub fn check_account_positions(&self, origin: &str, account: &str) -> Verdict<Q> {
        let Some(ledger) = self.account_positions(origin, account) else {
            return Verdict::Rejected {
                reason: RejectReason::AttestationMissing,
            };
        };
        if !ledger.conflicts.is_empty() {
            return Verdict::Rejected {
                reason: RejectReason::AccountConflict,
            };
        }
        let Some((custody, custody_wall_ns)) = self.custody_start(origin) else {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        };
        let clock = self.clock_bound_ns().map(|bound_ns| ClockBound {
            custody_wall_ns,
            bound_ns,
        });
        let placeable = |id: &str, cut: u64| {
            let inputs = ledger.posting_inputs.get(id);
            Placeable {
                cut,
                booked: inputs.and_then(|inputs| inputs.effective_at.as_ref()),
                own: inputs
                    .and_then(|inputs| inputs.order_id.as_deref())
                    .is_some_and(|order| self.desk_order(origin, account, order)),
            }
        };
        // Every position posting with the cut it was received at.
        let mut postings = Vec::new();
        for (key, position) in &ledger.positions {
            for (id, quantity) in &position.postings {
                postings.push((key, id, quantity, position.received.get(id).copied()));
            }
        }
        let opening = ledger.snapshots.range(custody..).find(|(cut, (wall, _))| {
            let stated = Stated {
                cut: **cut,
                received_wall_ns: *wall,
                as_of: None,
            };
            postings.iter().all(|(_, id, quantity, received)| {
                quantity.is_zero()
                    || received.is_some_and(|received| {
                        place(&placeable(id, received), &stated, clock) != Placement::Unplaced
                    })
            })
        });
        let Some((opening_cut, (opening_wall_ns, opened))) = opening else {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        };
        let stated = Stated {
            cut: *opening_cut,
            received_wall_ns: *opening_wall_ns,
            as_of: None,
        };
        let after: Vec<(&Key, &String, &Q, u64)> = postings
            .iter()
            .filter_map(|(key, id, quantity, received)| {
                let received = (*received)?;
                (place(&placeable(id, received), &stated, clock) == Placement::After)
                    .then_some((*key, *id, *quantity, received))
            })
            .collect();
        let Some(current_cut) = ledger.inventory_cut else {
            return Verdict::Rejected {
                reason: RejectReason::AttestationMissing,
            };
        };
        let Some(current) = ledger.inventory_quantities(current_cut) else {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        };
        let mut statements: Vec<(u64, &BTreeMap<Key, Q>)> = ledger
            .snapshots
            .range(opening_cut + 1..)
            .map(|(cut, (_, quantities))| (*cut, quantities))
            .collect();
        statements.push((current_cut, &current));
        for (cut, quantities) in statements {
            let mut keys: BTreeSet<&Key> = opened.keys().collect();
            keys.extend(quantities.keys());
            keys.extend(after.iter().map(|(key, ..)| *key));
            for key in keys {
                let since: Vec<Q> = after
                    .iter()
                    .filter(|(posted, _, _, received)| *posted == key && *received < cut)
                    .map(|(_, _, quantity, _)| (*quantity).clone())
                    .collect();
                let open = match opened.get(key) {
                    Some(quantity) => quantity.clone(),
                    None => Q::zero(),
                };
                let held = match quantities.get(key) {
                    Some(quantity) => quantity.clone(),
                    None => Q::zero(),
                };
                if !conservation_admits(&check_explained(
                    Coordinate::Position,
                    &open,
                    &since,
                    &held,
                )) {
                    return Verdict::Rejected {
                        reason: RejectReason::IncompleteHistory,
                    };
                }
            }
        }
        let after_ids: BTreeSet<(&Key, &String)> =
            after.iter().map(|(key, id, ..)| (*key, *id)).collect();
        for (key, position) in &ledger.positions {
            let mut applications = Vec::new();
            for (id, quantity) in position.postings.iter().filter(|(id, _)| after_ids.contains(&(key, *id))) {
                let Some(evidence) = ledger.posting_terms.get(&(key.clone(), id.clone())) else {
                    return Verdict::Rejected {
                        reason: RejectReason::PostingTermMissing,
                    };
                };
                applications.push(PostingKey {
                    occurrence_id: evidence.occurrence_id,
                    term_id: evidence.term_id,
                });
                let Some(occurrence) = ledger.occurrences.get(&evidence.occurrence_id) else {
                    return Verdict::Rejected {
                        reason: RejectReason::PostingTermMissing,
                    };
                };
                let Some((term, source)) = ledger.published_posting_terms.get(&evidence.term_id)
                else {
                    return Verdict::Rejected {
                        reason: RejectReason::PostingTermMissing,
                    };
                };
                if !self.has_retained_source(source)
                    || !ledger
                        .occurrence_sources
                        .get(&evidence.occurrence_id)
                        .is_some_and(|sources| {
                            sources.iter().any(|record| {
                                !record.record_id.is_empty()
                                    && self.has_retained_source(&record.source)
                            })
                        })
                {
                    return Verdict::Rejected {
                        reason: RejectReason::PostingTermMissing,
                    };
                }
                if ledger.posting_inputs.get(id).is_some_and(|inputs| {
                    !self.posting_declaration_matches(origin, inputs, occurrence, term, source)
                }) {
                    return Verdict::Rejected {
                        reason: RejectReason::PostingTermMissing,
                    };
                }
                let check = check_posting_term(
                    &TermPosting {
                        occurrence_id: evidence.occurrence_id,
                        term_id: evidence.term_id,
                        amount: quantity.clone(),
                    },
                    occurrence,
                    term,
                );
                if !conservation_admits(&check) {
                    return check;
                }
            }
            match check_posting_uniqueness(&applications) {
                Verdict::Established { .. } => {}
                Verdict::Rejected { reason } => return Verdict::Rejected { reason },
                Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                } => {
                    return Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    }
                }
            }
        }
        Verdict::Established { checked: Q::zero() }
    }

    fn refresh_account_reserves(&mut self, origin: &str, account: &str) {
        let closures: Vec<_> = self
            .order_posting_closures
            .iter()
            .filter(|((o, a, _), _)| o == origin && a == account)
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        if closures.is_empty()
            || !conservation_admits(&self.check_account_conservation(origin, account))
        {
            return;
        }
        for (rkey, closure) in closures {
            let Some(reserve) = self.open_reserves.get(&rkey).cloned() else {
                continue;
            };
            if scoped_key(reserve.asset.id()) != scoped_key(closure.asset.id()) {
                continue;
            }
            let Some(ledger) = self.account(origin, account, &closure.asset) else {
                continue;
            };
            let declared: BTreeSet<_> = closure.posting_ids.iter().cloned().collect();
            if declared.len() != closure.posting_ids.len() {
                continue;
            }
            let Some(order_id) = self.posting_order(&rkey) else {
                continue;
            };
            let mut linked: BTreeSet<_> = ledger
                .posting_terms
                .iter()
                .filter_map(|(id, evidence)| {
                    if evidence.order_id.as_deref() == Some(order_id) {
                        Some(id.clone())
                    } else {
                        None
                    }
                })
                .collect();
            linked.extend(
                ledger
                    .order_fee_inputs
                    .values()
                    .filter(|inputs| inputs.order_id == order_id)
                    .map(|inputs| inputs.posting_id.clone()),
            );
            linked.extend(
                ledger
                    .execution_postings
                    .iter()
                    .filter(|(_, (id, _))| id == order_id)
                    .map(|(id, _)| id.clone()),
            );
            linked.extend(
                ledger
                    .posting_inputs
                    .values()
                    .filter(|p| p.order_id.as_deref() == Some(order_id))
                    .map(|p| p.posting_id.clone()),
            );
            if declared != linked {
                continue;
            }
            let amounts: Option<Vec<_>> = closure
                .posting_ids
                .iter()
                .map(|id| ledger.postings.get(id).map(|p| p.amount.clone()))
                .collect();
            let Some(amounts) = amounts else {
                continue;
            };
            let debit = sum_postings(&amounts).neg();
            let release = releasable_after_reconciliation(
                &reserve.original_debit,
                &debit,
                &closure.remaining_debit,
                true,
                true,
            );
            if !conservation_admits(&release) {
                let key = (
                    origin.to_owned(),
                    account.to_owned(),
                    scoped_key(closure.asset.id()),
                );
                if let Some(ledger) = self.accounts.get_mut(&key) {
                    ledger
                        .conflicts
                        .push(format!("invalid continuation reserve for {}", rkey.2));
                }
                continue;
            }
            if closure.remaining_debit.is_zero() {
                if let Some(reserve) = self.open_reserves.remove(&rkey) {
                    self.committed_filled_loss
                        .entry(rkey)
                        .or_insert((reserve.asset, reserve.worst_loss));
                }
            } else if let Some(reserve) = self.open_reserves.get_mut(&rkey) {
                reserve.worst_debit = closure.remaining_debit.clone();
            }
        }
    }

    /// Every account coordinate and every posted entry must have positive conservation evidence.
    /// A different currency in the same keeper account cannot be ignored because today's order
    /// is denominated in USD. Independent accounts remain independently admissible.
    pub fn check_account_conservation(&self, origin: &str, account: &str) -> Verdict<Q> {
        self.check_conserved_ledgers(origin, account, self.accounts.values()
            .filter(|l| l.origin == origin && l.account == account))
    }

    /// One native cash ledger AND the account's complete position inventory.
    /// This is not evidence that the pool is economically segregated. A caller
    /// claiming account-wide solvency must check every liable pool.
    pub fn check_pool_conservation(&self, origin: &str, account: &str, asset: &Asset) -> Verdict<Q> {
        self.check_conserved_ledgers(origin, account, self.account(origin, account, asset))
    }

    /// Where custody of `origin` began: the cut and wall instant of the first word that named it
    /// as acting, its trading inception (ACCEPTANCE B2).
    pub fn custody_start(&self, origin: &str) -> Option<(u64, u64)> {
        self.word.as_ref()?.custody.get(origin).copied()
    }

    /// The measured distance between this desk's wall clock and UTC: of the time authorities
    /// that measured both, the least offset magnitude plus uncertainty.
    pub fn clock_bound_ns(&self) -> Option<u64> {
        self.clock_truths
            .values()
            .filter_map(|truth| {
                let offset = truth.offset_ns?;
                let uncertainty = truth.uncertainty_ns?;
                offset.unsigned_abs().checked_add(uncertainty)
            })
            .min()
    }

    /// An order of the desk's in `(origin, account)`: one it entered under a client id it
    /// submitted.
    fn desk_order(&self, origin: &str, account: &str, order_id: &str) -> bool {
        self.accounts.values().any(|ledger| {
            ledger.origin == origin
                && ledger.account == account
                && self.desk_submitted(ledger, order_id)
        })
    }

    /// What placement reads for a cash ledger: where custody began, the postings of orders the
    /// desk sent, and the clock bound from custody.
    pub(crate) fn placement_context(
        &self,
        ledger: &AccountLedger,
    ) -> (Option<u64>, BTreeSet<String>, Option<ClockBound>) {
        let custody = self.custody_start(&ledger.origin);
        let own = ledger
            .postings
            .keys()
            .filter(|id| {
                ledger
                    .posting_order_id(id)
                    .is_some_and(|order| self.desk_submitted(ledger, order))
            })
            .cloned()
            .collect();
        let clock = custody.and_then(|(_, custody_wall_ns)| {
            self.clock_bound_ns().map(|bound_ns| ClockBound {
                custody_wall_ns,
                bound_ns,
            })
        });
        (custody.map(|(cut, _)| cut), own, clock)
    }

    /// The account's opening (ACCEPTANCE B2), by [`AccountLedger::opening`].
    pub fn opening(&self, ledger: &AccountLedger) -> Option<u64> {
        let (custody, own, clock) = self.placement_context(ledger);
        ledger.opening(custody?, &own, clock)
    }

    /// The account's cash from its opening ([`AccountLedger::check_opening_cash`]).
    pub fn check_opening_cash(&self, ledger: &AccountLedger) -> Verdict<Q> {
        let (custody, own, clock) = self.placement_context(ledger);
        ledger.check_opening_cash(custody, &own, clock)
    }

    /// The debits a statement received at `cut` cannot reflect: every posting it does not
    /// place within it.
    fn unreflected(&self, ledger: &AccountLedger, cut: u64) -> Vec<Q> {
        let (_, own, clock) = self.placement_context(ledger);
        let received_wall_ns = match (ledger.cash_attestations.get(&cut), ledger.available_stamp) {
            (Some(attested), _) => attested.received_wall_ns,
            (None, Some(stamp)) if ledger.available_cut == Some(cut) => stamp.wall_ns,
            (None, Some(_) | None) => {
                return ledger
                    .postings
                    .values()
                    .filter(|posting| posting.cut > cut)
                    .map(|posting| posting.amount.clone())
                    .collect()
            }
        };
        let stated = Stated {
            cut,
            received_wall_ns,
            as_of: ledger
                .cash_attestations
                .get(&cut)
                .and_then(|attested| attested.as_of.as_ref()),
        };
        ledger
            .postings
            .iter()
            .filter(|(id, posting)| {
                place(&ledger.placeable(id, posting, &own), &stated, clock) != Placement::Within
            })
            .map(|(_, posting)| posting.amount.clone())
            .collect()
    }

    /// The statements funding reads, each the latest the keeper made since custody began and
    /// each retained: once the account's cash is established from its opening, its total and
    /// its available, hold and net-liquidation figures; and the inventory once its positions are
    /// established from theirs. A run boundary changes none of them.
    pub fn keeper_coverage(&self, origin: &str, account: &str, asset: &Asset) -> KeeperCoverage {
        let Some(ledger) = self.account(origin, account, asset) else {
            return KeeperCoverage::default();
        };
        let Some((custody, _)) = self.custody_start(origin) else {
            return KeeperCoverage::default();
        };
        let established = !self.is_in_maintenance(origin)
            && conservation_admits(&self.check_opening_cash(ledger));
        let latest = |cut: Option<u64>| {
            cut.filter(|cut| {
                established
                    && *cut >= custody
                    && ledger
                        .attestation_sources
                        .get(cut)
                        .is_some_and(|source| self.has_retained_source(source))
            })
        };
        KeeperCoverage {
            total: latest(ledger.cash_attestations.keys().next_back().copied()),
            available: latest(ledger.available_cut),
            hold: latest(ledger.hold_cut),
            net_liquidation: latest(ledger.net_liquidation_cut),
            inventory: self.covered_inventory_receipt(origin, account),
        }
    }

    fn check_conserved_ledgers<'a>(&self, origin: &str, account: &str,
        ledgers: impl IntoIterator<Item = &'a AccountLedger>) -> Verdict<Q> {
        let mut found = false;
        for ledger in ledgers
        {
            found = true;
            if self.physical_delivery(ledger).is_err() {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            }
            let cash = self.check_opening_cash(ledger);
            if !conservation_admits(&cash) {
                return cash;
            }
            let (custody, own, clock) = self.placement_context(ledger);
            let Some(opening) = custody.and_then(|custody| ledger.opening(custody, &own, clock))
            else {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            };
            if !ledger
                .attestation_sources
                .get(&opening)
                .is_some_and(|source| self.has_retained_source(source))
            {
                return Verdict::Rejected {
                    reason: RejectReason::AttestationMissing,
                };
            }
            // What the law checks is the account's change since its opening: every posting after
            // it, each by the term that governs it. Nothing before the opening is a condition.
            let after = ledger.after(opening, &own, clock);
            let mut applications = Vec::new();
            for (id, _) in &after {
                if let Some(evidence) = ledger.posting_terms.get(*id) {
                    applications.push(PostingKey {
                        occurrence_id: evidence.occurrence_id,
                        term_id: evidence.term_id,
                    });
                }
                if ledger.order_fee_inputs.contains_key(*id) && own.contains(*id) {
                    match self.order_fee_application(origin, account, &ledger.asset, id) {
                        Ok(application) => applications.push(PostingKey {
                            occurrence_id: application.posting.occurrence_id,
                            term_id: application.posting.term_id,
                        }),
                        Err(reason) => return Verdict::Rejected { reason },
                    }
                }
            }
            match check_posting_uniqueness(&applications) {
                Verdict::Established { .. } => {}
                Verdict::Rejected { reason } => return Verdict::Rejected { reason },
                Verdict::Refuted {
                    kind,
                    loc,
                    violation,
                } => {
                    return Verdict::Refuted {
                        kind,
                        loc,
                        violation,
                    }
                }
            }
            for (id, posting) in &after {
                let check = self.check_recorded_posting(ledger, id, &posting.amount);
                if !conservation_admits(&check) {
                    return check;
                }
            }
            if ledger
                .settlement_claims
                .values()
                .any(|claim| claim.applied_cash.is_none() && claim.received_cut > opening)
            {
                return Verdict::Rejected {
                    reason: RejectReason::PostingTermMissing,
                };
            }
        }
        if found {
            self.check_account_positions(origin, account)
        } else {
            Verdict::Rejected {
                reason: RejectReason::AttestationMissing,
            }
        }
    }

    fn check_recorded_posting(&self, ledger: &AccountLedger, id: &str, amount: &Q) -> Verdict<Q> {
        if let Some(inputs) = ledger.order_fee_inputs.get(id) {
            // A fee on an order the desk did not send is taken as the venue states it and held to
            // no schedule (Owen's rule of 14 December 2026, room #2399): such an order is no
            // condition of any pool, and the entry channel that selects its schedule is not the
            // desk's to know. What holds is that the venue's two statements of the fee agree
            // (`stated_order_fee`). An order the desk sent is held to its declared terms.
            if !self.desk_submitted(ledger, &inputs.order_id) {
                return stated_order_fee(ledger, inputs, amount);
            }
            return match self.order_fee_application(
                &ledger.origin,
                &ledger.account,
                &ledger.asset,
                id,
            ) {
                Ok(application) => application.check(),
                Err(reason) => Verdict::Rejected { reason },
            };
        }
        let Some(evidence) = ledger.posting_terms.get(id) else {
            return Verdict::Rejected {
                reason: RejectReason::PostingTermMissing,
            };
        };
        let Some(occurrence) = ledger.occurrences.get(&evidence.occurrence_id) else {
            return Verdict::Rejected {
                reason: RejectReason::PostingTermMissing,
            };
        };
        let Some((term, source)) = ledger.published_posting_terms.get(&evidence.term_id) else {
            return Verdict::Rejected {
                reason: RejectReason::PostingTermMissing,
            };
        };
        if !self.has_retained_source(source)
            || !ledger
                .occurrence_sources
                .get(&evidence.occurrence_id)
                .is_some_and(|sources| {
                    sources.iter().any(|record| {
                        !record.record_id.is_empty() && self.has_retained_source(&record.source)
                    })
                })
        {
            return Verdict::Rejected {
                reason: RejectReason::PostingTermMissing,
            };
        }
        if ledger.posting_inputs.get(id).is_some_and(|inputs| {
            !self.posting_declaration_matches(&ledger.origin, inputs, occurrence, term, source)
        }) {
            return Verdict::Rejected {
                reason: RejectReason::PostingTermMissing,
            };
        }
        check_posting_term(
            &TermPosting {
                occurrence_id: evidence.occurrence_id,
                term_id: evidence.term_id,
                amount: amount.clone(),
            },
            occurrence,
            term,
        )
    }

    /// Inspect a particular actual cash posting independently of unrelated account coverage
    /// gaps. This uses the same source and arithmetic checks as full account admission.
    pub fn check_cash_posting(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        posting_id: &str,
    ) -> Verdict<Q> {
        let Some(ledger) = self.account(origin, account, asset) else {
            return Verdict::Rejected {
                reason: RejectReason::PostingTermMissing,
            };
        };
        if !ledger.conflicts.is_empty() {
            return Verdict::Rejected {
                reason: RejectReason::AccountConflict,
            };
        }
        let Some(posting) = ledger.postings.get(posting_id) else {
            return Verdict::Rejected {
                reason: RejectReason::PostingTermMissing,
            };
        };
        self.check_recorded_posting(ledger, posting_id, &posting.amount)
    }

    pub fn account(&self, origin: &str, account: &str, asset: &Asset) -> Option<&AccountLedger> {
        self.accounts.get(&(
            origin.to_owned(),
            account.to_owned(),
            scoped_key(asset.id()),
        ))
    }

    /// Cancellation is a separate engine occurrence. A complete order posting statement is
    /// still the affirmative release extension point; missing amend/fill records cannot stand
    /// in for one, and cash closure alone cannot replenish an observed liquidity resource.
    pub fn order_cancellation_obligations(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        order_id: &str,
    ) -> Vec<OrderCancellationObligation> {
        use OrderCancellationObligation as Need;
        let Some(ledger) = self.account(origin, account, asset) else {
            return vec![Need::CancellationRecordMissing];
        };
        let Some(records) = ledger.order_cancellations.get(order_id) else {
            return vec![Need::CancellationRecordMissing];
        };
        let mut needed = Vec::new();
        if records.is_empty()
            || records
                .iter()
                .any(|record| !self.has_retained_source(&record.source))
        {
            needed.push(Need::RetainedCancellationSourceMissing);
        }
        let Some(order) = ledger
            .orders
            .get(order_id)
            .filter(|order| !order.client_order_id.is_empty())
        else {
            needed.push(Need::OrderIdentityUnbound);
            needed.push(Need::FinalExecutionCountAndQuantityLineage);
            needed.push(Need::CompletePostingClosure);
            return needed;
        };
        let key = (
            origin.to_owned(),
            account.to_owned(),
            order.client_order_id.clone(),
        );
        if self.posting_order(&key) != Some(order_id)
            || records
                .iter()
                .any(|r| r.client_order_id.as_ref().is_some_and(|c| c != &key.2))
        {
            needed.push(Need::OrderIdentityUnbound);
        }
        if !ledger.conflicts.is_empty() || !self.final_quantity(ledger, order) {
            needed.push(Need::FinalExecutionCountAndQuantityLineage);
        }
        // A declared closure can itself fail verification. Only the actual
        // discharge, including a grouped discharge, removes this obligation.
        if self.capital_release(&key).is_none() && !self.committed_filled_loss.contains_key(&key) {
            needed.push(Need::CompletePostingClosure);
        }
        needed
    }

    pub fn conservation_evidence(
        &self,
        origin: &str,
        account: &str,
    ) -> crate::source::ConservationEvidence {
        let mut cash = Vec::new();
        let mut versions = Vec::new();
        for ledger in self
            .accounts
            .values()
            .filter(|ledger| ledger.origin == origin && ledger.account == account)
        {
            let completion = ledger.active_inception_completion.and_then(|id| {
                ledger.inception_completions.get(&id).map(|completion| {
                    versions.extend(completion.sources.iter().cloned());
                    (
                        id,
                        completion.attestation_cut,
                        completion.first_received_cut,
                    )
                })
            });
            versions.extend(ledger.attestation_sources.values().cloned());
            versions.extend(
                ledger
                    .occurrence_sources
                    .values()
                    .flatten()
                    .map(|source| source.source.clone()),
            );
            versions.extend(
                ledger
                    .published_posting_terms
                    .values()
                    .map(|(_, source)| source.clone()),
            );
            for id in ledger.order_fee_inputs.keys() {
                if let Ok(application) =
                    self.order_fee_application(origin, account, &ledger.asset, id)
                {
                    versions.extend(application.sources);
                }
            }
            cash.push(crate::source::CashEvidence {
                asset: ledger.asset.clone(),
                attestation_cut: ledger.attested_cut,
                completion,
                evidence_cut: ledger.evidence_cut,
            });
        }
        let positions = self.account_positions(origin, account);
        if let Some(ledger) = positions {
            versions.extend(ledger.coverage_sources.iter().cloned());
            versions.extend(
                ledger
                    .occurrence_sources
                    .values()
                    .flatten()
                    .map(|source| source.source.clone()),
            );
            versions.extend(
                ledger
                    .published_posting_terms
                    .values()
                    .map(|(_, source)| source.clone()),
            );
        }
        let mut sources = Vec::new();
        for version in versions {
            if sources.iter().any(|(existing, _)| existing == &version) {
                continue;
            }
            if let Some(revision) = self
                .source_lineage(&version.source)
                .or_else(|| self.account_evidence_lineage(&version.source))
                .and_then(|lineage| {
                    lineage
                        .revisions
                        .iter()
                        .find(|revision| revision.version == version)
                })
            {
                sources.push((version, revision.observed_cut));
            }
        }
        crate::source::ConservationEvidence {
            origin: origin.to_owned(),
            account: account.to_owned(),
            cash,
            position_inventory_cut: positions.and_then(|ledger| ledger.inventory_cut),
            position_evidence_cut: positions.map(|ledger| ledger.evidence_cut),
            sources,
            verdict: self.check_account_conservation(origin, account),
        }
    }

    pub fn source_lineage(&self, source: &Source) -> Option<&SourceLineage> {
        self.source_lineages.get(&scoped_key(source.id()))
    }

    pub fn source_lineages(&self) -> &BTreeMap<Key, SourceLineage> {
        &self.source_lineages
    }

    pub fn account_evidence_lineage(&self, source: &Source) -> Option<&SourceLineage> {
        self.account_evidence_lineages.get(&scoped_key(source.id()))
    }

    pub fn account_evidence_lineages(&self) -> &BTreeMap<Key, SourceLineage> {
        &self.account_evidence_lineages
    }

    pub fn source_resolution(&self, source: &Source) -> SourceResolution {
        match self.source_lineages.get(&scoped_key(source.id())) {
            Some(lineage) => lineage.resolution(),
            None => SourceResolution::Unacquired,
        }
    }

    pub fn word(&self) -> Option<&WordState> {
        self.word.as_ref()
    }

    /// Verify shard-level funding when both the listing declares `exchange_index` and the venue's
    /// balance breakdown has attested per-shard balances (`"<origin> shard"`, `"{account}:{idx}"`).
    /// Returns `true` when the shard has sufficient balance or when the venue is not sharded.
    pub fn check_shard_funded(
        &self,
        origin: &str,
        account: &str,
        listing_code: &str,
        needed: &Q,
    ) -> bool {
        let Some(ex_q) = self.listing_param_scalar(origin, listing_code, b"exchange_index") else {
            return true;
        };
        let idx_str = match ex_q.floored().floor {
            Int::Zero => "0".to_owned(),
            Int::Of {
                sign: Sign::Pos,
                mag,
            } => match mag.into_mag() {
                Mag::Small { value } => value.to_string(),
                Mag::Wide { .. } => return true,
            },
            Int::Of {
                sign: Sign::Neg, ..
            } => return true,
        };
        let scope = Agreement::of(Scoped::of(b"shard", idx_str.as_bytes()));
        match self.account_term_scalar(origin, account, &scope, b"shard_balance") {
            Some(bal) => !matches!(bal.compare(needed), Cmp::Less),
            None => true,
        }
    }

    /// Closing a posting reserve need not extinguish the filled contract loss.
    pub fn has_unresolved_fill_exposure(&self, key: &ReserveKey) -> bool {
        self.committed_filled_loss
            .get(key)
            .is_some_and(|(_, loss)| loss.is_positive())
    }

    /// Look up the exchange-assigned `order_id` bound to `(origin, account, client_order_id)`.
    pub fn exchange_order_id_for(
        &self,
        origin: &str,
        account: &str,
        client_order_id: &str,
    ) -> Option<String> {
        for ((o, a, oid), cid) in &self.order_id_to_client {
            if o == origin && a == account && cid == client_order_id {
                return Some(oid.clone());
            }
        }
        None
    }

    /// Do not cancel using an address of a different API client, a prior session,
    /// or an address shared by two permanent orders.
    pub fn cancellation_address(
        &self,
        origin: &str,
        account: &str,
        client: &str,
        target: &str,
    ) -> Option<&str> {
        let mut addresses = self
            .order_addresses
            .iter()
            .filter_map(|((o, a, c, address), ids)| {
                if o != origin || a != account || c != client || ids.len() != 1 {
                    return None;
                }
                let id = ids.first()?;
                let reference = self
                    .order_id_to_client
                    .get(&(o.clone(), a.clone(), id.clone()));
                (id == target || reference.is_some_and(|v| v == target)).then_some(address.as_str())
            });
        let result = addresses.next()?;
        addresses.next().is_none().then_some(result)
    }

    pub fn has_client_order_id(&self, origin: &str, account: &str, client_order_id: &str) -> bool {
        let rkey = (
            origin.to_owned(),
            account.to_owned(),
            client_order_id.to_owned(),
        );
        self.submission_cut(&rkey).is_some()
            || self.open_reserves.contains_key(&rkey)
            || self.capital_release(&rkey).is_some()
            || self.committed_filled_loss.contains_key(&rkey)
            || self.released_zero_fill_reserves.contains_key(&rkey)
    }

    pub fn open_reserves(&self) -> &BTreeMap<ReserveKey, Reserve> {
        &self.open_reserves
    }

    pub fn forecasts(&self) -> &[ForecastRecord] {
        &self.forecasts
    }

    /// Exact buying-power funding check for a candidate order debit on `(origin, account, asset)`.
    pub fn check_funded(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        candidate_debit: &Q,
    ) -> Funded {
        if self.funding_component(origin, account, asset).is_err() {
            return Funded::Invalid {
                reason: FundingInvalid::ConservationRefused,
            };
        }
        let coverage=self.keeper_coverage(origin,account,asset);
        // The balance an order is funded from: the latest available figure, less every debit
        // its statement cannot reflect, or the figure itself, whichever is lower.
        let attested = match self.account(origin,account,asset) {
            Some(ledger) if ledger.holds_covered(&coverage) => match coverage
                .available
                .and_then(|cut| ledger.available_at(cut).map(|held| (cut, held)))
            {
                Some((cut, held)) => {
                    let latest = match &ledger.attested_available {
                        Some(avail) => Opt::Some { value: avail.clone() },
                        None => Opt::None,
                    };
                    established_or_lower(
                        &less_debits(&Opt::Some { value: held.clone() }, &self.unreflected(ledger, cut)),
                        &latest,
                    )
                }
                None => Opt::None,
            },
            Some(_) | None=>Opt::None,
        };
        let asset_key = scoped_key(asset.id());
        let reserves: Vec<Opt<Q>> = self
            .open_reserves
            .values()
            .filter(|r| {
                r.origin == origin && r.account == account && scoped_key(r.asset.id()) == asset_key
            })
            .map(|r| Opt::Some {
                value: r.worst_debit.clone(),
            })
            .collect();
        funded(
            &attested,
            &reserves,
            &Opt::Some {
                value: candidate_debit.clone(),
            },
        )
    }

    /// Derive exact post-cancel encumbrance for canceling a tracked active order (`target_id` may
    /// be either its `client_order_id` or its exchange `order_id`) on `(origin, account, asset)`.
    /// Returns `None` if no tracked active reserve matches `target_id` (zero tautological fallback).
    pub fn derived_post_cancel_encumbrance(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        target_id: &str,
    ) -> Option<Q> {
        if target_id.is_empty() {
            return None;
        }
        let asset_key = scoped_key(asset.id());
        let resolved_client_id = match self.order_id_to_client.get(&(
            origin.to_owned(),
            account.to_owned(),
            target_id.to_owned(),
        )) {
            Some(cid) => cid.as_str(),
            None => target_id,
        };
        let rkey = (
            origin.to_owned(),
            account.to_owned(),
            resolved_client_id.to_owned(),
        );
        let target_res = self.open_reserves.get(&rkey)?;
        if scoped_key(target_res.asset.id()) != asset_key {
            return None;
        }
        let mut existing_enc = Q::zero();
        for res in self.open_reserves.values() {
            if res.origin == origin
                && res.account == account
                && scoped_key(res.asset.id()) == asset_key
            {
                existing_enc = existing_enc.add(&res.worst_debit);
            }
        }
        Some(Q::zero().max(&existing_enc.sub(&target_res.worst_debit)))
    }

    /// Resolve a listing by `(origin, ticker_or_code)` with full `market -> event -> series`
    /// parent-agreement term inheritance.
    pub fn resolved_listing_by_code(&self, origin: &str, ticker_or_code: &str) -> Option<Listing> {
        let code = self.names.find(ticker_or_code.as_bytes())?;
        // Of the listings with this code under the origin, the first in key order, as a scan of
        // every listing in key order would find it.
        self.listing_codes
            .range((code, u32::MIN)..=(code, u32::MAX))
            .map(|&(code, registry)| stored::Name { registry, code })
            .filter(|name| stored::registry_belongs_to(self.names.bytes(name.registry), origin))
            .map(|name| self.names.key(name))
            .min()
            .and_then(|key| self.listings.get(&key))
            .map(|listing| self.resolved_listing(listing))
    }

    /// Look up an inherited scalar listing parameter (`price_tick`, `least_fill`, `full_payout`,
    /// `fee_multiplier`, `fee_coefficient`, `contract_size`, `quote_increment`, etc.) from `View`.
    pub fn listing_param_scalar(
        &self,
        origin: &str,
        ticker_or_code: &str,
        param_code: &[u8],
    ) -> Option<Q> {
        let resolved = self.resolved_listing_by_code(origin, ticker_or_code)?;
        for p in &resolved.params {
            if p.quantity.id().code() == param_code {
                if let ParamValue::Scalar { value } = &p.value {
                    return Some(value.clone());
                }
            }
        }
        None
    }

    /// Look up an inherited symbolic quantity parameter (`fee_type`, `product_type`, etc.) from `View`.
    pub fn listing_param_quantity(
        &self,
        origin: &str,
        ticker_or_code: &str,
        param_code: &[u8],
    ) -> Option<Vec<u8>> {
        let resolved = self.resolved_listing_by_code(origin, ticker_or_code)?;
        for p in &resolved.params {
            if p.quantity.id().code() == param_code {
                if let ParamValue::Quantity { quantity } = &p.value {
                    return Some(quantity.id().code().to_vec());
                }
            }
        }
        None
    }

    /// Look up a scalar parameter on a public agreement (e.g. Kalshi series/event).
    pub fn agreement_param_scalar(
        &self,
        registry: &str,
        code: &str,
        param_code: &[u8],
    ) -> Option<Q> {
        let key = (registry.as_bytes().to_vec(), code.as_bytes().to_vec());
        let entry = self.agreements.get(&key)?;
        let param_code = self.names.find(param_code)?;
        entry.params.iter().find_map(|p| {
            if p.quantity.code != param_code {
                return None;
            }
            if let stored::Value::Scalar(value) = &p.value {
                Some(self.names.scalar(*value))
            } else {
                None
            }
        })
    }

    /// Return all account-private term keys `(origin, account, scope_key)` stored in `View`.
    pub fn account_term_keys(&self) -> impl Iterator<Item = &AccountTermKey> {
        self.account_terms.keys()
    }

    /// Return the total count of account-private term scopes stored in `View`.
    pub fn account_terms_len(&self) -> usize {
        self.account_terms.len()
    }

    /// First observations, amendments and lifecycle changes invalidate the
    /// current charge or margin binding. Equal redelivery adds no term record.
    pub fn account_terms_changed_since(&self,origin:&str,account:&str,cut:u64)->bool{
        self.account_terms.iter().any(|((o,a,_),v)|o==origin && a==account && v.records.iter().any(|n|!matches!(n,Mag::Small{value} if *value<cut)))
        || self.account_lifecycles.iter().any(|((o,a,_),v)|o==origin && a==account && v.iter().any(|l|l.cut>=cut))
    }

    /// Return all account-private lifecycle histories keyed strictly by `(origin, account, target_key)`.
    pub fn account_lifecycles(&self) -> &BTreeMap<AccountTermKey, Vec<LifecycleRecord>> {
        &self.account_lifecycles
    }

    /// Look up all parameters on an account-private scope strictly by `(origin, account, scope)`.
    pub fn account_term_params(
        &self,
        origin: &str,
        account: &str,
        scope: &Agreement,
    ) -> Option<&[Param]> {
        let key = (
            origin.to_owned(),
            account.to_owned(),
            scoped_key(scope.id()),
        );
        self.account_terms.get(&key).map(|e| e.params.as_slice())
    }

    /// Look up a scalar parameter on an account-private scope strictly by `(origin, account, scope)`
    /// (zero implicit account resolution).
    pub fn account_term_scalar(
        &self,
        origin: &str,
        account: &str,
        scope: &Agreement,
        param_code: &[u8],
    ) -> Option<Q> {
        let params = self.account_term_params(origin, account, scope)?;
        for p in params {
            if p.quantity.id().code() == param_code {
                if let ParamValue::Scalar { value } = &p.value {
                    return Some(value.clone());
                }
            }
        }
        None
    }

    /// Only the current original bytes and publication identity. The reading
    /// compiler, not the keeper fold, addresses passages inside a document.
    pub fn term_publication(&self, citation: &crate::TermCitation) -> Option<&SourceRevision> {
        let lineage = self.source_lineage(&citation.version.source)?;
        if lineage.has_conflict() {
            return None;
        }
        lineage.active().filter(|r| r.version == citation.version && r.has_body())
    }

    /// Record all current original versions used by the WAL, including every
    /// member of a compound term. A partial set cannot describe that order.
    pub fn governing_sources_for_terms(
        &self,
        origin: &str,
        term_ids: &[String],
    ) -> Vec<SourceVersion> {
        let mut out = Vec::new();
        for id in term_ids {
            let Some(term) = self.venue_terms.get(&(origin.to_owned(), id.clone())) else {
                return Vec::new();
            };
            if term.provenance.is_empty() {
                return Vec::new();
            }
            for citation in &term.provenance {
                let Some(revision) = self.term_publication(citation) else {
                    return Vec::new();
                };
                if !out.contains(&revision.version) {
                    out.push(revision.version.clone());
                }
            }
        }
        out
    }

    /// Return the active [`OrderEndpointConfig`] (transport, default host, ack channel,
    /// idempotency body keys, and allowlisted submit/cancel endpoints) for `origin` at `at`.
    pub fn order_endpoint_config(
        &self,
        origin: &str,
        at: &UtcInstant,
    ) -> Option<&OrderEndpointConfig> {
        for ((term_origin, _), rec) in &self.venue_terms {
            if term_origin != origin || !is_term_active_at(rec, at) {
                continue;
            }
            if let VenueTermRule::OrderEndpoints(cfg) = &rec.rule {
                return Some(cfg);
            }
        }
        None
    }

    /// Return the active declarative [`RateQuotaSpec`] published for `origin` at `at`.
    pub fn rate_quota(&self, origin: &str, at: &UtcInstant) -> Option<RateQuotaSpec> {
        for ((term_origin, _), rec) in &self.venue_terms {
            if term_origin != origin || !is_term_active_at(rec, at) {
                continue;
            }
            if let VenueTermRule::RateQuota(spec) = &rec.rule {
                return Some(*spec);
            }
        }
        None
    }

    /// Return the active declarative [`CashHistorySpec`] published for `origin` at `at`.
    pub fn cash_history_spec(&self, origin: &str, at: &UtcInstant) -> Option<&CashHistorySpec> {
        let mut active = self.venue_terms.values().filter_map(|rec| {
            if rec.origin == origin && is_term_active_at(rec, at) {
                if let VenueTermRule::CashHistoryStreams(spec) = &rec.rule {
                    return Some(spec);
                }
            }
            None
        });
        let spec = active.next()?;
        active.next().is_none().then_some(spec)
    }

    /// A superseded traversal is still evidence, but cannot authorize new
    /// exposure. In particular an empty replacement can contradict two
    /// offsetting postings without causing any new accounting event.
    pub fn retire_keeper_history(&mut self, origin: &str, account: &str, source: &SourceVersion, cut: u64) {
        for ledger in self.accounts.values_mut().filter(|l| l.origin==origin && l.account==account) {
            if ledger.active_inception_completion.and_then(|id| ledger.inception_completions.get(&id))
                .is_some_and(|c| c.sources.contains(source)) {
                ledger.active_inception_completion=None;
                ledger.evidence_cut=cut;
            }
        }
        if let Some(p) = self.account_positions.get_mut(&(origin.to_owned(),account.to_owned())) {
            if p.coverage_sources.contains(source) {
                p.covered_inventory_cut=None;
                p.covered_inventory=None;
                p.evidence_cut=cut;
            }
        }
    }

    /// Cancelling a request on a multiplexed socket retires only that subscription.
    pub fn retire_subscription(&mut self, origin: &str, stream_id: u64, listing: &Agreement, extent: BookExtent) {
        let key = (origin.to_owned(), scoped_key(listing.id()));
        match extent {
            BookExtent::Full => self.drop_socket_book(key, stream_id, false),
            BookExtent::Top => {
                if self.top_quotes.get(&key).is_some_and(|q| q.stream_id == stream_id) {
                    self.top_quotes.remove(&key);
                }
            }
        }
    }

    /// Invalidate all full L2 books belonging to a disconnected or overflowed `(origin, stream_id)`
    /// connection, promoting the freshest surviving alternate socket book if one exists or retiring
    /// the listing's full book until a fresh snapshot arrives.
    pub fn retire_stream_books(&mut self, origin: &str, stream_id: u64) -> usize {
        // The stream-close envelope precedes advance() on the normal fold.
        self.keeper_reports.retire(origin,stream_id,self.cut);
        self.top_quotes.retain(|(o,_),q| o != origin || q.stream_id != stream_id);
        let start = (origin.to_owned(), stream_id, (vec![], vec![]));
        let affected: Vec<_> = self
            .socket_books
            .range(start..)
            .take_while(|(o, s, _)| o == origin && *s == stream_id)
            .map(|(o, _, k)| (o.clone(), k.clone()))
            .collect();
        let removed = affected.len();
        for key in affected {
            self.drop_socket_book(key, stream_id, false);
        }
        removed
    }

    fn publish_book(&mut self, key: BookKey, book: Book) {
        let sid = book.stream_id;
        if let Some(old) = self.full_books.insert(key, book) {
            if old.stream_id != sid {
                self.alternate_books.insert(
                    (
                        old.origin.clone(),
                        scoped_key(old.listing.id()),
                        old.stream_id,
                    ),
                    old,
                );
            }
        }
    }

    fn drop_socket_book(&mut self, key: BookKey, sid: u64, underflow: bool) {
        self.socket_books
            .remove(&(key.0.clone(), sid, key.1.clone()));
        if !self
            .full_books
            .get(&key)
            .is_some_and(|b| b.stream_id == sid)
        {
            self.alternate_books.remove(&(key.0, key.1, sid));
            return;
        }
        self.full_books.remove(&key);
        let epoch = self.epoch_of(&key.0);
        let start = (key.0.clone(), key.1.clone(), 0);
        let end = (key.0.clone(), key.1.clone(), u64::MAX);
        // Preserve existing equal-cut precedence: largest stream on a bad
        // batch, smallest on disconnect. Never search unrelated listings.
        let next = self
            .alternate_books
            .range(start..=end)
            .filter(|(_, b)| b.epoch == epoch)
            .max_by_key(|(_, b)| (b.cut, if underflow { b.stream_id } else { !b.stream_id }))
            .map(|(k, _)| k.clone());
        if let Some(k) = next {
            let book = self
                .alternate_books
                .remove(&k)
                .expect("selected alternate book");
            self.full_books.insert(key, book);
        }
    }

    /// Retire all ephemeral session-scoped market state (full L2 socket books, top-of-book quotes,
    /// and open RFQs) when a new capture process begins (`Record::Began`), because every transport
    /// socket from the prior process is dead until fresh post-restart snapshots arrive. Permanent
    /// world and account state (listings, governing documents, venue terms, accounts, postings,
    /// positions, reserves, determinations, and settlements) is strictly preserved.
    pub fn retire_all_session_books(&mut self) -> usize {
        self.session_start = self.cut;
        self.decision_receipt = None;
        self.account_terms
            .retain(|(_, _, (scope, _)), _| scope != b"capital_environment");
        let removed = self.full_books.len();
        self.socket_books.clear();
        self.alternate_books.clear();
        self.full_books.clear();
        self.top_quotes.clear();
        self.open_rfqs.clear();
        self.order_addresses.clear();
        self.keeper_reports=keeper::Reports::default();
        removed
    }

    /// Return the active declarative [`CapitalEnvironmentSpec`] published for `origin` at `at`
    /// along with its governing [`VenueTermRecord`].
    pub fn capital_environment_term(
        &self,
        origin: &str,
        at: &UtcInstant,
    ) -> Option<(&VenueTermRecord, &CapitalEnvironmentSpec)> {
        let mut active = self.venue_terms.iter().filter_map(|((o, _), rec)| {
            if o==origin && is_term_active_at(rec,at) {
                if let VenueTermRule::CapitalEnvironment(spec)=&rec.rule {return Some((rec,spec));}
            }
            None
        });
        let only=active.next()?;
        active.next().is_none().then_some(only)
    }

    /// Return the active declarative [`FeedManifestSpec`] published for `origin` at `at`.
    pub fn feed_manifest(&self, origin: &str, at: &UtcInstant) -> Option<&FeedManifestSpec> {
        for ((term_origin, _), rec) in &self.venue_terms {
            if term_origin != origin || !is_term_active_at(rec, at) {
                continue;
            }
            if let VenueTermRule::FeedManifest(spec) = &rec.rule {
                return Some(spec);
            }
        }
        None
    }

    /// Resolve whether `listing` on `origin` at `at` is explicitly governed by a provenance-cited
    /// [`SharedBookMirrorRule`] linking it to a canonical shared-liquidity matching book.
    ///
    /// Returns `None` whenever no `SharedBookMirrorRule` explicitly covers `(origin, listing)` —
    /// complementary payoff structure (`A + B = F`) alone NEVER authorizes book deduplication.
    pub fn shared_book_mirror(
        &self,
        origin: &str,
        listing: &Agreement,
        at: &UtcInstant,
    ) -> Option<(Agreement, Q)> {
        let binding = match self.shared_book_mirror_binding(origin, listing, at) {
            Ok(Some(binding)) => binding,
            Ok(None) | Err(_) => return None,
        };
        let VenueTermRule::SharedBookMirror(rule) = binding.term.rule else {
            return None;
        };
        Some((binding.canonical_listing, rule.full_payout))
    }

    /// Select the complete source-cited inverse-book law. Equal-priority competing records do
    /// not acquire precedence from map order, and a bare suffix rule without citations cannot
    /// create shared capacity. The returned native alternative retains its own economic terms.
    pub fn shared_book_mirror_binding(
        &self,
        origin: &str,
        listing: &Agreement,
        at: &UtcInstant,
    ) -> Result<
        Option<crate::liquidity::SharedBookMirrorBinding>,
        crate::liquidity::MirrorResolutionError,
    > {
        use crate::liquidity::{MirrorResolutionError, SharedBookMirrorBinding};
        let Ok(code) = std::str::from_utf8(listing.id().code()) else {
            return Ok(None);
        };
        let resolved_listing = self
            .listings
            .get(&scoped_key(listing.id()))
            .map(|raw| self.resolved_listing(raw));
        let ctx = build_term_context(code, resolved_listing.as_ref(), &[]);
        let mut score: Option<usize> = None;
        let mut matches: Vec<(&VenueTermRecord, String)> = Vec::new();
        for ((term_origin, _), record) in &self.venue_terms {
            if term_origin != origin || !is_term_active_at(record, at) {
                continue;
            }
            let VenueTermRule::SharedBookMirror(rule) = &record.rule else {
                continue;
            };
            let Some(canonical) = invert_canonical_code(code, rule) else {
                continue;
            };
            let Some(specificity) = scope_specificity(&record.scope, None, &ctx) else {
                continue;
            };
            match score {
                Some(previous) if specificity < previous => (),
                Some(previous) if specificity == previous => matches.push((record, canonical)),
                _ => {
                    score = Some(specificity);
                    matches.clear();
                    matches.push((record, canonical));
                }
            }
        }
        if matches.len() > 1 {
            return Err(MirrorResolutionError::ConflictingRules {
                term_ids: matches
                    .iter()
                    .map(|(record, _)| record.id.clone())
                    .collect(),
            });
        }
        let Some((record, canonical_code)) = matches.pop() else {
            return Ok(None);
        };
        let VenueTermRule::SharedBookMirror(rule) = &record.rule else {
            return Ok(None);
        };
        if rule.canonical_suffix.is_empty()
            || rule.mirror_suffix.is_empty()
            || rule.canonical_suffix == rule.mirror_suffix
            || !rule.full_payout.is_positive()
        {
            return Err(MirrorResolutionError::InvalidRule {
                term_id: record.id.clone(),
            });
        }
        if record.provenance.is_empty()
            || record.provenance.iter().any(|citation| {
                citation.version.source.id().registry().is_empty()
                    || citation.version.source.id().code().is_empty()
                    || citation.from.is_empty()
                    || citation.through.is_empty()
                    || citation.version.digest.bytes().iter().all(|byte| *byte == 0)
            })
        {
            return Err(MirrorResolutionError::MissingProvenance {
                term_id: record.id.clone(),
            });
        }
        let mut records = self.venue_term_records(origin, &record.id).to_vec();
        for citation in &record.provenance {
            // The declaration names the archived publisher document, not just any object with
            // the same bytes. A citation string alone never establishes shared capacity.
            // For binary artifacts this binds the actual publisher bytes to the declared law;
            // proving the natural-language interpretation is a separate compiler obligation.
            let Some(lineage) = self.source_lineage(&citation.version.source) else {
                return Err(MirrorResolutionError::MissingRetainedSource {
                    term_id: record.id.clone(),
                    doc_key: citation.document_label().into_owned(),
                });
            };
            if lineage.has_conflict() {
                return Err(MirrorResolutionError::ConflictingSource {
                    term_id: record.id.clone(),
                    doc_key: citation.document_label().into_owned(),
                });
            }
            let Some(revision) = lineage.active() else {
                return Err(MirrorResolutionError::MissingRetainedSource {
                    term_id: record.id.clone(),
                    doc_key: citation.document_label().into_owned(),
                });
            };
            if revision.version != citation.version {
                return Err(MirrorResolutionError::SupersededSource {
                    term_id: record.id.clone(),
                    doc_key: citation.document_label().into_owned(),
                });
            }
            if revision.body.is_none() {
                return Err(MirrorResolutionError::MissingRetainedSource {
                    term_id: record.id.clone(),
                    doc_key: citation.document_label().into_owned(),
                });
            }
            push_unique_record(&mut records, revision.record.clone());
        }
        Ok(Some(SharedBookMirrorBinding {
            canonical_listing: Agreement::of(Scoped::of(
                listing.id().registry(),
                canonical_code.as_bytes(),
            )),
            term: record.clone(),
            records,
        }))
    }

    /// Map a native resting quote `(origin, listing, side, price)` onto its canonical executable
    /// [`SharedResourceKey`] $\rho(q)$ (`LiquidityRepresentation.lean`).
    ///
    /// - When a provenance-cited [`SharedBookMirrorRule`] governs `(origin, listing)` at `at`,
    ///   mirrored quotes (`*_NO` `Buy` @ `p` and `*_YES` `Sell` @ `F - p`, or `*_NO` `Sell` @ `p`
    ///   and `*_YES` `Buy` @ `F - p`) map to the identical [`SharedResourceKey`] so downstream
    ///   solvers enforce ONE shared capacity bound $u_r = \sum_{q:\rho(q)=r} a_q x_q \le d_r$
    ///   while retaining both native execution alternatives (`BUY NO`, `BUY YES`, etc.).
    /// - Without an active [`SharedBookMirrorRule`], every native listing maps to its own distinct
    ///   resource (complementary payoffs alone NEVER authorize sharing capacity).
    pub fn shared_liquidity_resource(
        &self,
        origin: &str,
        listing: &Agreement,
        side: Side,
        price: &Q,
        at: &UtcInstant,
    ) -> SharedResourceKey {
        match self.shared_book_mirror(origin, listing, at) {
            Some((canonical_listing, full_payout)) => {
                let canonical_side = match side {
                    Side::Buy => Side::Sell,
                    Side::Sell => Side::Buy,
                };
                SharedResourceKey {
                    origin: origin.to_owned(),
                    canonical_listing,
                    canonical_side,
                    canonical_price: full_payout.sub(price),
                }
            }
            None => SharedResourceKey {
                origin: origin.to_owned(),
                canonical_listing: listing.clone(),
                canonical_side: side,
                canonical_price: price.clone(),
            },
        }
    }

    /// Derived index of the same keeper attestations used by native-position conservation.
    pub fn positions(&self) -> BTreeMap<PositionKey, &PositionRecord> {
        self.account_positions
            .iter()
            .flat_map(|((origin, account), ledger)| {
                ledger
                    .positions
                    .iter()
                    .filter_map(move |(listing, position)| {
                        position.attestation.as_ref().map(|record| {
                            ((origin.clone(), account.clone(), listing.clone()), record)
                        })
                    })
            })
            .collect()
    }

    /// Active open RFQs keyed by `(origin, rfq_id)`.
    pub fn open_rfqs(&self) -> &BTreeMap<(String, String), RfqRecord> {
        &self.open_rfqs
    }

    /// Return the primary allowlisted order submission `(method, path)` for `origin` at `at`.
    pub fn primary_submit_endpoint(&self, origin: &str, at: &UtcInstant) -> Option<(&str, &str)> {
        let cfg = self.order_endpoint_config(origin, at)?;
        for rule in &cfg.endpoints {
            if !rule.is_cancel {
                return Some((rule.method.as_str(), rule.path.as_str()));
            }
        }
        None
    }

    /// Check whether `(method, target)` is allowlisted as a submit or cancel endpoint under
    /// `origin`'s active `OrderEndpoints` terms at `at`.
    pub fn check_order_endpoint(
        &self,
        origin: &str,
        method: &str,
        target: &str,
        at: &UtcInstant,
    ) -> EndpointDecision {
        for ((term_origin, _), rec) in &self.venue_terms {
            if term_origin != origin || !is_term_active_at(rec, at) {
                continue;
            }
            if let VenueTermRule::OrderEndpoints(cfg) = &rec.rule {
                for rule in &cfg.endpoints {
                    if rule.method == method && endpoint_rule_matches(rule, target) {
                        return if rule.is_cancel {
                            EndpointDecision::AllowedCancel
                        } else {
                            EndpointDecision::AllowedSubmit
                        };
                    }
                }
            }
        }
        EndpointDecision::Denied
    }

    /// Resolve the active rebate program (if any) for `(origin, role, extra_tags)` at `at`.
    pub fn resolve_active_rebate(
        &self,
        origin: &str,
        role: TermRole,
        extra_tags: &[(String, String)],
        at: &UtcInstant,
    ) -> Result<Option<(String, RebateSpec)>, &'static str> {
        let ctx = build_term_context("", None, extra_tags);
        let mut best: Option<(usize, String, RebateSpec)> = None;
        let mut tied = false;
        for ((term_origin, _), rec) in &self.venue_terms {
            if term_origin != origin || !is_term_active_at(rec, at) {
                continue;
            }
            let VenueTermRule::Rebate(ref spec) = rec.rule else {
                continue;
            };
            let Some(score) = scope_specificity(&rec.scope, Some(role), &ctx) else {
                continue;
            };
            match &best {
                None => {
                    best = Some((score, rec.id.clone(), spec.clone()));
                    tied = false;
                }
                Some((cur, _, _)) => match score.cmp(cur) {
                    std::cmp::Ordering::Greater => {
                        best = Some((score, rec.id.clone(), spec.clone()));
                        tied = false;
                    }
                    std::cmp::Ordering::Equal => tied = true,
                    std::cmp::Ordering::Less => {}
                },
            }
        }
        if tied {
            return Err("ambiguous_venue_terms");
        }
        Ok(best.map(|(_, id, spec)| (id, spec)))
    }

    /// Resolve every venue-published economic, fee, rebate, rounding, balance-precision, lot,
    /// tick, and contract-spec term for `(origin, account, listing_code)` at `at` purely from
    /// `View` (combining live listing/account payload parameters with active document terms).
    ///
    /// Zero venue-specific branches and zero silent fallback defaults: missing listing terms,
    /// missing venue terms, or ambiguous equally-specific active terms all fail closed.
    pub fn resolve_venue_terms(
        &self,
        origin: &str,
        account: &str,
        listing_code: &str,
        listing_override: Option<&Listing>,
        extra_tags: &[(String, String)],
        at: &UtcInstant,
    ) -> Result<ResolvedVenueTerms, &'static str> {
        let owned_listing = if listing_override.is_none() {
            self.resolved_listing_by_code(origin, listing_code)
        } else {
            None
        };
        let Some(listing) = listing_override.or(owned_listing.as_ref()) else {
            return Err("missing_listing_terms");
        };
        // Order tags cannot change a product schedule.
        let mut ctx = build_term_context(listing_code, Some(listing), &[]);
        let schedules = self.product_schedules(listing, &ctx, at);
        ctx.extend(extra_tags.iter().cloned());

        let find_scalar = |code: &[u8]| -> Option<Q> {
            for p in &listing.params {
                if p.quantity.id().code() == code {
                    if let ParamValue::Scalar { value } = &p.value {
                        return Some(value.clone());
                    }
                }
            }
            None
        };
        let to_pos_q = |q: Q| -> Option<PosQ> {
            match q {
                Q::Of {
                    sign: Sign::Pos,
                    size,
                } => Some(size),
                Q::Zero
                | Q::Of {
                    sign: Sign::Neg, ..
                } => None,
            }
        };

        // A precision rule for one cash asset does not declare this listing's denomination.
        // Retain the exact scoped asset and reject missing or competing native declarations;
        // no venue, account balance or most common currency can fill this semantic coordinate.
        let mut quote_asset = None;
        for parameter in &listing.params {
            if parameter.quantity.id().code() != b"quote_currency" {
                continue;
            }
            let ParamValue::Asset { asset } = &parameter.value else {
                return Err("invalid_native_denomination");
            };
            if quote_asset.is_some_and(|previous| previous != asset) {
                return Err("ambiguous_native_denomination");
            }
            quote_asset = Some(asset);
        }
        let quote_asset_code = quote_asset
            .ok_or("missing_native_denomination")?
            .id()
            .code();

        let Some((contract, spec)) = self.select_contract(listing, &ctx, at)? else {
            return Err("missing_venue_terms");
        };
        if contract.origin != origin {
            return Err("foreign_contract_spec");
        }
        let c_id = contract.id.clone();
        let c_spec = spec.clone();
        let mut order_fold: Option<(usize, String, OrderFeeFoldSpec)> = None;
        let mut fold_tied = false;
        let mut balance_prec: Option<(usize, String, PosQ)> = None;
        let mut bal_tied = false;
        let mut venue_least_fill: Option<(usize, String, PosQ)> = None;
        let mut lf_tied = false;
        let mut venue_price_tick: Option<(usize, String, PosQ)> = None;
        let mut pt_tied = false;
        let mut taker_formula: Option<(usize, String, FeeFormulaSpec)> = None;
        let mut taker_tied = false;
        let mut maker_formula: Option<(usize, String, FeeFormulaSpec)> = None;
        let mut maker_tied = false;
        let mut taker_rebate: Option<(usize, String, RebateSpec)> = None;
        let mut rebate_tied = false;

        for ((term_origin, _), rec) in &self.venue_terms {
            if term_origin != origin || !is_term_active_at(rec, at) {
                continue;
            }
            match &rec.rule {
                VenueTermRule::ContractSpec(_) | VenueTermRule::TradingClose { .. } => {}
                VenueTermRule::OrderFeeFold(fold) => {
                    if let Some(score) = scope_specificity(&rec.scope, None, &ctx) {
                        match &order_fold {
                            None => {
                                order_fold = Some((score, rec.id.clone(), fold.clone()));
                                fold_tied = false;
                            }
                            Some((cur, _, _)) => match score.cmp(cur) {
                                std::cmp::Ordering::Greater => {
                                    order_fold = Some((score, rec.id.clone(), fold.clone()));
                                    fold_tied = false;
                                }
                                std::cmp::Ordering::Equal => fold_tied = true,
                                std::cmp::Ordering::Less => {}
                            },
                        }
                    }
                }
                VenueTermRule::BalancePrecision { asset, quantum } => {
                    if asset.as_bytes() == quote_asset_code {
                        if let Some(score) = scope_specificity(&rec.scope, None, &ctx) {
                            match &balance_prec {
                                None => {
                                    balance_prec = Some((score, rec.id.clone(), quantum.clone()));
                                    bal_tied = false;
                                }
                                Some((cur, _, _)) => match score.cmp(cur) {
                                    std::cmp::Ordering::Greater => {
                                        balance_prec =
                                            Some((score, rec.id.clone(), quantum.clone()));
                                        bal_tied = false;
                                    }
                                    std::cmp::Ordering::Equal => bal_tied = true,
                                    std::cmp::Ordering::Less => {}
                                },
                            }
                        }
                    }
                }
                VenueTermRule::LeastFill { quantum } => {
                    if let Some(score) = scope_specificity(&rec.scope, None, &ctx) {
                        match &venue_least_fill {
                            None => {
                                venue_least_fill = Some((score, rec.id.clone(), quantum.clone()));
                                lf_tied = false;
                            }
                            Some((cur, _, _)) => match score.cmp(cur) {
                                std::cmp::Ordering::Greater => {
                                    venue_least_fill =
                                        Some((score, rec.id.clone(), quantum.clone()));
                                    lf_tied = false;
                                }
                                std::cmp::Ordering::Equal => lf_tied = true,
                                std::cmp::Ordering::Less => {}
                            },
                        }
                    }
                }
                VenueTermRule::PriceTick { quantum } => {
                    if let Some(score) = scope_specificity(&rec.scope, None, &ctx) {
                        match &venue_price_tick {
                            None => {
                                venue_price_tick = Some((score, rec.id.clone(), quantum.clone()));
                                pt_tied = false;
                            }
                            Some((cur, _, _)) => match score.cmp(cur) {
                                std::cmp::Ordering::Greater => {
                                    venue_price_tick =
                                        Some((score, rec.id.clone(), quantum.clone()));
                                    pt_tied = false;
                                }
                                std::cmp::Ordering::Equal => pt_tied = true,
                                std::cmp::Ordering::Less => {}
                            },
                        }
                    }
                }
                VenueTermRule::FeeFormula(formula) => {
                    if let Some(score) = scope_specificity(&rec.scope, Some(TermRole::Taker), &ctx)
                    {
                        match &taker_formula {
                            None => {
                                taker_formula = Some((score, rec.id.clone(), formula.clone()));
                                taker_tied = false;
                            }
                            Some((cur, _, _)) => match score.cmp(cur) {
                                std::cmp::Ordering::Greater => {
                                    taker_formula = Some((score, rec.id.clone(), formula.clone()));
                                    taker_tied = false;
                                }
                                std::cmp::Ordering::Equal => taker_tied = true,
                                std::cmp::Ordering::Less => {}
                            },
                        }
                    }
                    if let Some(score) = scope_specificity(&rec.scope, Some(TermRole::Maker), &ctx)
                    {
                        match &maker_formula {
                            None => {
                                maker_formula = Some((score, rec.id.clone(), formula.clone()));
                                maker_tied = false;
                            }
                            Some((cur, _, _)) => match score.cmp(cur) {
                                std::cmp::Ordering::Greater => {
                                    maker_formula = Some((score, rec.id.clone(), formula.clone()));
                                    maker_tied = false;
                                }
                                std::cmp::Ordering::Equal => maker_tied = true,
                                std::cmp::Ordering::Less => {}
                            },
                        }
                    }
                }
                VenueTermRule::Rebate(spec) => {
                    if let Some(score) = scope_specificity(&rec.scope, Some(TermRole::Taker), &ctx)
                    {
                        match &taker_rebate {
                            None => {
                                taker_rebate = Some((score, rec.id.clone(), spec.clone()));
                                rebate_tied = false;
                            }
                            Some((cur, _, _)) => match score.cmp(cur) {
                                std::cmp::Ordering::Greater => {
                                    taker_rebate = Some((score, rec.id.clone(), spec.clone()));
                                    rebate_tied = false;
                                }
                                std::cmp::Ordering::Equal => rebate_tied = true,
                                std::cmp::Ordering::Less => {}
                            },
                        }
                    }
                }
                VenueTermRule::OrderEndpoints(_)
                | VenueTermRule::RateQuota(_)
                | VenueTermRule::SharedBookMirror(_)
                | VenueTermRule::CashHistoryStreams(_)
                | VenueTermRule::FeedManifest(_)
                | VenueTermRule::PostingFormula(_)
                | VenueTermRule::CapitalEnvironment(_) => {}
            }
        }

        if fold_tied
            || bal_tied
            || lf_tied
            || pt_tied
            || taker_tied
            || rebate_tied
        {
            return Err("ambiguous_venue_terms");
        }

        let Some((_, f_id, fold_spec)) = order_fold else {
            return Err("missing_venue_terms");
        };
        let mut term_ids_used = vec![c_id, f_id];
        // Pin each independent schedule through reservation and WAL revalidation.
        term_ids_used.extend(schedules.into_iter().map(|term| term.id.clone()));
        let balance_grid = match balance_prec {
            Some((_, id, grid)) => {
                term_ids_used.push(id);
                grid
            }
            None => {
                // Product quote increments bound the cash reserved for a
                // delivery order. Fees retain their independent posting grid.
                let field = spec
                    .exchange
                    .as_ref()
                    .and_then(|exchange| exchange.quote_increment.as_ref())
                    .ok_or("missing_venue_terms")?;
                find_scalar(field.as_bytes())
                    .and_then(to_pos_q)
                    .ok_or("invalid_listing_quote_increment")?
            }
        };
        let Some((_, tf_id, t_formula)) = taker_formula else {
            return Err("missing_venue_terms");
        };

        let mut fee_term_roles = BTreeMap::from([(tf_id.clone(), TermRole::Taker)]);
        term_ids_used.push(tf_id);

        let price_tick = match find_scalar(b"price_tick") {
            Some(q) => to_pos_q(q).ok_or("invalid_listing_price_tick")?,
            None => match venue_price_tick {
                Some((_, pt_id, q)) => {
                    term_ids_used.push(pt_id);
                    q
                }
                None => return Err("missing_listing_terms"),
            },
        };
        // The venue's price bands, each stated as the listing's "price range start", "price range
        // end" and "price range step" parameters at one index.
        let mut price_bands = Vec::new();
        for index in 0usize.. {
            let at = |name: &str| find_scalar(format!("{name}[{index}]").as_bytes());
            match (at("price range start"), at("price range end"), at("price range step")) {
                (Some(start), Some(end), Some(step)) => {
                    let step = to_pos_q(step).ok_or("invalid_listing_price_band")?;
                    price_bands.push(crate::terms::PriceBand { start, end, step });
                }
                (None, None, None) => break,
                (Some(_) | None, Some(_) | None, Some(_) | None) => {
                    return Err("incomplete_listing_price_band")
                }
            }
        }
        let least_fill = match find_scalar(b"least_fill") {
            Some(q) => to_pos_q(q).ok_or("invalid_listing_least_fill")?,
            None => match venue_least_fill {
                Some((_, lf_id, q)) => {
                    term_ids_used.push(lf_id);
                    q
                }
                None => return Err("missing_listing_terms"),
            },
        };
        if c_spec.measured.is_some() || c_spec.exchange.is_some() {
            self.check_contract_listing(listing)?;
        }
        let measured = c_spec.award(listing)?;
        let stated = find_scalar(b"full_payout")
            .or_else(|| find_scalar(b"notional value"))
            .or_else(|| find_scalar(b"payout_scale"));
        if stated.is_some() && measured.as_ref().is_some_and(|m| m.upper != stated) {
            return Err("conflicting_measurement_cap");
        }
        if stated.as_ref().is_some_and(|q| !q.is_positive()) {
            return Err("invalid_listing_full_payout");
        }
        let full_payout = stated.or(c_spec.full_payout).or_else(|| measured.as_ref()?.upper.clone());
        if full_payout.as_ref().is_some_and(|q| !q.is_positive()) {
            return Err("invalid_venue_full_payout");
        }
        if full_payout.is_none() && measured.is_none() && c_spec.exchange.is_none() {
            return Err("missing_listing_terms");
        }
        let contract_size = match find_scalar(b"contract_size") {
            Some(cs) if cs.is_positive() => cs,
            Some(_) => return Err("invalid_listing_contract_size"),
            None => {
                if c_spec.is_binary {
                    Q::one()
                } else {
                    match c_spec.contract_size {
                        Some(cs) if cs.is_positive() => cs,
                        Some(_) => return Err("invalid_venue_contract_size"),
                        None => return Err("missing_listing_terms"),
                    }
                }
            }
        };

        let account_scope = Agreement::of(Scoped::of(b"account", b"terms"));
        let resolve_rate = |src: &RateSource| -> Result<Q, &'static str> {
            match src {
                RateSource::Const(q) => Ok(q.clone()),
                RateSource::ListingParam(name) => {
                    find_scalar(name.as_bytes()).ok_or("missing_listing_terms")
                }
                RateSource::ListingParamScaled { param, factor } => {
                    let mult = find_scalar(param.as_bytes()).ok_or("missing_listing_terms")?;
                    Ok(mult.mul(factor))
                }
                RateSource::AccountParam(name) => {
                    if account.is_empty() {
                        return Err("missing_account_fee_tier");
                    }
                    self.account_term_scalar(origin, account, &account_scope, name.as_bytes())
                        .ok_or("missing_account_fee_tier")
                }
            }
        };

        let active_rebate = match taker_rebate {
            Some((_, r_id, spec)) => {
                fee_term_roles.insert(r_id.clone(), TermRole::Taker);
                term_ids_used.push(r_id);
                Some(spec)
            }
            None => None,
        };
        let inst_taker = instantiate_fee_schedule(
            &t_formula,
            &fold_spec,
            &balance_grid,
            active_rebate.as_ref(),
            &resolve_rate,
        )?;
        let (taker_fee, taker_rate, taker_trade_rounding, flat_ticket_fee) = (
            inst_taker.schedule,
            inst_taker.rate,
            inst_taker.trade_rounding,
            inst_taker.order_slack,
        );

        let maker = match maker_formula {
            Some(_) if maker_tied => Err("ambiguous_venue_terms"),
            Some((_, mf_id, m_formula)) => {
                fee_term_roles.insert(mf_id.clone(), TermRole::Maker);
                term_ids_used.push(mf_id);
                instantiate_fee_schedule(
                    &m_formula,
                    &fold_spec,
                    &balance_grid,
                    None,
                    &resolve_rate,
                )
            }
            None => Err("missing_maker_fee_term"),
        };
        let (maker_fee, maker_rate, maker_trade_rounding, maker_error) = match maker {
            Ok(fee) => (Some(fee.schedule), Some(fee.rate), fee.trade_rounding, None),
            Err(error) => (None, None, None, Some(error)),
        };

        Ok(ResolvedVenueTerms {
            origin: origin.to_owned(),
            is_binary: c_spec.is_binary,
            short_unbounded: c_spec.short_unbounded,
            admits_sell: c_spec.admits_sell,
            full_payout,
            measured,
            conditions: crate::terms::OrderConditions::read(listing, &contract_size)?,
            contract_size,
            least_fill,
            price_tick,
            price_bands,
            balance_grid,
            taker_fee,
            maker_fee,
            maker_error,
            order_fold: fold_spec,
            taker_rebate: active_rebate,
            flat_ticket_fee,
            taker_rate,
            maker_rate,
            taker_trade_rounding,
            maker_trade_rounding,
            term_ids_used,
            fee_term_roles,
        })
    }

    /// Look up a listing's declared `full_payout` / `notional value` parameter if present in `View`.
    pub fn listing_full_payout(&self, origin: &str, ticker_or_code: &str) -> Option<Q> {
        let resolved = self.resolved_listing_by_code(origin, ticker_or_code)?;
        for p in &resolved.params {
            let qcode = p.quantity.id().code();
            if qcode == b"full_payout" || qcode == b"notional value" || qcode == b"payout_scale" {
                if let ParamValue::Scalar { value } = &p.value {
                    if value.is_positive() {
                        return Some(value.clone());
                    }
                }
            }
        }
        None
    }

    /// Exact risk-reducing cancel relief check on `(origin, account, asset)` delegating directly
    /// to `#![no_std]` `exact::certificate::check_cancel_relief` (requires an explicit or
    /// reserve-derived `post_cancel_encumbrance`, NEVER tautologically substituting `existing_enc`).
    pub fn check_cancel_relief(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        post_cancel_encumbrance: &Q,
    ) -> Verdict<Q> {
        let asset_key = scoped_key(asset.id());
        let mut existing_enc = Q::zero();
        for res in self.open_reserves.values() {
            if res.origin == origin
                && res.account == account
                && scoped_key(res.asset.id()) == asset_key
            {
                existing_enc = existing_enc.add(&res.worst_debit);
            }
        }
        let cash = match self
            .account(origin, account, asset)
            .and_then(|l| l.attested_available.as_ref())
        {
            Some(v) => v.clone(),
            None => Q::zero(),
        };
        check_cancel_relief(&cash, &existing_enc, post_cancel_encumbrance)
    }

    fn epoch_of(&self, origin: &str) -> u64 {
        match self.origin_epoch.get(origin) {
            Some(&e) => e,
            None => 0,
        }
    }
}

/// The fee posting of a fill on an order the desk did not send, as the venue states it: the fill
/// it is the fee of is recorded, under that order, stating the same fee. A fill not yet recorded
/// leaves it pending; two statements that disagree are a conflict.
fn stated_order_fee(ledger: &AccountLedger, inputs: &OrderFeeInputs, amount: &Q) -> Verdict<Q> {
    match ledger.fills.get(&inputs.record_id) {
        None => Verdict::Rejected {
            reason: RejectReason::IncompleteHistory,
        },
        Some(fill) if fill.order_id != inputs.order_id || fill.fee.neg() != *amount => {
            Verdict::Rejected {
                reason: RejectReason::AccountConflict,
            }
        }
        Some(_) => Verdict::Established {
            checked: amount.clone(),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn retained_source_requires_original_bytes_despite_blob_storage_flag() {
        let bytes = include_bytes!(
            "../../../rows/evidence/sources/0e75e196d592706afed916e99ec78846c6660d53836c25de38c94c89866f0a0a.pdf"
        );
        let source = Source::of(Scoped::of(
            b"governing-document",
            b"forecastex_rulebook_pdf",
        ));
        let digest = crate::source::sha256_digest(bytes);
        let length = u64::try_from(bytes.len()).expect("retained publisher document length");
        let mut corrupt = bytes.to_vec();
        corrupt[0] ^= 1;
        for (body, declared_length, established) in [
            (Some(bytes.to_vec()), length, true),
            (None, length, false),
            (Some(corrupt), length, false),
            (Some(bytes.to_vec()), length + 1, false),
        ] {
            let mut view = View::new();
            view.apply(
                0,
                Stamp {
                    wall_ns: 1,
                    monotonic_ns: 1,
                },
                &Event::SourceServed {
                    source: source.clone(),
                    digest: digest.clone(),
                    version_tag: None,
                    published_at: None,
                    effective_at: None,
                    supersedes: None,
                    content_type: Some("application/pdf".to_owned()),
                    body,
                    body_len: Some(declared_length),
                    body_stored: true,
                },
            );
            let SourceResolution::Active { has_body, .. } = view.source_resolution(&source) else {
                panic!("the recorded source header remains available");
            };
            assert_eq!(has_body, established);
            let revision = view.source_lineage(&source).expect("source identity");
            let revision = revision.active().expect("recorded revision");
            assert!(revision.body_stored, "physical storage remains diagnostic");
            if let Some(document) = &revision.body {
                assert_eq!(document.bytes(), bytes.as_slice());
                assert!(document.version().digest == digest);
            }
        }
    }
    use exact::name::Scoped;
    use exact::num::{PosMag, PosQ, Sign};
    use exact::schema::Digest;
    use exact::unit::{Denominator, Dimension};

    fn stamp(ns: u64) -> Stamp {
        Stamp {
            wall_ns: ns,
            monotonic_ns: ns,
        }
    }

    fn usd() -> Asset {
        Asset::of(Scoped::of(b"asset", b"USD"))
    }

    // These existing reserve controls do not supply inception/term evidence. Keep their exact
    // buying-power arithmetic assertion while also verifying they cannot enter live admission.
    fn funding_capacity(
        view: &View,
        origin: &str,
        account: &str,
        asset: &Asset,
        debit: &Q,
    ) -> Funded {
        assert!(matches!(
            view.check_funded(origin, account, asset, debit),
            Funded::Invalid {
                reason: FundingInvalid::ConservationRefused
            }
        ));
        let available = view
            .account(origin, account, asset)
            .and_then(|l| l.attested_available.clone());
        let attested = match available {
            Some(value) => Opt::Some { value },
            None => Opt::None,
        };
        let reserves: Vec<_> = view
            .open_reserves()
            .values()
            .filter(|r| r.origin == origin && r.account == account && r.asset == *asset)
            .map(|r| Opt::Some {
                value: r.worst_debit.clone(),
            })
            .collect();
        funded(
            &attested,
            &reserves,
            &Opt::Some {
                value: debit.clone(),
            },
        )
    }

    fn mkt(code: &str) -> Agreement {
        Agreement::of(Scoped::of(b"kalshi market", code.as_bytes()))
    }

    fn ratio(n: u64, d: u64) -> Q {
        Q::from_u64_ratio(Sign::Pos, n, PosMag::from_u64(d).expect("nonzero"))
    }

    fn usd_unit() -> UnitSpec {
        UnitSpec::of(
            Dimension::Asset { asset: usd() },
            Denominator::One,
            PosQ::one(),
        )
    }

    #[test]
    fn windowed_reconciliation_refuses_unestablished_opening() {
        let mut view = View::new();
        view.apply(
            0,
            stamp(1),
            &Event::BalanceAttested {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                total_cash: Some(Q::from_u64(20)),
                available: Some(Q::from_u64(20)),
                hold: Some(Q::zero()),
                net_liquidation: None,
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        );
        view.apply(
            1,
            stamp(2),
            &Event::CashPosting {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                posting_id: "p1".to_owned(),
                amount: Q::from_u64(5).neg(),
                kind: "fill".to_owned(),
                effective_at: None,
                order: None,
            },
        );
        let ledger = view.account("kalshi", "a", &usd()).expect("ledger");
        assert!(matches!(
            ledger.reconcile(),
            CashCheck::Unestablished { .. }
        ));

        let req = vec![
            "rest/fills".to_owned(),
            "rest/settlements".to_owned(),
            "rest/deposits".to_owned(),
        ];
        // Completing only ONE of three required balance-affecting streams MUST stay Unestablished!
        view.apply(
            2,
            stamp(3),
            &Event::HistoryWindow {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                stream: "rest/fills".to_owned(),
                required_streams: req.clone(),
                window: ReconciliationWindow::FromWitnessedOpening {
                    opening: Q::from_u64(25),
                    effective_from: None,
                },
            },
        );
        assert!(matches!(
            view.account("kalshi", "a", &usd())
                .expect("ledger")
                .reconcile(),
            CashCheck::Unestablished { .. }
        ));
        for stream in ["rest/settlements", "rest/deposits"] {
            view.apply(
                3,
                stamp(4),
                &Event::HistoryWindow {
                    origin: "kalshi".to_owned(),
                    account: "a".to_owned(),
                    asset: usd(),
                    stream: stream.to_owned(),
                    required_streams: req.clone(),
                    window: ReconciliationWindow::FromWitnessedOpening {
                        opening: Q::from_u64(25),
                        effective_from: None,
                    },
                },
            );
        }
        let ledger = view.account("kalshi", "a", &usd()).expect("ledger");
        assert!(
            ledger.reconcile()
                == CashCheck::Reconciled {
                    balance: Q::from_u64(20),
                    postings: 1,
                }
        );
    }

    #[test]
    fn published_socket_moves_once_and_carries_its_own_lineage() {
        let mut view = View::new();
        let m = mkt("X");
        let level = |n| BookLevel {
            price: Q::from_u64(42),
            qty: Q::from_u64(n),
        };
        let snap = |stream_id, n| Event::BookSnapshot {
            origin: "feed".into(),
            stream_id,
            listing: m.clone(),
            extent: BookExtent::Full,
            bids: vec![level(9), level(n), level(0)],
            asks: vec![],
            sequence: Some(10),
        };
        let add = |qty| LevelUpdate {
            side: Side::Buy,
            price: Q::from_u64(42),
            qty,
            op: LevelOp::AddDelta,
        };
        let change = |stream_id, seq, updates| Event::BookUpdates {
            origin: "feed".into(),
            stream_id,
            listing: m.clone(),
            updates,
            sequence: Some(seq),
        };
        view.apply(1, stamp(1), &snap(0, 1));
        view.apply(2, stamp(2), &snap(u64::MAX, 3));
        view.apply(3, stamp(3), &change(0, 11, vec![add(Q::one())]));
        // A duplicate sequence from the alternate cannot promote it.
        view.apply(4, stamp(4), &change(u64::MAX, 10, vec![add(Q::one())]));
        let active = view.book("feed", &m).unwrap();
        assert!(active.stream_id == 0 && active.bids == [level(2)]);
        assert_eq!(view.alternate_books.len(), 1);
        for (seq, cut) in [(12, 3), (13, 1), (14, 5), (15, 5)] {
            view.apply(cut, stamp(seq), &change(0, seq, vec![add(Q::one())]));
        }
        let active = view.book("feed", &m).unwrap();
        assert!(active.bids == [level(6)] && active.records == [1, 3, 5].map(Mag::from_u64));
        // First change succeeds; second disqualifies the whole batch/socket.
        view.apply(
            6,
            stamp(16),
            &change(0, 16, vec![add(Q::one()), add(Q::from_u64(8).neg())]),
        );
        let restored = view.book("feed", &m).unwrap();
        assert!(
            restored.stream_id == u64::MAX
                && restored.records == [Mag::from_u64(2)]
                && restored.bids == [level(3)]
        );
        assert_eq!(view.retire_stream_books("feed", 0), 0);
        view.apply(7, stamp(17), &snap(0, 2));
        assert_eq!(view.retire_stream_books("feed", 0), 1);
        assert!(view.book("feed", &m).unwrap().bids == [level(3)]);
        assert_eq!(view.retire_stream_books("feed", u64::MAX), 1);
        assert!(
            view.socket_books.is_empty()
                && view.full_books.is_empty()
                && view.alternate_books.is_empty()
        );
    }

    #[test]
    fn full_books_and_top_quotes_are_orthogonal_and_atomic_batches_work() {
        let mut view = View::new();
        let m = mkt("BTC-USD");
        // Full L2 snapshot on stream 1, seq 10
        view.apply(
            0,
            stamp(1),
            &Event::BookSnapshot {
                origin: "coinbase".to_owned(),
                stream_id: 1,
                listing: m.clone(),
                extent: BookExtent::Full,
                bids: vec![
                    BookLevel {
                        price: Q::from_u64(99),
                        qty: Q::from_u64(5),
                    },
                    BookLevel {
                        price: Q::from_u64(100),
                        qty: Q::from_u64(2),
                    },
                ],
                asks: vec![BookLevel {
                    price: Q::from_u64(101),
                    qty: Q::from_u64(3),
                }],
                sequence: Some(10),
            },
        );
        // Best bid sorted first (100 > 99)
        let b = view.book("coinbase", &m).expect("full book");
        assert!(b.bids[0].price == Q::from_u64(100));

        // Top-of-book ticker does NOT wipe full L2 book
        view.apply(
            1,
            stamp(2),
            &Event::BookSnapshot {
                origin: "coinbase".to_owned(),
                stream_id: 2,
                listing: m.clone(),
                extent: BookExtent::Top,
                bids: vec![BookLevel {
                    price: Q::from_u64(100),
                    qty: Q::one(),
                }],
                asks: vec![],
                sequence: Some(11),
            },
        );
        assert_eq!(
            view.book("coinbase", &m).expect("full intact").bids.len(),
            2
        );
        assert_eq!(view.top_quote("coinbase", &m).expect("top").bids.len(), 1);

        // Multi-update Coinbase SetLevel batch sharing seq 12: deletes 100 (qty=0), sets 98=4
        view.apply(
            2,
            stamp(3),
            &Event::BookUpdates {
                origin: "coinbase".to_owned(),
                stream_id: 1,
                listing: m.clone(),
                updates: vec![
                    LevelUpdate {
                        side: Side::Buy,
                        price: Q::from_u64(100),
                        qty: Q::zero(),
                        op: LevelOp::SetLevel,
                    },
                    LevelUpdate {
                        side: Side::Buy,
                        price: Q::from_u64(98),
                        qty: Q::from_u64(4),
                        op: LevelOp::SetLevel,
                    },
                ],
                sequence: Some(12),
            },
        );
        let b = view.book("coinbase", &m).expect("updated");
        assert_eq!(b.bids.len(), 2);
        assert!(b.bids[0].price == Q::from_u64(99));
        assert!(b.bids[1].price == Q::from_u64(98));

        // Underflow on AddDelta invalidates stream 1's book and coherently fails over to stream 2
        // if another valid socket holds a coherent snapshot, or clears full_books if none remain.
        view.apply(
            3,
            stamp(4),
            &Event::BookSnapshot {
                origin: "coinbase".to_owned(),
                stream_id: 2,
                listing: m.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: Q::from_u64(97),
                    qty: Q::from_u64(6),
                }],
                asks: vec![],
                sequence: Some(1),
            },
        );
        // Delta on stream 1 MUST NOT touch stream 2's book!
        view.apply(
            4,
            stamp(5),
            &Event::BookUpdates {
                origin: "coinbase".to_owned(),
                stream_id: 1,
                listing: m.clone(),
                updates: vec![LevelUpdate {
                    side: Side::Buy,
                    price: Q::from_u64(99),
                    qty: Q::from_u64(10).neg(),
                    op: LevelOp::AddDelta,
                }],
                sequence: Some(13),
            },
        );
        // Stream 2's coherent book remains published and untouched by stream 1's underflow
        let b2 = view.book("coinbase", &m).expect("stream 2 book survives");
        assert_eq!(b2.stream_id, 2);
        assert!(b2.bids[0].price == Q::from_u64(97));
        // Now invalidate stream 2 too -> full book cleared
        view.apply(
            5,
            stamp(6),
            &Event::BookUpdates {
                origin: "coinbase".to_owned(),
                stream_id: 2,
                listing: m.clone(),
                updates: vec![LevelUpdate {
                    side: Side::Buy,
                    price: Q::from_u64(97),
                    qty: Q::from_u64(10).neg(),
                    op: LevelOp::AddDelta,
                }],
                sequence: Some(2),
            },
        );
        assert!(view.book("coinbase", &m).is_none());
    }

    #[test]
    fn maintenance_blocks_books_while_active_and_resumes_when_cleared() {
        let mut view = View::new();
        let m = mkt("KX");
        view.apply(
            0,
            stamp(1),
            &Event::Maintenance {
                origin: "kalshi".to_owned(),
                active: true,
            },
        );
        view.apply(
            1,
            stamp(2),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                stream_id: 1,
                listing: m.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: ratio(50, 100),
                    qty: Q::one(),
                }],
                asks: vec![],
                sequence: Some(1),
            },
        );
        assert!(view.book("kalshi", &m).is_none());
        view.apply(
            2,
            stamp(3),
            &Event::Maintenance {
                origin: "kalshi".to_owned(),
                active: false,
            },
        );
        view.apply(
            3,
            stamp(4),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                stream_id: 1,
                listing: m.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: ratio(50, 100),
                    qty: Q::one(),
                }],
                asks: vec![],
                sequence: Some(2),
            },
        );
        assert!(view.book("kalshi", &m).is_some());
    }

    #[test]
    fn a_word_names_acting_origins_and_reserves_survive_wire_uncertainty_and_terminal_fills() {
        let mut view = View::new();
        view.apply(
            0,
            stamp(1),
            &Event::WordStated {
                acting: vec!["kalshi".to_owned()],
            },
        );
        // A restated word leaves the start of the mandate where it was
        view.apply(
            1,
            stamp(2),
            &Event::WordStated {
                acting: vec!["kalshi".to_owned()],
            },
        );
        let word = view.word().expect("word");
        assert_eq!(word.acting, vec!["kalshi".to_owned()]);
        assert_eq!(word.started_cut, 0);

        view.apply(
            2,
            stamp(3),
            &Event::BalanceAttested {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                total_cash: Some(Q::from_u64(60)),
                available: Some(Q::from_u64(60)),
                hold: Some(Q::zero()),
                net_liquidation: None,
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        );
        view.apply(
            3,
            stamp(4),
            &Event::OrderSubmitted {
                client_order_id: "c1".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(40),
                worst_loss: Q::from_u64(40),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        // WireUncertain does NOT release reserve
        view.apply(
            4,
            stamp(5),
            &Event::OrderDispatched {
                client_order_id: "c1".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                outcome: DispatchOutcome::WireUncertain,
            },
        );
        assert!(
            funding_capacity(&view, "kalshi", "a", &usd(), &Q::from_u64(25))
                == Funded::Short { by: Q::from_u64(5) }
        );
        // Terminal filled order preserves BOTH buying-power reserve (until fresh balance) AND
        // cumulative `--word` loss budget forever!
        view.apply(
            5,
            stamp(6),
            &Event::OrderState {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                listing: mkt("KX"),
                order_id: "o1".to_owned(),
                client_order_id: "c1".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: ratio(50, 100),
                qty: Q::from_u64(80),
                filled: Some(Q::from_u64(80)),
                terminal: true,
                status: "executed".to_owned(),
            },
        );
        // Still cannot double-spend before fresh balance
        assert!(
            funding_capacity(&view, "kalshi", "a", &usd(), &Q::from_u64(25))
                == Funded::Short { by: Q::from_u64(5) }
        );
        // A fresh balance alone does not close posting obligations or release the 40 reserve.
        view.apply(
            6,
            stamp(7),
            &Event::BalanceAttested {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                total_cash: Some(Q::from_u64(20)),
                available: Some(Q::from_u64(20)),
                hold: Some(Q::zero()),
                net_liquidation: None,
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        );
        assert!(
            funding_capacity(&view, "kalshi", "a", &usd(), &Q::from_u64(20))
                == Funded::Short {
                    by: Q::from_u64(40)
                }
        );
    }

    #[test]
    fn fifo_parent_precedence_disputed_source_and_monotone_determinations() {
        let mut view = View::new();
        let series = Agreement::of(Scoped::of(b"kalshi series", b"KXCPI"));
        let event = Agreement::of(Scoped::of(b"kalshi event", b"KXCPI-DEC"));
        let m = mkt("KXCPI-DEC-T30");
        let pdf = Source::of(Scoped::of(b"url", b"https://kalshi.com/cpi.pdf"));
        let q_rule = Quantity::of(Scoped::of(b"term", b"rule"));
        let q_pdf = Quantity::of(Scoped::of(b"quantity", b"contract_terms_url"));

        view.apply(
            0,
            stamp(1),
            &Event::AgreementTerms {
                agreement: series.clone(),
                params: vec![
                    Param {
                        quantity: q_rule.clone(),
                        value: ParamValue::Flag { value: false },
                    },
                    Param {
                        quantity: q_pdf.clone(),
                        value: ParamValue::Source {
                            source: pdf.clone(),
                        },
                    },
                ],
            },
        );
        view.apply(
            1,
            stamp(2),
            &Event::AgreementTerms {
                agreement: event.clone(),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"series")),
                        value: ParamValue::Agreement { agreement: series },
                    },
                    // Direct parent overrides grandparent `q_rule`
                    Param {
                        quantity: q_rule.clone(),
                        value: ParamValue::Flag { value: true },
                    },
                ],
            },
        );
        view.apply(
            2,
            stamp(3),
            &Event::ListingDeclared {
                listing: m.clone(),
                constituting_source: Source::of(Scoped::of(b"kalshi source", b"rb")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"event")),
                    value: ParamValue::Agreement { agreement: event },
                }],
                legs: vec![],
            },
        );
        let resolved = view.listing(&m).expect("listing");
        // Direct parent won over grandparent
        let rule_param = resolved
            .params
            .iter()
            .find(|p| p.quantity == q_rule)
            .expect("rule");
        assert!(rule_param.value == ParamValue::Flag { value: true });
        // Unfetched PDF surfaced as an identified GoverningSourceUnfetched obligation (zero
        // missing parent agreements).
        assert!(resolved.obligations.iter().any(|ob| matches!(
            ob,
            ObligationKind::GoverningSourceUnfetched { source, .. } if source == &pdf
        )));
        assert!(!resolved
            .obligations
            .iter()
            .any(|ob| matches!(ob, ObligationKind::ParentAgreementMissing { .. })));
        assert_eq!(
            view.acquisition_gap_summary().governing_sources_unfetched,
            1
        );
        assert_eq!(view.acquisition_gap_summary().parent_agreements_missing, 0);
        assert_eq!(resolved.records.len(), 3);

        // Ordered issuer amendment advances the active head (even when an older revision arrives
        // out of order later!), whereas un-ordered competing digests surface a NormativeConflict!
        let d1 = Digest::from_bytes(&[1u8; 32]).expect("d1");
        let d2 = crate::source::sha256_digest(b"amended rulebook v2");
        let d3 = crate::source::sha256_digest(b"historic v0");
        let t1 = utc_from_wall_ns(1_700_000_000_000_000_000);
        let t2 = utc_from_wall_ns(1_700_000_100_000_000_000);
        let t0 = utc_from_wall_ns(1_699_999_900_000_000_000);
        // Digest-only observation clears Unfetched but leaves GoverningBodyMissing until bytes land!
        view.apply(
            3,
            stamp(4),
            &Event::SourceServed {
                source: pdf.clone(),
                digest: d1.clone(),
                version_tag: Some("v1".to_owned()),
                published_at: Some(t1.clone()),
                effective_at: None,
                supersedes: None,
                content_type: Some("application/pdf".to_owned()),
                body: None,
                body_len: None,
                body_stored: false,
            },
        );
        assert!(matches!(
            view.source_resolution(&pdf),
            SourceResolution::Active {
                has_body: false,
                revision_count: 1,
                ..
            }
        ));
        assert_eq!(
            view.acquisition_gap_summary().governing_sources_unfetched,
            0
        );
        assert_eq!(view.acquisition_gap_summary().governing_bodies_missing, 1);

        // Ordered amendment with newer published_at + body advances active head & closes body gap!
        view.apply(
            4,
            stamp(5),
            &Event::SourceServed {
                source: pdf.clone(),
                digest: d2.clone(),
                version_tag: Some("v2".to_owned()),
                published_at: Some(t2.clone()),
                effective_at: None,
                supersedes: Some(d1),
                content_type: Some("application/pdf".to_owned()),
                body: Some(b"amended rulebook v2".to_vec()),
                body_len: Some(19),
                body_stored: false,
            },
        );
        assert!(matches!(
            view.source_resolution(&pdf),
            SourceResolution::Active { ref version, has_body: true, revision_count: 2, .. }
            if version.digest == d2
        ));
        assert_eq!(view.acquisition_gap_summary().governing_bodies_missing, 0);

        // Out-of-order fetch of older revision t0 MUST NOT downgrade active head d2!
        view.apply(
            5,
            stamp(6),
            &Event::SourceServed {
                source: pdf.clone(),
                digest: d3.clone(),
                version_tag: Some("v0".to_owned()),
                published_at: Some(t0),
                effective_at: None,
                supersedes: None,
                content_type: Some("application/pdf".to_owned()),
                body: Some(b"historic v0".to_vec()),
                body_len: Some(11),
                body_stored: false,
            },
        );
        assert!(matches!(
            view.source_resolution(&pdf),
            SourceResolution::Active { ref version, revision_count: 3, .. }
            if version.digest == d2
        ));

        // Conflicting distinct digest at the SAME published_at with no supersedes -> NormativeConflict!
        let d_conflict = crate::source::sha256_digest(b"conflicting v2");
        view.apply(
            6,
            stamp(7),
            &Event::SourceServed {
                source: pdf.clone(),
                digest: d_conflict,
                version_tag: Some("v2-alt".to_owned()),
                published_at: Some(t2),
                effective_at: None,
                supersedes: None,
                content_type: Some("application/pdf".to_owned()),
                body: Some(b"conflicting v2".to_vec()),
                body_len: Some(14),
                body_stored: false,
            },
        );
        assert!(matches!(
            view.source_resolution(&pdf),
            SourceResolution::NormativeConflict { ref competing } if competing.len() == 2
        ));
        assert_eq!(view.acquisition_gap_summary().normative_conflicts, 1);

        // Determination finality & preliminary non-overwrite + forecast causality
        view.apply(
            7,
            stamp(8),
            &Event::Determination {
                listing: m.clone(),
                value: Q::one(),
                unit: usd_unit(),
                basis: None,
                label: "yes".to_owned(),
                preliminary: true,
                stated_underlying: None,
            },
        );
        view.apply(
            8,
            stamp(9),
            &Event::SettlementFinalized { listing: m.clone() },
        );
        assert!(!view.payout_fix(&m).expect("fix").preliminary);
        // Late preliminary cannot overwrite final
        view.apply(
            9,
            stamp(8),
            &Event::Determination {
                listing: m.clone(),
                value: Q::zero(),
                unit: usd_unit(),
                basis: None,
                label: "no".to_owned(),
                preliminary: true,
                stated_underlying: None,
            },
        );
        assert!(view.payout_fix(&m).expect("fix").value == Q::one());
        // Future-trained forecast (model_training_cut > issued_cut) rejected even before settlement
        let m2 = mkt("KXCPI-DEC-T35");
        view.apply(
            8,
            stamp(9),
            &Event::ForecastIssued {
                cut: 8,
                model_training_cut: 9,
                listing: m2.clone(),
                probabilities: vec![Q::one()],
            },
        );
        assert!(view.forecasts().is_empty());
        // Post-settlement forecast rejected
        view.apply(
            9,
            stamp(10),
            &Event::ForecastIssued {
                cut: 9,
                model_training_cut: 4,
                listing: m,
                probabilities: vec![Q::one()],
            },
        );
        assert!(view.forecasts().is_empty());
    }

    #[test]
    fn the_latest_word_names_the_acting_origins_and_cancel_relief_survives_a_shortfall() {
        let mut view = View::new();
        // The first word acts on kalshi and pmus
        view.apply(
            0,
            stamp(1),
            &Event::WordStated {
                acting: vec!["kalshi".to_owned(), "pmus".to_owned()],
            },
        );
        // A later word naming kalshi alone takes effect
        view.apply(
            1,
            stamp(2),
            &Event::WordStated {
                acting: vec!["kalshi".to_owned()],
            },
        );
        assert_eq!(view.word().expect("word active").acting, vec!["kalshi".to_owned()]);
        // And the next word, naming both again, is the mandate from then on
        view.apply(
            2,
            stamp(3),
            &Event::WordStated {
                acting: vec!["kalshi".to_owned(), "pmus".to_owned()],
            },
        );
        let word = view.word().expect("word active");
        assert_eq!(word.acting, vec!["kalshi".to_owned(), "pmus".to_owned()]);
        assert_eq!(word.started_cut, 0);

        // Bucket 1 (open order): $8
        view.apply(
            3,
            stamp(4),
            &Event::OrderSubmitted {
                client_order_id: "ord-open".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(8),
                worst_loss: Q::from_u64(8),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        view.apply(
            4,
            stamp(5),
            &Event::OrderDispatched {
                client_order_id: "ord-open".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                outcome: DispatchOutcome::Accepted,
            },
        );

        // Bucket 3 (wire-uncertain): $7; duplicate VenueRejected + PreSendRefused MUST NOT wipe it!
        view.apply(
            5,
            stamp(6),
            &Event::OrderSubmitted {
                client_order_id: "ord-uncertain".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(7),
                worst_loss: Q::from_u64(7),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        view.apply(
            6,
            stamp(7),
            &Event::OrderDispatched {
                client_order_id: "ord-uncertain".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                outcome: DispatchOutcome::WireUncertain,
            },
        );
        view.apply(
            7,
            stamp(8),
            &Event::OrderDispatched {
                client_order_id: "ord-uncertain".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                outcome: DispatchOutcome::VenueRejected,
            },
        );
        view.apply(
            8,
            stamp(9),
            &Event::OrderDispatched {
                client_order_id: "ord-uncertain".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                outcome: DispatchOutcome::PreSendRefused,
            },
        );

        // Bucket 2 (unresolved filled): $6
        view.apply(
            9,
            stamp(10),
            &Event::OrderSubmitted {
                client_order_id: "ord-filled".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(6),
                worst_loss: Q::from_u64(6),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        view.apply(
            10,
            stamp(11),
            &Event::OrderState {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                listing: mkt("KX-1"),
                order_id: "ex-filled".to_owned(),
                client_order_id: "ord-filled".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: Q::from_u64(1),
                qty: Q::from_u64(6),
                filled: Some(Q::from_u64(6)),
                terminal: true,
                status: "executed".to_owned(),
            },
        );
        // $15 attested cash still covers only part of the $8 + $7 + $6 continuation reserves.
        view.apply(
            11,
            stamp(12),
            &Event::BalanceAttested {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                total_cash: Some(Q::from_u64(15)),
                available: Some(Q::from_u64(15)),
                hold: Some(Q::zero()),
                net_liquidation: None,
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        );

        // Bucket 4 (realized funding/variation margin loss): $4
        view.apply(
            12,
            stamp(13),
            &Event::CashPosting {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                posting_id: "p-vm-1".to_owned(),
                amount: Q::from_u64(4).neg(),
                kind: "variation_margin".to_owned(),
                effective_at: None,
                order: None,
            },
        );

        // Risk-reducing cancel remains available despite the conservation halt and cash shortfall.
        assert!(
            funding_capacity(&view, "kalshi", "a", &usd(), &Q::one())
                == Funded::Short { by: Q::from_u64(7) }
        );
        assert!(matches!(
            view.check_cancel_relief("kalshi", "a", &usd(), &Q::from_u64(13)),
            exact::certificate::Verdict::Established { checked } if checked == Q::from_u64(2)
        ));
        // Exposure-increasing cancel rejected!
        assert!(matches!(
            view.check_cancel_relief("kalshi", "a", &usd(), &Q::from_u64(22)),
            exact::certificate::Verdict::Rejected {
                reason: exact::certificate::RejectReason::CancelIncreasesExposure
            }
        ));
    }

    #[test]
    fn kalshi_terminal_before_fills_keeps_the_reserve() {
        let mut view = View::new();
        let word_wall_ns = 1_765_000_000_000_000_000u64;
        let word_stamp = Stamp {
            wall_ns: word_wall_ns,
            monotonic_ns: 1_000,
        };
        view.apply(
            1,
            word_stamp,
            &Event::WordStated {
                acting: vec![
                    "kalshi".to_owned(),
                    "polymarket-us".to_owned(),
                    "coinbase".to_owned(),
                ],
            },
        );
        // Kalshi terminal-before-fills protection:
        // Submit $10 order -> terminal OrderState(filled=0) arrives FIRST -> late Fill arrives SECOND.
        // The order's reserve MUST still hold its $10 once the late fill arrives!
        view.apply(
            10,
            Stamp {
                wall_ns: word_wall_ns + 200,
                monotonic_ns: 1_200,
            },
            &Event::OrderSubmitted {
                client_order_id: "cid-late-fill".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(10),
                worst_loss: Q::from_u64(10),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        view.apply(
            11,
            Stamp {
                wall_ns: word_wall_ns + 210,
                monotonic_ns: 1_210,
            },
            &Event::OrderState {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                listing: mkt("KX-LATE"),
                order_id: "ex-late-1".to_owned(),
                client_order_id: "cid-late-fill".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: Q::from_u64(1),
                qty: Q::from_u64(10),
                filled: Some(Q::zero()),
                terminal: true,
                status: "canceled".to_owned(),
            },
        );
        // Late exchange fill arrives AFTER terminal zero-fill status!
        view.apply(
            12,
            Stamp {
                wall_ns: word_wall_ns + 220,
                monotonic_ns: 1_220,
            },
            &Event::Fill {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                listing: mkt("KX-LATE"),
                order_id: "ex-late-1".to_owned(),
                trade_id: "tr-late-1".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                price: Q::from_u64(1),
                qty: Q::from_u64(5),
                fee: Q::zero(),
            },
        );
        let key = ("kalshi".to_owned(), "a".to_owned(), "cid-late-fill".to_owned());
        let reserve = view.open_reserves().get(&key).expect("reserve still held");
        assert!(reserve.worst_debit == Q::from_u64(10));
        assert!(reserve.terminal_filled_cut.is_some());
    }

    #[test]
    fn non_terminal_partial_fill_never_releases_buying_power_reserve_on_balance_read() {
        let mut view = View::new();
        let st = |c: u64| Stamp {
            wall_ns: 1_796_880_000_000_000_000 + c * 1_000_000,
            monotonic_ns: c * 1_000_000,
        };
        view.apply(
            1,
            st(1),
            &Event::BalanceAttested {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                total_cash: Some(Q::from_u64(100)),
                available: Some(Q::from_u64(100)),
                hold: None,
                net_liquidation: None,
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        );
        // Submit 100-contract order reserving $50.
        view.apply(
            2,
            st(2),
            &Event::OrderSubmitted {
                client_order_id: "cid-100".to_owned(),
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(50),
                worst_loss: Q::from_u64(50),
                order_intent: None,
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        view.apply(
            3,
            st(3),
            &Event::OrderState {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                listing: mkt("KX-PART"),
                order_id: "ex-100".to_owned(),
                client_order_id: "cid-100".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: Q::from_u64(1),
                qty: Q::from_u64(100),
                filled: Some(Q::zero()),
                terminal: false,
                status: "resting".to_owned(),
            },
        );
        // 1 of 100 contracts fills while 99 remain resting!
        view.apply(
            4,
            st(4),
            &Event::Fill {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                listing: mkt("KX-PART"),
                order_id: "ex-100".to_owned(),
                trade_id: "tr-1".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                price: Q::from_u64(1),
                qty: Q::from_u64(1),
                fee: Q::zero(),
            },
        );
        // Fresh balance read arrives AFTER the partial fill while order is still non-terminal:
        // buying-power reserve MUST stay intact (99 contracts still open!).
        view.apply(
            5,
            st(5),
            &Event::BalanceAttested {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                total_cash: Some(Q::from_u64(99)),
                available: Some(Q::from_u64(99)),
                hold: None,
                net_liquidation: None,
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        );
        assert_eq!(
            view.open_reserves().len(),
            1,
            "partial fill + balance read must NOT drop reserve while order is non-terminal"
        );
        assert!(
            funding_capacity(&view, "kalshi", "a", &usd(), &Q::from_u64(50))
                == Funded::Short { by: Q::one() }
        );
        // Terminal status plus a fresher balance still leaves the cash obligation unresolved.
        // Posting closure is an independent fact, so this reserve must remain held.
        view.apply(
            6,
            st(6),
            &Event::OrderState {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                listing: mkt("KX-PART"),
                order_id: "ex-100".to_owned(),
                client_order_id: "cid-100".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: Q::from_u64(1),
                qty: Q::from_u64(100),
                filled: Some(Q::from_u64(1)),
                terminal: true,
                status: "canceled".to_owned(),
            },
        );
        assert_eq!(view.open_reserves().len(), 1);
        view.apply(
            7,
            st(7),
            &Event::BalanceAttested {
                origin: "kalshi".to_owned(),
                account: "a".to_owned(),
                asset: usd(),
                total_cash: Some(Q::from_u64(99)),
                available: Some(Q::from_u64(99)),
                hold: None,
                net_liquidation: None,
                as_of: None,
                includes: None,
                params: Vec::new(),
            },
        );
        assert_eq!(view.open_reserves().len(), 1);
    }

    #[test]
    fn orthogonal_streams_official_releases_lifecycle_book_retirement_and_clock_truth() {
        let mut view = View::new();
        let m = mkt("KXBTC-LIVE");
        // Seed a full L2 book on `m`.
        view.apply(
            0,
            stamp(1),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                stream_id: 1,
                listing: m.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel {
                    price: Q::from_u64(45),
                    qty: Q::from_u64(10),
                }],
                asks: vec![BookLevel {
                    price: Q::from_u64(55),
                    qty: Q::from_u64(10),
                }],
                sequence: Some(1),
            },
        );
        assert!(view.book("kalshi", &m).is_some());

        // Continuous StreamTick stays on `stream_ticks` (separate from official_releases).
        let cfb_qty = Quantity::of(Scoped::of(b"cfbenchmarks", b"BRTI"));
        view.apply(
            1,
            stamp(2),
            &Event::StreamTick {
                party: Party::of(Scoped::of(b"party", b"cfbenchmarks")),
                quantity: cfb_qty.clone(),
                stream_label: "BRTI".to_owned(),
                value: Q::from_u64(94_500),
                unit: usd_unit(),
                valid_at: None,
            },
        );
        assert_eq!(view.stream_ticks_of(&cfb_qty).len(), 1);
        assert!(view.official_releases().is_empty());

        // OfficialRelease preserves first_print separately from later revisions even when revision 1
        // arrives before revision 0 (out-of-order fetch never corrupts first_print!).
        let cpi_qty = Quantity::of(Scoped::of(b"bls", b"CPI_YOY"));
        let bls = Party::of(Scoped::of(b"party", b"bls"));
        view.apply(
            2,
            stamp(3),
            &Event::OfficialRelease {
                party: bls.clone(),
                quantity: cpi_qty.clone(),
                period: "2026-11".to_owned(),
                value: Q::from_u64(37),
                unit: usd_unit(),
                revision_seq: 1,
                published_at: None,
                valid_at: None,
            },
        );
        view.apply(
            3,
            stamp(4),
            &Event::OfficialRelease {
                party: bls,
                quantity: cpi_qty.clone(),
                period: "2026-11".to_owned(),
                value: Q::from_u64(36),
                unit: usd_unit(),
                revision_seq: 0,
                published_at: None,
                valid_at: None,
            },
        );
        let rel = view.official_releases_of(&cpi_qty)[0];
        assert!(rel.first_print == Q::from_u64(36));
        assert!(rel.latest_value == Q::from_u64(37));
        assert_eq!(rel.revisions.len(), 2);

        // A halt is read where it is asked. The book stands, for the updates that follow a halt.
        view.apply(
            4,
            stamp(5),
            &Event::LifecycleSignal {
                origin: "kalshi".to_owned(),
                target: m.clone(),
                kind: LifecycleKind::Halted,
                detail: "deactivated".to_owned(),
                effective_at: None,
            },
        );
        assert!(view.book("kalshi", &m).is_some());
        assert_eq!(view.lifecycle_signals().len(), 1);
        assert!(view.lifecycle("kalshi", &m).is_some_and(|r| r.kind == LifecycleKind::Halted));
        assert!(view.lifecycle("polymarket-us", &m).is_none());

        // ClockReading exposes explicit ±uncertainty_ns bound.
        view.apply(
            5,
            stamp(6),
            &Event::ClockReading {
                authority: Party::of(Scoped::of(b"party", b"cloudflare_ntp")),
                server_utc: utc_from_wall_ns(1_796_900_000_000_000_000),
                offset_ns: Some(-420_000),
                uncertainty_ns: Some(1_250_000),
            },
        );
        assert_eq!(view.clock_uncertainty_ns(), Some(1_250_000));
    }

    #[test]
    fn a_finalized_listing_keeps_its_books_until_each_feed_stops_carrying_them() {
        let mut view = View::new();
        let target = mkt("KX-TARGET");
        let sibling = mkt("KX-SIBLING");
        let lv = vec![BookLevel {
            price: Q::from_u64_ratio(
                exact::num::Sign::Pos,
                50,
                exact::num::PosMag::from_u64(100).expect("100"),
            ),
            qty: Q::from_u64(10),
        }];
        // Populate target across BOTH inclusive range endpoints (`0` and `u64::MAX`) plus a middle
        // stream, plus top quote, plus a sibling on the same origin AND the same listing on another origin.
        for sid in [0u64, 42u64, u64::MAX] {
            view.apply(
                1,
                stamp(1),
                &Event::BookSnapshot {
                    origin: "kalshi".to_owned(),
                    listing: target.clone(),
                    extent: BookExtent::Full,
                    bids: lv.clone(),
                    asks: Vec::new(),
                    stream_id: sid,
                    sequence: Some(1),
                },
            );
        }
        view.apply(
            2,
            stamp(2),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                listing: target.clone(),
                extent: BookExtent::Top,
                bids: lv.clone(),
                asks: Vec::new(),
                stream_id: 7,
                sequence: None,
            },
        );
        view.apply(
            3,
            stamp(3),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                listing: sibling.clone(),
                extent: BookExtent::Full,
                bids: lv.clone(),
                asks: Vec::new(),
                stream_id: 0,
                sequence: Some(1),
            },
        );
        view.apply(
            4,
            stamp(4),
            &Event::BookSnapshot {
                origin: "polymarket-us".to_owned(),
                listing: target.clone(),
                extent: BookExtent::Full,
                bids: lv.clone(),
                asks: Vec::new(),
                stream_id: u64::MAX,
                sequence: Some(1),
            },
        );
        view.apply(
            5,
            stamp(5),
            &Event::BookSnapshot {
                origin: "polymarket-us".to_owned(),
                listing: target.clone(),
                extent: BookExtent::Top,
                bids: lv,
                asks: Vec::new(),
                stream_id: 9,
                sequence: None,
            },
        );
        assert_eq!(view.socket_books.len(), 5);
        assert!(view.book("kalshi", &target).is_some());
        assert!(view.top_quote("kalshi", &target).is_some());

        view.apply(
            6,
            stamp(6),
            &Event::LifecycleSignal {
                origin: "kalshi".to_owned(),
                target: target.clone(),
                kind: LifecycleKind::Finalized,
                detail: "settled".to_owned(),
                effective_at: None,
            },
        );
        // Finalization is a fact about the listing, read by whoever asks. It removes no book.
        assert!(view.lifecycle("kalshi", &target).is_some_and(|r| r.kind == LifecycleKind::Finalized));
        assert!(view.book("kalshi", &target).is_some());
        assert!(view.top_quote("kalshi", &target).is_some());
        assert_eq!(view.socket_books.len(), 5);
        // Each feed that carried the listing stops carrying it: every stream endpoint (`0`,
        // `42`, `u64::MAX`) and the top quote go, the sibling and the other origin stay.
        for sid in [0u64, 42u64, u64::MAX] {
            view.retire_subscription("kalshi", sid, &target, BookExtent::Full);
        }
        view.retire_subscription("kalshi", 7, &target, BookExtent::Top);
        assert!(view.book("kalshi", &target).is_none());
        assert!(view.top_quote("kalshi", &target).is_none());
        assert_eq!(view.socket_books.len(), 2);
        assert!(view.book("kalshi", &sibling).is_some());
        assert!(view.book("polymarket-us", &target).is_some());
        assert!(view.top_quote("polymarket-us", &target).is_some());
    }

    #[test]
    fn account_terms_and_account_lifecycle_never_leak_into_public_agreements_or_listings() {
        let mut view = View::new();
        let event_ag = Agreement::of(Scoped::of(b"kalshi event", b"KXEV-PRIV"));
        let market_ag = mkt("KXEV-PRIV-1");
        view.apply(
            0,
            stamp(1),
            &Event::AgreementTerms {
                agreement: event_ag.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"fee_multiplier")),
                    value: ParamValue::Scalar { value: Q::one() },
                }],
            },
        );
        view.apply(
            1,
            stamp(2),
            &Event::ListingDeclared {
                listing: market_ag.clone(),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"rulebook")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"event")),
                        value: ParamValue::Agreement {
                            agreement: event_ag.clone(),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"exchange_index")),
                        value: ParamValue::Scalar {
                            value: Q::from_u64(2),
                        },
                    },
                ],
                legs: Vec::new(),
            },
        );
        // Private event exposure & shard balance & order-group lifecycle MUST remain isolated.
        view.apply(
            2,
            stamp(3),
            &Event::AccountTerms {
                replace_scope: false,
                origin: "kalshi".to_owned(),
                account: "acct-a".to_owned(),
                scope: event_ag.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"event_exposure")),
                    value: ParamValue::Scalar {
                        value: Q::from_u64(99),
                    },
                }],
            },
        );
        let shard_scope = Agreement::of(Scoped::of(b"shard", b"2"));
        view.apply(
            3,
            stamp(4),
            &Event::AccountTerms {
                replace_scope: false,
                origin: "kalshi".to_owned(),
                account: "acct-a".to_owned(),
                scope: shard_scope.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"shard_balance")),
                    value: ParamValue::Scalar {
                        value: Q::from_u64(10),
                    },
                }],
            },
        );
        let og_target = Agreement::of(Scoped::of(b"kalshi order_group", b"og-1"));
        view.apply(
            4,
            stamp(5),
            &Event::AccountLifecycle {
                origin: "kalshi".to_owned(),
                account: "acct-a".to_owned(),
                target: og_target.clone(),
                kind: LifecycleKind::Halted,
                detail: "triggered".to_owned(),
                effective_at: None,
            },
        );

        let resolved = view.listing(&market_ag).expect("public listing");
        assert!(
            !resolved
                .params
                .iter()
                .any(|p| p.quantity.id().code() == b"event_exposure"),
            "private AccountTerms must NEVER inherit into public View::listing()"
        );
        assert!(
            view.lifecycle_signals().is_empty(),
            "private AccountLifecycle must NEVER enter public View::lifecycle_signals()"
        );
        assert_eq!(view.account_lifecycles().len(), 1);
        assert!(
            view.account_term_scalar("kalshi", "acct-a", &shard_scope, b"shard_balance")
                == Some(Q::from_u64(10))
        );
        assert!(
            view.account_term_scalar("kalshi", "acct-b", &shard_scope, b"shard_balance")
                .is_none(),
            "AccountTerms lookup must never cross accounts implicitly"
        );
        assert!(view.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(10)));
        assert!(!view.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(11)));
    }

    #[test]
    fn settlement_claim_separates_buy_short_from_sell_long_and_rejects_standalone_fabrication() {
        let mut view = View::new();
        let slug_short_no = Agreement::of(Scoped::of(b"polymarket-us market", b"pm-buy-short"));
        let slug_sell_yes = Agreement::of(Scoped::of(b"polymarket-us market", b"pm-sell-long"));
        let slug_orphan = Agreement::of(Scoped::of(b"polymarket-us market", b"pm-orphan"));

        // Case 1: SettlementClaim arrives BEFORE its fills (descending pagination!) for BUY_SHORT 3.
        view.apply(
            0,
            stamp(1),
            &Event::AccountEvidence {
                origin: "polymarket-us".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                fact: AccountFact::SettlementClaim(Box::new(SettlementClaimInput {
                    occurrence_id: 101,
                    record_id: "res-buy-short".to_owned(),
                    posting_id: "res:pm-buy-short".to_owned(),
                    listing: slug_short_no.clone(),
                    before_quantity: Q::from_u64(3).neg(),
                    after_quantity: Q::zero(),
                    yes_payout: Q::zero(),
                    no_payout: Q::one(),
                    resolution_side: "POSITION_RESOLUTION_SIDE_SHORT".to_owned(),
                    effective_at: None,
                    stated_cash_amount: None,
                })),
            },
        );
        // Before fills arrive, NO cash posting may be fabricated!
        let ledger = view
            .account("polymarket-us", "acct", &usd())
            .expect("ledger");
        assert!(!ledger.postings.contains_key("res:pm-buy-short"));
        assert!(ledger.settlement_claims["res:pm-buy-short"]
            .applied_cash
            .is_none());

        // Now BUY_SHORT 3 fill arrives -> NO wins -> MUST credit +$3.00 (not $0.00)!
        view.apply(
            1,
            stamp(2),
            &Event::Fill {
                origin: "polymarket-us".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                listing: slug_short_no.clone(),
                order_id: "o-bs".to_owned(),
                trade_id: "t-bs".to_owned(),
                side: Side::Sell,
                intent: OrderIntent::BuyShort,
                price: ratio(27, 100),
                qty: Q::from_u64(3),
                fee: Q::zero(),
            },
        );
        let ledger = view
            .account("polymarket-us", "acct", &usd())
            .expect("ledger");
        assert!(
            ledger.postings["res:pm-buy-short"].amount == Q::from_u64(3),
            "BUY_SHORT 3 winning NO must credit +$3.00"
        );

        // Case 2: SELL_LONG 3 (short YES, same net=-3!) when NO wins -> MUST credit $0.00!
        // And when YES wins on SELL_LONG -> MUST debit -$3.00 (testing YES wins here)!
        view.apply(
            2,
            stamp(3),
            &Event::Fill {
                origin: "polymarket-us".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                listing: slug_sell_yes.clone(),
                order_id: "o-sl".to_owned(),
                trade_id: "t-sl".to_owned(),
                side: Side::Sell,
                intent: OrderIntent::SellLong,
                price: ratio(90, 100),
                qty: Q::from_u64(3),
                fee: Q::zero(),
            },
        );
        view.apply(
            3,
            stamp(4),
            &Event::AccountEvidence {
                origin: "polymarket-us".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                fact: AccountFact::SettlementClaim(Box::new(SettlementClaimInput {
                    occurrence_id: 102,
                    record_id: "res-sell-long".to_owned(),
                    posting_id: "res:pm-sell-long".to_owned(),
                    listing: slug_sell_yes.clone(),
                    before_quantity: Q::from_u64(3).neg(),
                    after_quantity: Q::zero(),
                    yes_payout: Q::one(),
                    no_payout: Q::zero(),
                    resolution_side: "POSITION_RESOLUTION_SIDE_LONG".to_owned(),
                    effective_at: None,
                    stated_cash_amount: None,
                })),
            },
        );
        let ledger = view
            .account("polymarket-us", "acct", &usd())
            .expect("ledger");
        assert!(
            ledger.postings["res:pm-sell-long"].amount == Q::from_u64(3).neg(),
            "SELL_LONG 3 losing to YES must debit -$3.00"
        );

        // Case 3: Orphan resolution without causal fills stays unbound and never fabricates cash.
        view.apply(
            4,
            stamp(5),
            &Event::AccountEvidence {
                origin: "polymarket-us".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                fact: AccountFact::SettlementClaim(Box::new(SettlementClaimInput {
                    occurrence_id: 103,
                    record_id: "res-orphan".to_owned(),
                    posting_id: "res:pm-orphan".to_owned(),
                    listing: slug_orphan,
                    before_quantity: Q::from_u64(5).neg(),
                    after_quantity: Q::zero(),
                    yes_payout: Q::one(),
                    no_payout: Q::zero(),
                    resolution_side: "POSITION_RESOLUTION_SIDE_LONG".to_owned(),
                    effective_at: None,
                    stated_cash_amount: None,
                })),
            },
        );
        let ledger = view
            .account("polymarket-us", "acct", &usd())
            .expect("ledger");
        assert!(!ledger.postings.contains_key("res:pm-orphan"));
        assert!(ledger.settlement_claims["res:pm-orphan"]
            .applied_cash
            .is_none());
    }

    #[test]
    fn account_source_served_isolates_private_frames_from_governing_lineages_and_serves_conservation(
    ) {
        let mut view = View::new();
        let private_src = Source::of(Scoped::of(
            b"venue-frame",
            b"kalshi/acct-1/rest/balance/abcd",
        ));
        let private_doc = crate::source::RetainedSourceDocument::from_bytes(
            private_src.clone(),
            br#"{"balance":100}"#.to_vec(),
        );
        let private_ver = private_doc.version().clone();
        view.apply(
            1,
            stamp(10),
            &private_doc.into_account_event("kalshi", "acct-1"),
        );

        // Private documentary frame MUST stay completely absent from public governing lineages.
        assert!(view.source_lineages().is_empty());
        assert!(view.source_lineage(&private_src).is_none());
        assert!(view.source_resolution(&private_src) == SourceResolution::Unacquired);
        assert!(view.retained_governing_document(&private_ver).is_none());

        // Conservation still verifies the retained bytes via `account_evidence_lineages` & `retained_source`.
        assert_eq!(view.account_evidence_lineages().len(), 1);
        assert!(view.account_evidence_lineage(&private_src).is_some());
        assert!(view.retained_account_evidence(&private_ver).is_some());
        assert!(view.has_retained_source(&private_ver));

        // Adversarial control: serving a governing-document key via `AccountSourceServed` MUST NOT
        // satisfy `source_resolution` or `retained_governing_document`!
        let fake_gov_src = Source::of(Scoped::of(b"governing-document", b"kalshi-fees"));
        let fake_gov_doc = crate::source::RetainedSourceDocument::from_bytes(
            fake_gov_src.clone(),
            b"forged private fee text".to_vec(),
        );
        let fake_gov_ver = fake_gov_doc.version().clone();
        view.apply(
            2,
            stamp(20),
            &fake_gov_doc.into_account_event("kalshi", "acct-1"),
        );
        assert!(view.source_resolution(&fake_gov_src) == SourceResolution::Unacquired);
        assert!(view.retained_governing_document(&fake_gov_ver).is_none());
    }

    #[test]
    fn scheduled_trading_close_distinguishes_declared_conflicting_absent_and_window_end() {
        let mut view = View::new();
        let t_close_1 = crate::terms::utc_from_wall_ns(1_798_779_600_000_000_000);
        let t_close_2 = crate::terms::utc_from_wall_ns(1_798_783_200_000_000_000);
        let t_win_end = crate::terms::utc_from_wall_ns(1_798_779_600_000_000_000);
        let t_end_date = crate::terms::utc_from_wall_ns(1_799_985_600_000_000_000);

        // 1. PMUS-style listing with `window_end` (Jan 1) and `end_date` (Jan 15) but NO trading
        //    close declaration MUST report `ScheduledTradingClose::Absent` (never conflating either!).
        let pmus_mkt = Agreement::of(Scoped::of(b"polymarket-us market", b"btc-pricerange"));
        view.apply(
            1,
            stamp(1),
            &Event::ListingDeclared {
                listing: pmus_mkt.clone(),
                constituting_source: Source::of(Scoped::of(b"source", b"pmus_rulebook")),
                params: vec![
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"window_end")),
                        value: ParamValue::Instant {
                            value: t_win_end.clone(),
                        },
                    },
                    Param {
                        quantity: Quantity::of(Scoped::of(b"term", b"end_date")),
                        value: ParamValue::Instant { value: t_end_date },
                    },
                ],
                legs: Vec::new(),
            },
        );
        assert!(view.scheduled_trading_close(&pmus_mkt) == ScheduledTradingClose::Absent);
        assert!(view.declared_settlement_window_end(&pmus_mkt) == Some(t_win_end));

        // 2. Kalshi-style listing with explicit `close time` reports `Declared(t_close_1)`,
        //    and a superseding `ListingDeclared` (`close_date_updated`) cleanly updates it.
        let k_mkt = Agreement::of(Scoped::of(b"kalshi market", b"KXBTC-TEST"));
        view.apply(
            2,
            stamp(2),
            &Event::ListingDeclared {
                listing: k_mkt.clone(),
                constituting_source: Source::of(Scoped::of(b"source", b"kalshi_rulebook")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"close time")),
                    value: ParamValue::Instant {
                        value: t_close_1.clone(),
                    },
                }],
                legs: Vec::new(),
            },
        );
        assert!(
            view.scheduled_trading_close(&k_mkt)
                == ScheduledTradingClose::Declared(t_close_1.clone())
        );
        view.apply(
            3,
            stamp(3),
            &Event::ListingDeclared {
                listing: k_mkt.clone(),
                constituting_source: Source::of(Scoped::of(b"source", b"kalshi_rulebook")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"close time")),
                    value: ParamValue::Instant {
                        value: t_close_2.clone(),
                    },
                }],
                legs: Vec::new(),
            },
        );
        assert!(
            view.scheduled_trading_close(&k_mkt)
                == ScheduledTradingClose::Declared(t_close_2.clone())
        );

        // 3. Conflicting same-agreement `AgreementTerms` close time reports `Conflicting([t1, t2])`.
        view.apply(
            4,
            stamp(4),
            &Event::AgreementTerms {
                agreement: k_mkt.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"close time")),
                    value: ParamValue::Instant {
                        value: t_close_1.clone(),
                    },
                }],
            },
        );
        assert!(
            view.scheduled_trading_close(&k_mkt)
                == ScheduledTradingClose::Conflicting(vec![t_close_1, t_close_2])
        );
    }

    /// Owen's rule (room #2399): a fee on an order the desk did not send stands as the venue
    /// states it and is held to no schedule. With no fee term declared at all, it is established
    /// at the stated amount; a fill that states another fee is a conflict; a fee whose fill has
    /// not arrived is pending. A fee on an order the desk sent is still held to its declared
    /// terms, so with none declared it is refused.
    #[test]
    fn a_fee_on_an_order_the_desk_did_not_send_stands_as_stated_and_the_desks_own_is_held_to_terms(
    ) {
        let listing = Agreement::of(Scoped::of(b"kalshi", b"KXTEST-26DEC14-T1"));
        let mut view = View::new();
        let mut seq = 0u64;
        let mut apply = |view: &mut View, event: Event| {
            seq += 1;
            view.apply(seq, stamp(seq), &event);
        };
        let fill = |account: &str, order: &str, trade: &str, fee: Q| Event::Fill {
            origin: "kalshi".to_owned(),
            account: account.to_owned(),
            asset: usd(),
            listing: listing.clone(),
            order_id: order.to_owned(),
            trade_id: trade.to_owned(),
            side: Side::Buy,
            intent: OrderIntent::BuyLong,
            price: ratio(40, 100),
            qty: Q::one(),
            fee,
        };
        let posting = |account: &str, trade: &str, amount: Q| Event::CashPosting {
            origin: "kalshi".to_owned(),
            account: account.to_owned(),
            asset: usd(),
            posting_id: format!("fee:{trade}"),
            amount,
            kind: "fill_fee".to_owned(),
            effective_at: None,
            order: None,
        };
        let inputs = |account: &str, order: &str, trade: &str| Event::AccountEvidence {
            origin: "kalshi".to_owned(),
            account: account.to_owned(),
            asset: usd(),
            fact: AccountFact::OrderFeeInputs(Box::new(OrderFeeInputs {
                occurrence_id: 1,
                record_id: trade.to_owned(),
                posting_id: format!("fee:{trade}"),
                order_id: order.to_owned(),
                listing: listing.clone(),
                role: Some(crate::TermRole::Taker),
                context: Vec::new(),
                quantity: Q::one(),
                yes_price: ratio(40, 100),
                outlay_price: ratio(40, 100),
                cumulative_quantity: Some(Q::one()),
                cumulative_fee: Some(ratio(5, 100)),
                effective_at: Some(crate::terms::utc_from_wall_ns(1_797_000_000_000_000_000)),
            })),
        };
        let fee = ratio(5, 100);

        // An order the desk did not send, and no fee schedule declared: stated, so established.
        apply(&mut view, fill("a", "o1", "t1", fee.clone()));
        apply(&mut view, posting("a", "t1", fee.neg()));
        apply(&mut view, inputs("a", "o1", "t1"));
        assert!(matches!(
            view.check_cash_posting("kalshi", "a", &usd(), "fee:t1"),
            Verdict::Established { checked } if checked == fee.neg()
        ));
        // The venue's two statements disagree: the fill says 0.05, the posting 0.07.
        apply(&mut view, fill("a", "o1", "t2", fee.clone()));
        apply(&mut view, posting("a", "t2", ratio(7, 100).neg()));
        apply(&mut view, inputs("a", "o1", "t2"));
        assert!(matches!(
            view.check_cash_posting("kalshi", "a", &usd(), "fee:t2"),
            Verdict::Rejected {
                reason: RejectReason::AccountConflict
            }
        ));
        // The fill it is the fee of has not arrived: pending, not refused.
        apply(&mut view, posting("a", "t3", fee.neg()));
        apply(&mut view, inputs("a", "o1", "t3"));
        assert!(matches!(
            view.check_cash_posting("kalshi", "a", &usd(), "fee:t3"),
            Verdict::Rejected {
                reason: RejectReason::IncompleteHistory
            }
        ));

        // The desk's own order: written, sent, acknowledged under its client id, then filled.
        apply(
            &mut view,
            Event::OrderSubmitted {
                client_order_id: "c9".to_owned(),
                origin: "kalshi".to_owned(),
                account: "b".to_owned(),
                asset: usd(),
                worst_debit: Q::one(),
                worst_loss: Q::one(),
                order_intent: Some(OrderIntent::BuyLong),
                listing: Some(listing.clone()),
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        apply(
            &mut view,
            Event::OrderDispatched {
                client_order_id: "c9".to_owned(),
                origin: "kalshi".to_owned(),
                account: "b".to_owned(),
                outcome: DispatchOutcome::Accepted,
            },
        );
        apply(
            &mut view,
            Event::OrderState {
                origin: "kalshi".to_owned(),
                account: "b".to_owned(),
                asset: usd(),
                listing: listing.clone(),
                order_id: "o9".to_owned(),
                client_order_id: "c9".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: ratio(40, 100),
                qty: Q::one(),
                filled: Some(Q::one()),
                terminal: true,
                status: "executed".to_owned(),
            },
        );
        apply(&mut view, fill("b", "o9", "t9", fee.clone()));
        apply(&mut view, posting("b", "t9", fee.neg()));
        apply(&mut view, inputs("b", "o9", "t9"));
        let ledger = view.account("kalshi", "b", &usd()).expect("the desk's account");
        assert!(view.desk_submitted(ledger, "o9"));
        assert!(matches!(
            view.check_cash_posting("kalshi", "b", &usd(), "fee:t9"),
            Verdict::Rejected {
                reason: RejectReason::PostingTermMissing
            }
        ));
    }

    /// A write recorded as refused before sending and then recorded as accepted contradicts
    /// itself. That is evidence about the account it happened in: orders of that account are
    /// refused on it, and another account, at the same venue or another, is not.
    #[test]
    fn a_contradiction_in_one_accounts_custody_refuses_that_accounts_orders_only() {
        let mut view = View::new();
        let submitted = |account: &str, id: &str| Event::OrderSubmitted {
            client_order_id: id.to_owned(),
            origin: "kalshi".to_owned(),
            account: account.to_owned(),
            asset: usd(),
            worst_debit: Q::from_u64(40),
            worst_loss: Q::from_u64(40),
            order_intent: None,
            listing: None,
            body_sha256: None,
            body_bytes: 0,
            governing_term_sources: Vec::new(),
        };
        let dispatched = |account: &str, id: &str, outcome| Event::OrderDispatched {
            client_order_id: id.to_owned(),
            origin: "kalshi".to_owned(),
            account: account.to_owned(),
            outcome,
        };
        view.apply(0, stamp(1), &submitted("a", "c1"));
        view.apply(1, stamp(2), &submitted("b", "c2"));
        view.apply(2, stamp(3), &dispatched("b", "c2", DispatchOutcome::Accepted));
        assert_eq!(view.check_own_fills(), Ok(()));

        view.apply(3, stamp(4), &dispatched("a", "c1", DispatchOutcome::PreSendRefused));
        view.apply(4, stamp(5), &dispatched("a", "c1", DispatchOutcome::Accepted));
        let contradiction = Err("contradictory custody evidence".to_owned());
        assert_eq!(view.check_account_fills("kalshi", "a"), contradiction);
        assert_eq!(view.check_account_fills("kalshi", "b"), Ok(()));
        assert_eq!(view.check_account_fills("coinbase", "a"), Ok(()));
        // The statement over every account is refuted by the one.
        assert_eq!(view.check_own_fills(), contradiction);
    }
}
