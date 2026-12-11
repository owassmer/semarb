//! The canonical idiomatic `std` `View` folded deterministically from `Event`s.
//!
//! Live and replay run the identical `View::apply` transition, producing identical state to the
//! bit. All exact-rational financial checks delegate to `#![no_std]` `exact::{cumulative, fees,
//! funding}`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use exact::certificate::{check_cancel_relief, RejectReason, Verdict};
use exact::conservation::{
    check_attestation_binding, check_conservation, check_inception_coverage, check_posting_term,
    check_posting_uniqueness, conservation_admits, releasable_after_reconciliation, sum_postings,
    Coordinate, CoverageRequirement, HistoryCoverage, Occurrence, PostingKey, PostingTerm,
    TermPosting,
};
use exact::cumulative::{cumulative, Cumulative};
use exact::fees::{reconcile_cash, CashCheck};
use exact::funding::{
    check_cumulative_loss_admission, funded, tighten_loss_bound, Funded, FundingInvalid, LossRoom,
};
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
    PositionFact, ReconciliationWindow, RfqAction, Stamp, StatedValue,
};
use crate::source::{FeePostingInputs, OccurrenceSource, PostingInputs, QuotedTrade, MarketPositionStatement, WalletTradePosting};
use crate::terms::{
    build_term_context, endpoint_rule_matches, instantiate_fee_schedule, is_term_active_at,
    scope_specificity, utc_from_wall_ns, CashHistorySpec, EndpointDecision,
    FeedManifestSpec, OrderEndpointConfig, RateQuotaSpec,
    RateSource, RebateSpec, ResolvedVenueTerms, SharedBookMirrorRule, TermRole, VenueTermRecord,
    VenueTermRule,
};

/// Canonical `BTreeMap` key for any `exact::name::Scoped` identifier `(registry, code)`.
pub type Key = (Vec<u8>, Vec<u8>);

/// Canonical account-asset key `(origin, account_id, asset_key)`.
pub type AccountKey = (String, String, Key);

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
#[derive(Clone, PartialEq, Eq)]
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
    pub bids: Vec<BookLevel>,
    pub asks: Vec<BookLevel>,
    pub last_sequence: Option<u64>,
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

fn clean_and_sort_levels(raw: &[BookLevel], descending: bool) -> Vec<BookLevel> {
    let mut out: Vec<BookLevel> = Vec::new();
    for lvl in raw {
        if !lvl.qty.is_positive() {
            continue;
        }
        if let Some(existing) = out.iter_mut().find(|x| x.price == lvl.price) {
            existing.qty = lvl.qty.clone();
        } else {
            out.push(lvl.clone());
        }
    }
    sort_levels(&mut out, descending);
    out
}

fn sort_levels(levels: &mut [BookLevel], descending: bool) {
    levels.sort_by(|a, b| {
        let ord = match a.price.compare(&b.price) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => std::cmp::Ordering::Equal,
            Cmp::Greater => std::cmp::Ordering::Greater,
        };
        if descending {
            ord.reverse()
        } else {
            ord
        }
    });
}

impl Book {
    /// Apply one atomic batch of level updates. Returns `false` if any update causes negative
    /// resting quantity (underflow / missing-level decrement), signaling book desynchronization
    /// so the caller invalidates the book rather than silently corrupting depth.
    fn apply_updates(&mut self, updates: &[LevelUpdate]) -> bool {
        let mut next_bids = self.bids.clone();
        let mut next_asks = self.asks.clone();
        for u in updates {
            let (levels, descending) = match u.side {
                Side::Buy => (&mut next_bids, true),
                Side::Sell => (&mut next_asks, false),
            };
            match u.op {
                LevelOp::AddDelta => {
                    if let Some(pos) = levels.iter().position(|lvl| lvl.price == u.price) {
                        let next = levels[pos].qty.add(&u.qty);
                        if next.is_negative() {
                            return false;
                        }
                        if next.is_zero() {
                            levels.remove(pos);
                        } else {
                            levels[pos].qty = next;
                        }
                    } else if u.qty.is_negative() {
                        return false;
                    } else if u.qty.is_positive() {
                        levels.push(BookLevel {
                            price: u.price.clone(),
                            qty: u.qty.clone(),
                        });
                        sort_levels(levels, descending);
                    }
                }
                LevelOp::SetLevel => {
                    if u.qty.is_negative() {
                        return false;
                    }
                    if let Some(pos) = levels.iter().position(|lvl| lvl.price == u.price) {
                        if u.qty.is_zero() {
                            levels.remove(pos);
                        } else {
                            levels[pos].qty = u.qty.clone();
                        }
                    } else if u.qty.is_positive() {
                        levels.push(BookLevel {
                            price: u.price.clone(),
                            qty: u.qty.clone(),
                        });
                        sort_levels(levels, descending);
                    }
                }
            }
        }
        self.bids = next_bids;
        self.asks = next_asks;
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
    /// Every determination and finalization record used by this fold. A finalization event
    /// establishes finality but carries no amount, so its pointer cannot replace the source
    /// of the payout value in the evidence dependency graph.
    pub records: Vec<Mag>,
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
}

/// One deduplicated confirmed execution fill.
#[derive(Clone)]
pub struct FillRecord {
    pub trade_id: String,
    pub order_id: String,
    pub listing: Agreement,
    pub side: Side,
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
    pub context: Vec<(String, String)>,
    /// The original observation that supplied this explicit native intent context.
    pub context_cut: Option<u64>,
    pub limit: Q,
    pub size: crate::OrderSize,
    pub filled: Option<crate::OrderSize>,
    /// An earlier observed count remains a lower bound when a cancellation omits the final
    /// cumulative count. Preserve its receipt cut even if execution messages have not arrived.
    pub stated_filled_lower_bound: Option<(crate::OrderSize, u64)>,
    pub terminal: bool,
    pub status: String,
    pub cut: u64,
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

#[derive(Clone, PartialEq, Eq)]
pub struct OrderStatementRecord {
    pub client_order_id: String,
    pub terminal: bool,
    pub executed_quantity: Option<Q>,
    pub source: SourceVersion,
    pub first_received_cut: u64,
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
    pub attestation: Option<PositionRecord>,
    /// Original observations remain addressable when an inventory pins an earlier source cut.
    pub observations: BTreeMap<u64, PositionRecord>,
}

/// Native positions have one account-wide inventory, even when cash spans several currencies.
#[derive(Clone, Default)]
pub struct AccountPositions {
    pub positions: BTreeMap<Key, PositionLedger>,
    pub inventory: Option<BTreeMap<Key, u64>>,
    pub inventory_cut: Option<u64>,
    pub inventory_stamp: Option<Stamp>,
    pub covered_inventory_cut: Option<u64>,
    pub latest_posting_cut: Option<u64>,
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
    fn attest(&mut self, record: PositionRecord) {
        let position = self
            .positions
            .entry(scoped_key(record.listing.id()))
            .or_insert_with(|| PositionLedger {
                listing: record.listing.clone(),
                postings: BTreeMap::new(),
                attestation: None,
                observations: BTreeMap::new(),
            });
        match position.observations.get(&record.cut) {
            Some(previous) if previous != &record => {
                self.conflicts.push("conflicting position observation at one source cut".to_owned());
                return;
            }
            Some(_) => {}
            None => { position.observations.insert(record.cut, record.clone()); }
        }
        if position.attestation.as_ref().is_none_or(|previous| previous.stamp.wall_ns <= record.stamp.wall_ns) {
            position.attestation = Some(record);
        }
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

#[derive(Clone)]
pub struct BalanceComponentRecord {
    pub component: crate::BalanceComponent,
    pub cut: u64,
    pub stamp: Stamp,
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
    pub statement_cash_transactions: BTreeMap<String, Vec<(crate::StatementCashTransaction, u64)>>,
    pub fills: BTreeMap<String, FillRecord>,
    pub orders: BTreeMap<String, OrderRecord>,
    pub order_statements: BTreeMap<String, Vec<OrderStatementRecord>>,
    pub order_fee_statements: BTreeMap<String, Vec<(crate::OrderFeeStatement, u64)>>,
    pub execution_fee_assessments: BTreeMap<String, Vec<(crate::ExecutionFeeAssessment, u64)>>,
    pub order_cancellations: BTreeMap<String, Vec<OrderCancellationRecord>>,
    pub attested_total_cash: Option<Q>,
    pub attested_available: Option<Q>,
    pub attested_hold: Option<Q>,
    pub attested_net_liquidation: Option<Q>,
    pub attested_cut: Option<u64>,
    pub attested_stamp: Option<Stamp>,
    pub attestation_sources: BTreeMap<u64, SourceVersion>,
    pub balance_components: BTreeMap<Key, Vec<BalanceComponentRecord>>,
    pub balance_component_inventories: Vec<(crate::BalanceComponentInventory, u64, Stamp)>,
    pub account_values: BTreeMap<u64, crate::AccountValue>,
    pub native_account_scopes: BTreeMap<u64, crate::NativeAccountScope>,
    pub issuer_transfer_receipts: BTreeMap<String, crate::IssuerTransferReceipt>,
    pub custody_movements: BTreeMap<String, crate::CustodyMovement>,
    pub issuer_custody_conversions: BTreeMap<String, crate::IssuerCustodyConversion>,
    pub conflicts: Vec<String>,
    pub inception_completions: BTreeMap<u64, InceptionCompletion>,
    /// Most recently received distinct completion. Replaying any retained identity leaves this
    /// reference unchanged, including when a newer completion has already superseded it.
    pub active_inception_completion: Option<u64>,
    pub posting_terms: BTreeMap<String, PostingEvidence>,
    pub occurrences: BTreeMap<u64, Occurrence>,
    pub occurrence_sources: BTreeMap<u64, Vec<OccurrenceSource>>,
    pub posting_inputs: BTreeMap<String, PostingInputs>,
    pub fee_posting_inputs: BTreeMap<String, FeePostingInputs>,
    pub quoted_trades: BTreeMap<String, QuotedTrade>,
    pub issuer_trade_quotes: BTreeMap<String, crate::IssuerTradeQuote>,
    pub custody_accounts: Vec<crate::CustodyAccount>,
    pub wallet_trade_postings: BTreeMap<String, WalletTradePosting>,
    pub market_position_statements: BTreeMap<String, MarketPositionStatement>,
    pub quote_order_commitments: BTreeMap<String, crate::QuoteOrderCommitment>,
    pub quote_executions: BTreeMap<String, crate::QuoteExecution>,
    pub order_cash_legs: BTreeMap<String, crate::OrderCashLeg>,
    pub evidence_cut: u64,
    pub published_posting_terms: BTreeMap<u64, (PostingTerm, SourceVersion)>,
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
            statement_cash_transactions: BTreeMap::new(),
            fills: BTreeMap::new(),
            orders: BTreeMap::new(),
            order_statements: BTreeMap::new(),
            order_fee_statements: BTreeMap::new(),
            execution_fee_assessments: BTreeMap::new(),
            order_cancellations: BTreeMap::new(),
            attested_total_cash: None,
            attested_available: None,
            attested_hold: None,
            attested_net_liquidation: None,
            attested_cut: None,
            attested_stamp: None,
            attestation_sources: BTreeMap::new(),
            balance_components: BTreeMap::new(),
            balance_component_inventories: Vec::new(),
            account_values: BTreeMap::new(),
            native_account_scopes: BTreeMap::new(),
            issuer_transfer_receipts: BTreeMap::new(),
            custody_movements: BTreeMap::new(),
            issuer_custody_conversions: BTreeMap::new(),
            conflicts: Vec::new(),
            inception_completions: BTreeMap::new(),
            active_inception_completion: None,
            posting_terms: BTreeMap::new(),
            occurrences: BTreeMap::new(),
            occurrence_sources: BTreeMap::new(),
            posting_inputs: BTreeMap::new(),
            fee_posting_inputs: BTreeMap::new(),
            quoted_trades: BTreeMap::new(),
            issuer_trade_quotes: BTreeMap::new(),
            custody_accounts: Vec::new(),
            wallet_trade_postings: BTreeMap::new(),
            market_position_statements: BTreeMap::new(),
            quote_order_commitments: BTreeMap::new(),
            quote_executions: BTreeMap::new(),
            order_cash_legs: BTreeMap::new(),
            evidence_cut: 0,
            published_posting_terms: BTreeMap::new(),
        }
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
            Some(q) => Opt::Some { value: q.amount.clone() },
            None => Opt::None,
        };
        Some(cumulative(&stated_filled, order.terminal, &fill_qtys))
    }

    /// Admission requires explicit source-supported inception coverage. A recent-history
    /// endpoint's EOF or a legacy witnessed opening cannot silently establish this.
    pub fn check_inception_cash(&self) -> Verdict<Q> {
        if !self.conflicts.is_empty() {
            return Verdict::Rejected {
                reason: RejectReason::AccountConflict,
            };
        }
        let Some(completion) = self
            .active_inception_completion
            .and_then(|id| self.inception_completions.get(&id))
        else {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        };
        let covered_cut = Opt::Some {
            value: completion.attestation_cut,
        };
        if completion.sources.is_empty() {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        }
        let attested_cut = match self.attested_cut {
            Some(value) => Opt::Some { value },
            None => Opt::None,
        };
        match check_attestation_binding(&covered_cut, &attested_cut) {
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
        // A new external occurrence after completion changes the history. Later interpretation
        // of an original native record already inside the completed union is different: keep
        // its actual computation receipt, and require that exact original source and effective
        // clock. Its amount and applicable source law are checked separately by View.
        if self
            .postings
            .iter()
            .any(|(id, posting)| posting.cut > completion.first_received_cut
                && !self.posting_inputs.get(id).is_some_and(|inputs| {
                    let Some(at) = inputs.effective_at.as_ref() else { return false; };
                    let Some(stamp) = self.attested_stamp else { return false; };
                    if posting.effective_at.as_ref() != Some(at)
                        || crate::terms::utc_from_wall_ns(stamp.wall_ns).strictly_before(at) { return false; }
                    self.occurrence_sources.get(&inputs.occurrence_id).is_some_and(|sources|
                        sources.iter().any(|source| source.record_id == inputs.record_id
                            && source.source.source.id().registry() == b"venue-frame"
                            && source.source_observed_cut <= completion.first_received_cut
                            && completion.sources.contains(&source.source)))
                }))
        {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        }
        let amounts: Vec<Q> = self.postings.values().map(|p| p.amount.clone()).collect();
        let attested = match &self.attested_total_cash {
            Some(value) => Opt::Some {
                value: value.clone(),
            },
            None => Opt::None,
        };
        check_conservation(
            Coordinate::Cash,
            &completion.required,
            &completion.observed,
            &amounts,
            &attested,
            !self.conflicts.is_empty(),
        )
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

/// Operator authorization word governing live trading exposure (monotone-tightening across
/// restarts: a subsequent authorization can tighten the bound or restrict venues, never weaken).
#[derive(Clone)]
pub struct WordState {
    pub bound_asset: Asset,
    pub bound_loss: Q,
    pub acting: Vec<String>,
    pub started_cut: u64,
    pub started_stamp: Stamp,
}

/// Active worst-case cash & loss reserve held against an open, unproven, or filled-awaiting-balance
/// submitted order.
#[derive(Clone)]
pub struct Reserve {
    pub client_order_id: String,
    pub origin: String,
    pub account: String,
    pub asset: Asset,
    pub worst_debit: Q,
    pub original_debit: Q,
    pub worst_loss: Q,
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
    /// Original record location, distinct from the information cut used by the prediction.
    pub record_cut: u64,
    pub cut: u64,
    pub model_training_cut: u64,
    pub weights_sha256: [u8; 32],
    pub listing: Agreement,
    pub probabilities: Vec<Q>,
    pub stamp: Stamp,
}

/// One canonical world view folded from events.
#[derive(Default, Clone)]
pub struct View {
    cut: u64,
    last_stamp: Option<Stamp>,
    listings: BTreeMap<Key, Listing>,
    agreements: BTreeMap<Key, AgreementEntry>,
    pub(crate) agreement_term_revisions: BTreeMap<Key, Vec<crate::AgreementTermsRevision>>,
    pub(crate) agreement_term_histories: Vec<crate::AgreementTermsHistory>,
    pub(crate) agreement_term_observations: BTreeMap<Key, Vec<crate::AgreementTermsObservationRecord>>,
    /// Source-attributed, effective-dated venue terms loaded from `rows/sources/*.json` or tape,
    /// keyed by `(origin, term_id)`.
    venue_terms: BTreeMap<(String, String), VenueTermRecord>,
    venue_term_records: BTreeMap<(String, String), Vec<Mag>>,
    liquidity_reservations: BTreeMap<ReserveKey, crate::liquidity::RecordedLiquidityReservation>,
    liquidity_reservation_conflicts: BTreeSet<ReserveKey>,
    liquidity_dispatches: BTreeMap<ReserveKey, Vec<(u64, DispatchOutcome)>>,
    /// Per-socket-connection L2 books indexed by `(origin, listing_key, stream_id)`.
    /// Deltas apply strictly within one connection's sequence and never merge across sockets.
    socket_books: BTreeMap<SocketBookKey, Book>,
    /// Coherent published L2 book per `(origin, listing_key)`, always a whole copy of the freshest
    /// valid per-socket book (switching via coherent replacement).
    full_books: BTreeMap<BookKey, Book>,
    top_quotes: BTreeMap<BookKey, TopQuote>,
    origin_epoch: BTreeMap<String, u64>,
    maintenance_active: BTreeMap<String, bool>,
    payout_fixes: BTreeMap<Key, PayoutFix>,
    stream_ticks: BTreeMap<StreamTickKey, StreamTickState>,
    official_releases: BTreeMap<ReleaseKey, OfficialReleaseState>,
    lifecycle_signals: BTreeMap<Key, Vec<LifecycleRecord>>,
    clock_truths: BTreeMap<Key, ClockTruth>,
    accounts: BTreeMap<AccountKey, AccountLedger>,
    pub(crate) account_statements: BTreeMap<(String, String), Vec<crate::StatementRecord>>,
    pub(crate) account_order_inventories: BTreeMap<(String, String), Vec<crate::OrderInventoryRecord>>,
    account_positions: BTreeMap<(String, String), AccountPositions>,
    open_rfqs: BTreeMap<(String, String), RfqRecord>,
    source_lineages: BTreeMap<Key, SourceLineage>,
    source_texts: BTreeMap<(Key, Vec<u8>), std::sync::Arc<crate::source_text::ExtractedSourceText>>,
    word: Option<WordState>,
    open_reserves: BTreeMap<ReserveKey, Reserve>,
    order_posting_closures: BTreeMap<ReserveKey, OrderPostingClosure>,
    /// Map `(origin, account, exchange_order_id) -> client_order_id` populated from order statuses
    /// so late exchange fills and cancel-relief checks resolve their custody reserve deterministically.
    order_id_to_client: BTreeMap<(String, String, String), String>,
    /// Conservative sentinel retaining `(asset, worst_loss)` for orders released on an observed
    /// terminal zero-fill status; if a late exchange `Fill` arrives afterward (e.g. Kalshi
    /// terminal-before-fills ordering), its `worst_loss` is immediately promoted to
    /// `committed_filled_loss` so `--word` exposure can never leak.
    released_zero_fill_reserves: BTreeMap<ReserveKey, (Asset, Q)>,
    /// Cumulative worst-case loss committed by filled orders that already exited `open_reserves`,
    /// preserving the `--word` loss bound across terminal fills and restarts.
    committed_filled_loss: BTreeMap<ReserveKey, (Asset, Q)>,
    /// Realized fee/funding/liquidation/settlement losses accrued since `word.started_cut`, keyed
    /// by `asset_key` (never double-counting open or unresolved filled order reserves).
    realized_losses: BTreeMap<Key, Q>,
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

    pub fn last_stamp(&self) -> Option<Stamp> {
        self.last_stamp
    }

    /// Current deterministic UTC instant from the latest non-zero tape receipt stamp in `View`.
    pub fn current_utc(&self) -> Option<UtcInstant> {
        self.last_stamp
            .filter(|s| s.wall_ns > 0)
            .map(|s| utc_from_wall_ns(s.wall_ns))
    }

    /// Original effective-dated parameters applicable to an occurrence. A later snapshot does
    /// not establish the interval before the first stated revision, and conflicting native
    /// versions cannot be selected by their receipt order.
    pub fn agreement_terms_revision_at(&self, agreement: &Agreement, at: &UtcInstant)
        -> Option<&crate::AgreementTermsRevision>
    {
        let revisions = self.agreement_term_revisions.get(&scoped_key(agreement.id()))?;
        let mut selected: Option<&crate::AgreementTermsRevision> = None;
        for revision in revisions {
            if revision.record_id.is_empty() || revisions.iter().any(|other|
                other.record_id == revision.record_id
                    && (other.effective_at != revision.effective_at || other.params != revision.params)) {
                return None;
            }
            if at.strictly_before(&revision.effective_at) { continue; }
            match selected {
                Some(previous) if previous.effective_at == revision.effective_at => {
                    if previous.params != revision.params { return None; }
                }
                Some(previous) if revision.effective_at.strictly_before(&previous.effective_at) => {}
                Some(_) | None => { selected = Some(revision); }
            }
        }
        selected.filter(|revision| self.has_retained_source(&revision.source))
    }

    pub fn agreement_term_parameters_at(&self, agreement: &Agreement, at: &UtcInstant) -> Option<&[Param]> {
        self.agreement_terms_revision_at(agreement, at).map(|revision| revision.params.as_slice())
    }

    pub fn agreement_term_parameter_names(&self, agreement: &Agreement) -> Vec<Quantity> {
        let mut names = Vec::new();
        if let Some(revisions) = self.agreement_term_revisions.get(&scoped_key(agreement.id())) {
            for parameter in revisions.iter().flat_map(|revision| &revision.params) {
                if !names.contains(&parameter.quantity) { names.push(parameter.quantity.clone()); }
            }
        }
        if let Some(records) = self.agreement_term_observations.get(&scoped_key(agreement.id())) {
            for parameter in records.iter().flat_map(|record| &record.observation.params) {
                if !names.contains(&parameter.quantity) { names.push(parameter.quantity.clone()); }
            }
        }
        names
    }

    /// Direct source parameters from the listing and terms on that same agreement. This does
    /// not flatten inheritance; conflicting observations remain available to the selector.
    pub fn agreement_parameters(&self, agreement: &Agreement) -> Vec<&Param> {
        let key = scoped_key(agreement.id());
        let mut parameters = Vec::new();
        if let Some(listing) = self.listings.get(&key) {
            parameters.extend(listing.params.iter());
        }
        if let Some(entry) = self.agreements.get(&key) {
            for parameter in &entry.params {
                if !parameters.contains(&parameter) { parameters.push(parameter); }
            }
        }
        parameters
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

    /// Exact governing version retained on this replay, including superseded versions needed
    /// to evaluate historical postings. A digest-only `SourceServed` event cannot establish it.
    pub fn retained_source(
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

    pub fn has_retained_source(&self, version: &SourceVersion) -> bool {
        self.retained_source(version).is_some()
    }

    pub fn source_text(&self, version: &SourceVersion) -> Option<&std::sync::Arc<crate::source_text::ExtractedSourceText>> {
        self.source_texts.get(&(scoped_key(version.source.id()), version.digest.bytes().to_vec()))
    }

    /// Explicit slow source preparation, separate from `apply` and every financial check.
    /// The exact original version and extractor text digest remain available to consumers.
    pub fn prepare_source_texts(&mut self) -> Result<usize, crate::source_text::PdfError> {
        let mut prepared = Vec::new();
        for lineage in self.source_lineages.values() {
            for revision in &lineage.revisions {
                let Some(document) = revision.body.as_ref() else { continue; };
                if document.bytes().get(..5) != Some(b"%PDF-") || self.source_text(&revision.version).is_some() { continue; }
                prepared.push(crate::source_text::ExtractedSourceText::from_pdf(document)?);
            }
        }
        let count = prepared.len();
        for binding in prepared {
            let version = binding.original();
            self.source_texts.insert((scoped_key(version.source.id()), version.digest.bytes().to_vec()), std::sync::Arc::new(binding));
        }
        Ok(count)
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
        self.advance_clock(cut, stamp);
        let rec_mag = Mag::from_u64(cut);

        match event {
            Event::AccountStatement { origin, account, statement } => {
                self.record_account_statement(origin, account, statement, cut, stamp);
            }
            Event::OrderInventory { origin, account, inventory } => {
                let records = self.account_order_inventories.entry((origin.clone(), account.clone())).or_default();
                if !records.iter().any(|record| record.inventory == **inventory) {
                    records.push(crate::OrderInventoryRecord { inventory: inventory.as_ref().clone(),
                        received_cut: cut, received_stamp: stamp });
                }
            }
            Event::ListingDeclared {
                listing,
                constituting_source,
                params,
                legs,
            } => {
                let key = scoped_key(listing.id());
                match self.listings.get_mut(&key) {
                    Some(existing) => {
                        let changed = existing.constituting_source != *constituting_source
                            || params.iter().any(|p| {
                                !existing
                                    .params
                                    .iter()
                                    .any(|o| o.quantity == p.quantity && o.value == p.value)
                            })
                            || (!legs.is_empty() && existing.legs != *legs);
                        existing.constituting_source = constituting_source.clone();
                        upsert_params(&mut existing.params, params);
                        if !legs.is_empty() {
                            existing.legs = legs.clone();
                        }
                        if changed {
                            push_unique_record(&mut existing.records, rec_mag);
                        }
                    }
                    None => {
                        let mut deduped = Vec::new();
                        upsert_params(&mut deduped, params);
                        self.listings.insert(
                            key,
                            Listing {
                                agreement: listing.clone(),
                                constituting_source: constituting_source.clone(),
                                params: deduped,
                                legs: legs.clone(),
                                records: vec![rec_mag],
                                obligations: Vec::new(),
                            },
                        );
                    }
                }
            }
            Event::AgreementTerms { agreement, params } => {
                let key = scoped_key(agreement.id());
                let entry = self.agreements.entry(key).or_default();
                let changed = params.iter().any(|p| {
                    !entry
                        .params
                        .iter()
                        .any(|o| o.quantity == p.quantity && o.value == p.value)
                });
                upsert_params(&mut entry.params, params);
                if changed || entry.records.is_empty() {
                    push_unique_record(&mut entry.records, rec_mag);
                }
            }
            Event::AgreementTermsRevision { agreement, revision } => {
                let revisions = self.agreement_term_revisions.entry(scoped_key(agreement.id())).or_default();
                if !revisions.contains(revision.as_ref()) { revisions.push(revision.as_ref().clone()); }
            }
            Event::AgreementTermsObservation { agreement, observation } => {
                let records = self.agreement_term_observations.entry(scoped_key(agreement.id())).or_default();
                let record = crate::AgreementTermsObservationRecord {
                    observation: observation.as_ref().clone(), cut, stamp,
                };
                if !records.contains(&record) { records.push(record); }
            }
            Event::AgreementTermsHistory(history) => {
                if !self.agreement_term_histories.contains(history.as_ref()) {
                    self.agreement_term_histories.push(history.as_ref().clone());
                }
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
                let clean_bids = clean_and_sort_levels(bids, true);
                let clean_asks = clean_and_sort_levels(asks, false);
                match extent {
                    BookExtent::Full => {
                        let skey = (origin.clone(), listing_key, *stream_id);
                        let accept = match self.socket_books.get(&skey) {
                            Some(cur) if cur.epoch == epoch => match (cur.last_sequence, *sequence)
                            {
                                (Some(old), Some(new)) => new >= old,
                                (Some(_), None) => false,
                                (None, _) => true,
                            },
                            Some(_) | None => true,
                        };
                        if accept {
                            let book = Book {
                                origin: origin.clone(),
                                stream_id: *stream_id,
                                listing: listing.clone(),
                                extent: BookExtent::Full,
                                bids: clean_bids,
                                asks: clean_asks,
                                last_sequence: *sequence,
                                epoch,
                                updated_at: stamp,
                                cut,
                                records: vec![rec_mag.clone()],
                            };
                            self.socket_books.insert(skey, book.clone());
                            self.full_books.insert(key, book);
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
                                    origin: origin.clone(),
                                    listing: listing.clone(),
                                    bids: clean_bids,
                                    asks: clean_asks,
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
                let listing_key = scoped_key(listing.id());
                let key = (origin.clone(), listing_key.clone());
                let skey = (origin.clone(), listing_key.clone(), *stream_id);
                let epoch = self.epoch_of(origin);
                let mut invalidated = false;
                let mut updated_book: Option<Book> = None;
                if let Some(book) = self.socket_books.get_mut(&skey) {
                    if book.epoch == epoch {
                        match (book.last_sequence, *sequence) {
                            (Some(old), Some(new)) => match new.cmp(&old) {
                                std::cmp::Ordering::Greater => {
                                    if book.apply_updates(updates) {
                                        book.last_sequence = Some(new);
                                        book.updated_at = stamp;
                                        book.cut = cut;
                                        push_unique_record(&mut book.records, rec_mag.clone());
                                        updated_book = Some(book.clone());
                                    } else {
                                        invalidated = true;
                                    }
                                }
                                std::cmp::Ordering::Less | std::cmp::Ordering::Equal => {}
                            },
                            (Some(_), None) => {}
                            (None, seq_opt) => {
                                if book.apply_updates(updates) {
                                    book.last_sequence = seq_opt;
                                    book.updated_at = stamp;
                                    book.cut = cut;
                                    push_unique_record(&mut book.records, rec_mag.clone());
                                    updated_book = Some(book.clone());
                                } else {
                                    invalidated = true;
                                }
                            }
                        }
                    } else {
                        invalidated = true;
                    }
                }
                if let Some(book) = updated_book {
                    self.full_books.insert(key, book);
                } else if invalidated {
                    self.socket_books.remove(&skey);
                    let was_active = self
                        .full_books
                        .get(&key)
                        .is_some_and(|b| b.stream_id == *stream_id);
                    if was_active {
                        let replacement = self
                            .socket_books
                            .iter()
                            .filter(|((o, lk, _), b)| {
                                o == origin && lk == &listing_key && b.epoch == epoch
                            })
                            .max_by_key(|(_, b)| b.cut)
                            .map(|(_, b)| b.clone());
                        match replacement {
                            Some(fallback) => {
                                self.full_books.insert(key, fallback);
                            }
                            None => {
                                self.full_books.remove(&key);
                            }
                        }
                    }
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
            } => {
                let rkey = (origin.clone(), rfq_id.clone());
                match action {
                    RfqAction::Deleted | RfqAction::QuoteExecuted => {
                        self.open_rfqs.remove(&rkey);
                    }
                    RfqAction::Created | RfqAction::QuoteCreated | RfqAction::QuoteAccepted => {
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
                        if existing.records.last() != Some(&rec_mag) {
                            existing.records.push(rec_mag.clone());
                        }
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
                                records: vec![rec_mag.clone()],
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
                    if existing.records.last() != Some(&rec_mag) {
                        existing.records.push(rec_mag.clone());
                    }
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
                if matches!(
                    kind,
                    LifecycleKind::Halted | LifecycleKind::Closed | LifecycleKind::Finalized
                ) {
                    self.socket_books
                        .retain(|(o, lk, _), _| !(o == origin && lk == &key));
                    self.full_books
                        .retain(|(o, lk), _| !(o == origin && lk == &key));
                    self.top_quotes
                        .retain(|(o, lk), _| !(o == origin && lk == &key));
                }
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
            } => {
                let asset_key = scoped_key(asset.id());
                let key = (origin.clone(), account.clone(), asset_key.clone());
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
                if ledger.attested_stamp.is_some_and(|previous| previous.wall_ns > stamp.wall_ns) {
                    return;
                }
                if let Some(v) = total_cash {
                    ledger.attested_total_cash = Some(v.clone());
                }
                if let Some(v) = available {
                    ledger.attested_available = Some(v.clone());
                }
                if let Some(v) = hold {
                    ledger.attested_hold = Some(v.clone());
                }
                if let Some(v) = net_liquidation {
                    ledger.attested_net_liquidation = Some(v.clone());
                }
                ledger.attested_cut = Some(cut);
                ledger.attested_stamp = Some(stamp);

                // A later balance receipt does not prove that the order's fills, fees, and
                // adjustments are complete. Only OrderPostingClosure can release its reserve.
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
                            },
                        );
                        // Accrue realized loss-bearing cash postings occurring on or after the
                        // active `--word` authorization window into bucket 4 (`realized_loss`).
                        // When `effective_at` is present, gate on `effective_at >= started_stamp`
                        // so pre-word historical backfills never falsely drain live `--word` room.
                        if let Some(ref w) = self.word {
                            let started_ns =
                                Int::of(Sign::Pos, Mag::from_u64(w.started_stamp.wall_ns));
                            let in_window = match effective_at {
                                Some(ts) => {
                                    !matches!(ts.ticks_ns().compare(&started_ns), Cmp::Less)
                                }
                                None => cut >= w.started_cut,
                            };
                            let origin_acting = w.acting.iter().any(|o| o == origin);
                            if in_window
                                && origin_acting
                                && scoped_key(asset.id()) == scoped_key(w.bound_asset.id())
                                && amount.is_negative()
                                && matches!(
                                    kind.as_str(),
                                    "fee"
                                        | "fill_fee"
                                        | "trade_fee"
                                        | "deposit_fee"
                                        | "commission"
                                        | "funding"
                                        | "interest"
                                        | "liquidation"
                                        | "realized_loss"
                                        | "variation_margin"
                                        | "settlement_debit"
                                        | "realized_pnl"
                                        | "position_resolution"
                                )
                            {
                                let akey = scoped_key(asset.id());
                                let prev = match self.realized_losses.get(&akey) {
                                    Some(q) => q.clone(),
                                    None => Q::zero(),
                                };
                                self.realized_losses.insert(akey, prev.add(&amount.neg()));
                            }
                        }
                    }
                }
            }
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact,
            } => {
                self.apply_account_fact(origin, account, asset, fact, cut, stamp);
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
                price,
                qty,
                fee,
            } => {
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
                match ledger.fills.get(trade_id) {
                    Some(existing) => {
                        if existing.qty != *qty || existing.price != *price || existing.fee != *fee
                            || existing.order_id != *order_id || existing.listing != *listing
                            || existing.side != *side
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
                                price: price.clone(),
                                qty: qty.clone(),
                                fee: fee.clone(),
                                cut,
                            },
                        );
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
                            let cid = self.order_id_to_client.get(&okey).cloned().or_else(|| {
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
            Event::OrderState {
                origin,
                account,
                asset,
                listing,
                order_id,
                client_order_id,
                side,
                context,
                limit,
                size,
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
                if !resolved_cid.is_empty()
                    && self.order_id_to_client.iter().any(|((known_origin, known_account, native), client)| {
                        known_origin == origin && known_account == account
                            && ((native == order_id && client != &resolved_cid)
                                || (native != order_id && client == &resolved_cid))
                    })
                {
                    ledger.conflicts.push("conflicting native/client order identity".to_owned());
                    return;
                }
                let mut native_size = size.clone();
                let mut native_filled = filled.clone();
                let mut previous_lower_bound = ledger.orders.get(order_id)
                    .and_then(|previous| previous.stated_filled_lower_bound.clone());
                if let Some(previous) = ledger.orders.get(order_id) {
                    if !previous.listing.id().code().is_empty() && !listing.id().code().is_empty()
                        && previous.listing != *listing {
                        ledger.conflicts.push("conflicting native order listing".to_owned());
                        return;
                    }
                    let mut previous_filled = previous.filled.clone();
                    if listing.id().code().is_empty() {
                        let unbound = crate::OrderSize::for_listing(Q::zero(), listing).unit;
                        if native_size.unit == unbound { native_size.unit = previous.size.unit.clone(); }
                        if let Some(quantity) = &mut native_filled {
                            if quantity.unit == unbound {
                                quantity.unit = match &previous.filled {
                                    Some(prior) => prior.unit.clone(),
                                    None => previous.size.unit.clone(),
                                };
                            }
                        }
                    } else if previous.listing.id().code().is_empty()
                        && previous.listing.id().registry() == listing.id().registry() {
                        // A partial native create response can name the order and contract
                        // count before its listing arrives. Resolve only that canonical
                        // unbound contract unit through the same native order's first explicit
                        // listing. A stated asset unit is never relabeled as a contract unit.
                        let unbound = crate::OrderSize::for_listing(Q::zero(), &previous.listing).unit;
                        let bound = crate::OrderSize::for_listing(Q::zero(), listing).unit;
                        if native_filled.as_ref().is_some_and(|quantity| quantity.unit == bound) {
                            if let Some(quantity) = &mut previous_filled {
                                if quantity.unit == unbound { quantity.unit = bound.clone(); }
                            }
                            if let Some((quantity, _)) = &mut previous_lower_bound {
                                if quantity.unit == unbound { quantity.unit = bound; }
                            }
                        }
                    }
                    if previous_filled.as_ref().zip(native_filled.as_ref())
                        .is_some_and(|(prior, current)| prior.unit != current.unit) {
                        ledger.conflicts.push("conflicting native executed quantity unit".to_owned());
                        return;
                    }
                }
                let size = &native_size;
                let filled = &native_filled;
                // Monotonic progression: never regress a terminal order back to non-terminal or
                // reduce cumulative filled quantity on stale polls. A terminal cancellation
                // that omits cumulative fills cannot turn an earlier count into a final count.
                // Its reduced quantity is not evidence of complete create/amend lineage.
                let cancellation_known = ledger.order_cancellations.contains_key(order_id);
                let stated_filled_lower_bound = match (previous_lower_bound, filled) {
                    (Some((prior, at)), Some(current))
                        if !matches!(current.amount.compare(&prior.amount), Cmp::Greater) =>
                    {
                        Some((prior, at))
                    }
                    (_, Some(current)) => Some((current.clone(), cut)),
                    (prior, None) => prior,
                };
                let (
                    accept_state,
                    effective_filled,
                    effective_listing,
                    effective_side,
                    effective_limit,
                    effective_size,
                ) = match ledger.orders.get(order_id) {
                    Some(prev) => {
                        let is_v2_cancel_ack =
                            *terminal && status == "canceled" && filled.is_none();
                        if prev.terminal && !*terminal {
                            (
                                false,
                                filled.clone(),
                                listing.clone(),
                                *side,
                                limit.clone(),
                                size.clone(),
                            )
                        } else if is_v2_cancel_ack {
                            (
                                true,
                                None,
                                prev.listing.clone(),
                                prev.side,
                                prev.limit.clone(),
                                prev.size.clone(),
                            )
                        } else {
                            let ok = match (&prev.filled, filled) {
                                (Some(pf), Some(nf)) => !matches!(nf.amount.compare(&pf.amount), Cmp::Less),
                                (Some(_), None) => false,
                                (None, _) => true,
                            };
                            let eff_listing = if listing.id().code().is_empty() {
                                prev.listing.clone()
                            } else {
                                listing.clone()
                            };
                            let eff_limit = if limit.is_zero() && !prev.limit.is_zero() {
                                prev.limit.clone()
                            } else {
                                limit.clone()
                            };
                            (
                                ok,
                                filled.clone(),
                                eff_listing,
                                *side,
                                eff_limit,
                                size.clone(),
                            )
                        }
                    }
                    None => (
                        true,
                        filled.clone(),
                        listing.clone(),
                        *side,
                        limit.clone(),
                        size.clone(),
                    ),
                };
                if !accept_state {
                    if let Some(previous) = ledger.orders.get_mut(order_id) {
                        previous.stated_filled_lower_bound = stated_filled_lower_bound.clone();
                    }
                }
                if accept_state {
                    let (effective_context, context_cut) = if context.is_empty() {
                        match ledger.orders.get(order_id) {
                            Some(previous) => (previous.context.clone(), previous.context_cut),
                            None => (Vec::new(), None),
                        }
                    } else { (context.clone(), Some(cut)) };
                    ledger.orders.insert(
                        order_id.clone(),
                        OrderRecord {
                            order_id: order_id.clone(),
                            client_order_id: resolved_cid.clone(),
                            listing: effective_listing,
                            side: effective_side,
                            context: effective_context,
                            context_cut,
                            limit: effective_limit,
                            size: effective_size,
                            filled: if cancellation_known && !*terminal {
                                None
                            } else {
                                effective_filled.clone()
                            },
                            stated_filled_lower_bound,
                            terminal: *terminal || cancellation_known,
                            status: if cancellation_known {
                                "canceled".to_owned()
                            } else {
                                status.clone()
                            },
                            cut,
                        },
                    );
                    if !resolved_cid.is_empty() {
                        self.order_id_to_client.insert(
                            (origin.clone(), account.clone(), order_id.clone()),
                            resolved_cid.clone(),
                        );
                    }
                    if (*terminal || cancellation_known) && !resolved_cid.is_empty() {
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
                    self.socket_books.retain(|(o, _, _), _| o != origin);
                    self.full_books.retain(|(o, _), _| o != origin);
                    self.top_quotes.retain(|(o, _), _| o != origin);
                }
            }
            Event::WordStated {
                bound_asset,
                bound_loss,
                acting,
            } => {
                // Monotone across restarts: first valid authorization establishes the run's word;
                // any subsequent `--word` on the same asset can ONLY tighten `bound_loss` via
                // `#![no_std]` `exact::funding::tighten_loss_bound` and restrict `acting`, NEVER
                // weaken the active bound or reset exposure.
                if bound_loss.is_positive() && !acting.is_empty() {
                    match &mut self.word {
                        None => {
                            self.word = Some(WordState {
                                bound_asset: bound_asset.clone(),
                                bound_loss: bound_loss.clone(),
                                acting: acting.clone(),
                                started_cut: cut,
                                started_stamp: stamp,
                            });
                        }
                        Some(existing)
                            if scoped_key(existing.bound_asset.id())
                                == scoped_key(bound_asset.id()) =>
                        {
                            if let Opt::Some { value: tightened } =
                                tighten_loss_bound(&existing.bound_loss, bound_loss)
                            {
                                existing.bound_loss = tightened;
                            }
                            existing
                                .acting
                                .retain(|o| acting.iter().any(|next| next == o));
                        }
                        Some(_) => {}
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
            } => {
                if client_order_id.is_empty()
                    || worst_debit.is_negative()
                    || worst_loss.is_negative()
                {
                    return;
                }
                let rkey = (origin.clone(), account.clone(), client_order_id.clone());
                if !self.open_reserves.contains_key(&rkey)
                    && !self.committed_filled_loss.contains_key(&rkey)
                    && !self.released_zero_fill_reserves.contains_key(&rkey)
                {
                    self.open_reserves.insert(
                        rkey,
                        Reserve {
                            client_order_id: client_order_id.clone(),
                            origin: origin.clone(),
                            account: account.clone(),
                            asset: asset.clone(),
                            worst_debit: worst_debit.clone(),
                            original_debit: worst_debit.clone(),
                            worst_loss: worst_loss.clone(),
                            dispatch_status: None,
                            terminal_filled_cut: None,
                        },
                    );
                }
            }
            Event::OrderDispatched {
                client_order_id,
                origin,
                account,
                outcome,
            } => {
                let rkey = (origin.clone(), account.clone(), client_order_id.clone());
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
                weights_sha256,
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
                    record_cut: cut,
                    cut: *issued_cut,
                    model_training_cut: *model_training_cut,
                    weights_sha256: *weights_sha256,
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
        | Event::OrderSubmitted {
            origin, account, ..
        } = event
        {
            self.refresh_account_reserves(origin, account);
        }
        if let Event::SourceServed { .. } = event {
            let accounts: BTreeSet<_> = self
                .order_posting_closures
                .keys()
                .map(|(origin, account, _)| (origin.clone(), account.clone()))
                .collect();
            for (origin, account) in accounts {
                self.refresh_account_reserves(&origin, &account);
            }
        }
    }

    /// Combine the native declaration with terms stated on that same agreement, then traverse
    /// stated parents by FIFO BFS. Same-agreement disagreements remain visible; only parent
    /// inheritance follows listing -> direct parent -> grandparent precedence.
    fn resolved_listing(&self, raw: &Listing) -> Listing {
        let mut out = raw.clone();
        let mut obligations: Vec<ObligationKind> = Vec::new();
        let mut queue: VecDeque<Agreement> = VecDeque::new();
        let native_key = scoped_key(raw.agreement.id());
        if let Some(entry) = self.agreements.get(&native_key) {
            for record in &entry.records {
                push_unique_record(&mut out.records, record.clone());
            }
            for parameter in &entry.params {
                if !out.params.iter().any(|existing| {
                    existing.quantity == parameter.quantity && existing.value == parameter.value
                }) {
                    out.params.push(parameter.clone());
                }
            }
        }
        for p in &out.params {
            if let ParamValue::Agreement { agreement } = &p.value {
                queue.push_back(agreement.clone());
            }
        }
        let mut visited: Vec<Key> = vec![native_key];
        while let Some(parent) = queue.pop_front() {
            let pk = scoped_key(parent.id());
            if visited.iter().any(|k| k == &pk) {
                continue;
            }
            visited.push(pk.clone());
            if let Some(entry) = self.agreements.get(&pk) {
                for r in &entry.records {
                    push_unique_record(&mut out.records, r.clone());
                }
                for p in &entry.params {
                    if let ParamValue::Agreement { agreement } = &p.value {
                        queue.push_back(agreement.clone());
                    }
                    if !out.params.iter().any(|old| old.quantity == p.quantity) {
                        out.params.push(p.clone());
                    }
                }
            } else if let Some(parent_listing) = self.listings.get(&pk) {
                for r in &parent_listing.records {
                    push_unique_record(&mut out.records, r.clone());
                }
                for p in &parent_listing.params {
                    if let ParamValue::Agreement { agreement } = &p.value {
                        queue.push_back(agreement.clone());
                    }
                    if !out.params.iter().any(|old| old.quantity == p.quantity) {
                        out.params.push(p.clone());
                    }
                }
            } else {
                let ob = ObligationKind::ParentAgreementMissing { agreement: parent };
                if !obligations.contains(&ob) {
                    obligations.push(ob);
                }
            }
        }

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
        for raw in self.listings.values() {
            let resolved = self.resolved_listing(raw);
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

    pub fn listings(&self) -> Vec<Listing> {
        self.listings_iter().collect()
    }

    /// Resolve every declaration without retaining a second copy of the complete inherited
    /// source universe. The order and resolved values are the same as `listings()`.
    pub fn listings_iter(&self) -> impl Iterator<Item = Listing> + '_ {
        self.listings
            .values()
            .map(|l| self.resolved_listing(l))
    }

    pub fn listing(&self, agreement: &Agreement) -> Option<Listing> {
        self.listings
            .get(&scoped_key(agreement.id()))
            .map(|l| self.resolved_listing(l))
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

    pub fn lifecycle_signals(&self) -> &BTreeMap<Key, Vec<LifecycleRecord>> {
        &self.lifecycle_signals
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
        stamp: Stamp,
    ) {
        let source_observed_cut = if let AccountFact::OccurrenceSource { source, .. } = fact {
            match self.source_lineage(&source.source).and_then(|lineage| lineage.revisions.iter()
                .filter(|revision| revision.version == *source && revision.has_body())
                .map(|revision| revision.observed_cut).min()) { Some(source_cut) => source_cut, None => cut }
        } else { cut };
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
            AccountFact::ExecutionFeeAssessment { assessment } => {
                let previous = ledger.execution_fee_assessments.entry(assessment.posting_id.clone()).or_default();
                if previous.iter().any(|(known, _)| known != assessment.as_ref()) {
                    ledger.conflicts.push("conflicting native execution fee assessment".to_owned());
                }
                if !previous.iter().any(|(known, _)| known == assessment.as_ref()) {
                    previous.push((assessment.as_ref().clone(), cut));
                }
            }
            AccountFact::CustodyMovement { movement } => {
                match ledger.custody_movements.get(&movement.posting_id) {
                    Some(previous) if previous != movement.as_ref() =>
                        ledger.conflicts.push("conflicting native custody movement".to_owned()),
                    Some(_) => {}
                    None => { ledger.custody_movements.insert(movement.posting_id.clone(), movement.as_ref().clone()); }
                }
            }
            AccountFact::IssuerCustodyConversion { receipt } => {
                match ledger.issuer_custody_conversions.get(&receipt.record_id) {
                    Some(previous) if previous != receipt.as_ref() =>
                        ledger.conflicts.push("conflicting issuer custody conversion".to_owned()),
                    Some(_) => {}
                    None => { ledger.issuer_custody_conversions.insert(receipt.record_id.clone(), receipt.as_ref().clone()); }
                }
            }
            AccountFact::BalanceComponentInventory { inventory } => {
                if ledger.balance_component_inventories.iter().any(|(previous, _, _)|
                    previous.occurrence_id == inventory.occurrence_id && previous != inventory.as_ref()) {
                    ledger.conflicts.push("conflicting native balance inventory".to_owned());
                } else if !ledger.balance_component_inventories.iter().any(|(previous, previous_cut, previous_stamp)|
                    previous.occurrence_id == inventory.occurrence_id && *previous_cut == cut && *previous_stamp == stamp) {
                    ledger.balance_component_inventories.push((inventory.as_ref().clone(), cut, stamp));
                }
            }
            AccountFact::NativeAccountScope { scope } => {
                match ledger.native_account_scopes.get(&scope.occurrence_id) {
                    Some(previous) if previous != scope.as_ref() =>
                        ledger.conflicts.push("conflicting native account scope".to_owned()),
                    Some(_) => {}
                    None => { ledger.native_account_scopes.insert(scope.occurrence_id, scope.as_ref().clone()); }
                }
            }
            AccountFact::IssuerTransferReceipt { receipt } => {
                match ledger.issuer_transfer_receipts.get(&receipt.record_id) {
                    Some(previous) if previous != receipt.as_ref() =>
                        ledger.conflicts.push("conflicting issuer transfer receipt".to_owned()),
                    Some(_) => {}
                    None => { ledger.issuer_transfer_receipts.insert(receipt.record_id.clone(), receipt.as_ref().clone()); }
                }
            }
            AccountFact::ValueAttestation { value } => {
                match ledger.account_values.get(&value.occurrence_id) {
                    Some(previous) if previous != value.as_ref() =>
                        ledger.conflicts.push("conflicting native account value".to_owned()),
                    Some(_) => {}
                    None => { ledger.account_values.insert(value.occurrence_id, value.as_ref().clone()); }
                }
            }
            AccountFact::BalanceComponent { component } => {
                let records = ledger.balance_components.entry(scoped_key(component.component.id())).or_default();
                if records.iter().any(|record| record.component.occurrence_id == component.occurrence_id
                    && record.component != **component) {
                    ledger.conflicts.push("conflicting native balance component".to_owned());
                } else if !records.iter().any(|record| record.component.occurrence_id == component.occurrence_id
                    && record.cut == cut && record.stamp == stamp) {
                    records.push(BalanceComponentRecord { component: component.as_ref().clone(), cut, stamp });
                }
            }
            AccountFact::StatementCashTransaction { transaction } => {
                let records = ledger.statement_cash_transactions.entry(transaction.posting_id.clone()).or_default();
                if records.iter().any(|(known, _)| !known.same_native_transaction(transaction)) {
                    ledger.conflicts.push("conflicting native statement cash transaction".to_owned());
                }
                if !records.iter().any(|(known, _)| known == transaction.as_ref()) {
                    records.push((transaction.as_ref().clone(), cut));
                }
            }
            AccountFact::OrderFeeStatement { statement } => {
                let records = ledger.order_fee_statements.entry(statement.order_id.clone()).or_default();
                match records.iter().find(|(known, _)| known.occurrence_id == statement.occurrence_id) {
                    Some((known, _)) if known != statement.as_ref() =>
                        ledger.conflicts.push("conflicting native order fee statement".to_owned()),
                    Some(_) => {}
                    None => records.push((statement.as_ref().clone(), cut)),
                }
            }
            AccountFact::CustodyAccount { identity } => {
                if !ledger.custody_accounts.contains(identity.as_ref()) { ledger.custody_accounts.push(identity.as_ref().clone()); }
            }
            AccountFact::QuoteOrderCommitment { commitment } => {
                match ledger.quote_order_commitments.get(&commitment.order_id) {
                    Some(existing) if existing != commitment.as_ref() => ledger.conflicts.push("conflicting native quote-order commitment".to_owned()),
                    Some(_) => {}
                    None => { ledger.quote_order_commitments.insert(commitment.order_id.clone(), commitment.as_ref().clone()); }
                }
            }
            AccountFact::QuoteExecution { execution } => {
                match ledger.quote_executions.get(&execution.record_id) {
                    Some(existing) if existing != execution.as_ref() => ledger.conflicts.push("conflicting native quote execution".to_owned()),
                    Some(_) => {}
                    None => { ledger.quote_executions.insert(execution.record_id.clone(), execution.as_ref().clone()); }
                }
            }
            AccountFact::OrderCashLeg { leg } => {
                match ledger.order_cash_legs.get(&leg.posting_id) {
                    Some(existing) if existing != leg.as_ref() => ledger.conflicts.push("conflicting native order cash member".to_owned()),
                    Some(_) => {}
                    None => { ledger.order_cash_legs.insert(leg.posting_id.clone(), leg.as_ref().clone()); }
                }
            }
            AccountFact::MarketPositionStatement { statement } => {
                match ledger.market_position_statements.get(&statement.record_id) {
                    Some(existing) if existing != statement.as_ref() => ledger.conflicts.push(
                        "conflicting native settled-position statement".to_owned()),
                    Some(_) => {}
                    None => { ledger.market_position_statements.insert(statement.record_id.clone(), statement.as_ref().clone()); }
                }
            }
            AccountFact::IssuerTradeQuote { quote } => {
                match ledger.issuer_trade_quotes.get(&quote.record_id) {
                    Some(existing) if existing != quote.as_ref() => ledger.conflicts.push(
                        "conflicting original issuer trade receipt".to_owned()),
                    Some(_) => {}
                    None => { ledger.issuer_trade_quotes.insert(quote.record_id.clone(), quote.as_ref().clone()); }
                }
            }
            AccountFact::QuotedTrade { trade } => {
                match ledger.quoted_trades.get(&trade.operation_id) {
                    Some(existing) if existing != trade.as_ref() => ledger.conflicts.push(
                        "conflicting quoted retail operation".to_owned()),
                    Some(_) => {}
                    None => { ledger.quoted_trades.insert(trade.operation_id.clone(), trade.as_ref().clone()); }
                }
            }
            AccountFact::WalletTradePosting { posting } => {
                match ledger.wallet_trade_postings.get(&posting.posting_id) {
                    Some(existing) if existing != posting.as_ref() => ledger.conflicts.push(
                        "conflicting wallet operation identity or quote".to_owned()),
                    Some(_) => {}
                    None => { ledger.wallet_trade_postings.insert(posting.posting_id.clone(), posting.as_ref().clone()); }
                }
            }
            AccountFact::FeePostingInputs { posting } => {
                if ledger.fee_posting_inputs.values().any(|prior| {
                    prior.occurrence_id == posting.occurrence_id
                        && prior.posting_id != posting.posting_id
                }) {
                    ledger.conflicts.push("one execution fee occurrence has multiple posting IDs".to_owned());
                    return;
                }
                match ledger.fee_posting_inputs.get(&posting.posting_id) {
                    Some(existing) if existing != posting.as_ref() => ledger.conflicts.push(
                        "conflicting native execution fee inputs".to_owned()),
                    Some(_) => {}
                    None => { ledger.fee_posting_inputs.insert(posting.posting_id.clone(), posting.as_ref().clone()); }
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
                        source_observed_cut,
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
            AccountFact::OrderStatement {
                order_id,
                client_order_id,
                terminal,
                executed_quantity,
                source,
            } => {
                if order_id.is_empty() || executed_quantity.as_ref().is_some_and(Q::is_negative) {
                    ledger.conflicts.push("invalid native order statement".to_owned());
                    return;
                }
                let records = ledger.order_statements.entry(order_id.clone()).or_default();
                let statement = OrderStatementRecord {
                    client_order_id: client_order_id.clone(),
                    terminal: *terminal,
                    executed_quantity: executed_quantity.clone(),
                    source: source.clone(),
                    first_received_cut: cut,
                };
                match records.iter().find(|record| record.source == *source) {
                    Some(existing) if existing.client_order_id != *client_order_id
                        || existing.terminal != *terminal
                        || existing.executed_quantity != *executed_quantity => {
                        ledger.conflicts.push("conflicting native order statement source".to_owned());
                    }
                    Some(_) => {}
                    None => records.push(statement),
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
                    order.terminal = true;
                    order.status = "canceled".to_owned();
                    order.filled = None;
                    order.cut = cut;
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
        let source_observed_cut = if let PositionFact::OccurrenceSource { source, .. } = fact {
            match self.source_lineage(&source.source).and_then(|lineage| lineage.revisions.iter()
                .filter(|revision| revision.version == *source && revision.has_body())
                .map(|revision| revision.observed_cut).min()) { Some(source_cut) => source_cut, None => cut }
        } else { cut };
        let inventory_source_retained = match fact {
            PositionFact::AbsentFromInventory {
                inventory_source, ..
            } | PositionFact::InventoryObserved { inventory_source, .. } => self.has_retained_source(inventory_source),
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
                        source_observed_cut,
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
                        attestation: None,
                        observations: BTreeMap::new(),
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
            PositionFact::Inventory { attestations } | PositionFact::InventoryObserved { attestations, .. } => {
                let (cut, stamp) = match fact {
                    PositionFact::InventoryObserved { source_cut, source_stamp, .. } => {
                        if *source_cut > cut || source_stamp.wall_ns > stamp.wall_ns || !inventory_source_retained {
                            ledger.conflicts.push("invalid historical inventory observation".to_owned());
                            return;
                        }
                        (*source_cut, *source_stamp)
                    }
                    PositionFact::Inventory { .. } => (cut, stamp),
                    PositionFact::AbsentFromInventory { .. } | PositionFact::PostingInputs { .. }
                    | PositionFact::OccurrenceSource { .. } | PositionFact::Posting { .. }
                    | PositionFact::Attestation { .. } | PositionFact::InceptionCoverage { .. }
                    | PositionFact::Occurrence { .. } | PositionFact::PostingTerm { .. }
                    | PositionFact::PostingCause { .. } => unreachable!("inventory arm"),
                };
                if ledger.inventory_stamp.is_some_and(|previous| previous.wall_ns > stamp.wall_ns) {
                    return;
                }
                let inventory: BTreeMap<_, _> = attestations
                    .iter()
                    .map(|(listing, at)| (scoped_key(listing.id()), *at))
                    .collect();
                if inventory.len() != attestations.len() {
                    ledger
                        .conflicts
                        .push("duplicate instrument in position inventory".to_owned());
                }
                ledger.inventory = Some(inventory);
                ledger.inventory_cut = Some(cut);
                ledger.inventory_stamp = Some(stamp);
            }
            PositionFact::InceptionCoverage {
                required,
                observed,
                inventory_cut,
                sources,
            } => {
                if ledger.inventory_cut != Some(*inventory_cut) { return; }
                ledger.required = required.clone();
                ledger.coverage = observed.clone();
                ledger.covered_inventory_cut = Some(*inventory_cut);
                ledger.coverage_sources = sources.clone();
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

    pub fn check_recorded_position(&self, origin: &str, ledger: &AccountPositions,
        listing: &Agreement, id: &str, quantity: &Q) -> Verdict<Q>
    {
        let missing = || Verdict::Rejected { reason: RejectReason::PostingTermMissing };
        let Some(evidence) = ledger.posting_terms.get(&(scoped_key(listing.id()), id.to_owned()))
            else { return missing(); };
        let Some(occurrence) = ledger.occurrences.get(&evidence.occurrence_id) else { return missing(); };
        let Some((term, source)) = ledger.published_posting_terms.get(&evidence.term_id) else { return missing(); };
        let inputs = ledger.posting_inputs.get(id);
        if !self.has_retained_source(source) || !ledger.occurrence_sources.get(&evidence.occurrence_id)
            .is_some_and(|sources| sources.iter().any(|record| !record.record_id.is_empty()
                && inputs.is_none_or(|inputs| inputs.record_id == record.record_id)
                && self.has_retained_source(&record.source)))
            || inputs.is_some_and(|inputs| inputs.listing != *listing
                || !self.posting_declaration_matches(origin, inputs, occurrence, term, source)) {
            return missing();
        }
        check_posting_term(&TermPosting { occurrence_id: evidence.occurrence_id,
            term_id: evidence.term_id, amount: quantity.clone() }, occurrence, term)
    }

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
        if ledger.coverage_sources.is_empty()
            || ledger
                .coverage_sources
                .iter()
                .any(|source| !self.has_retained_source(source))
        {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        }
        let covered = match ledger.covered_inventory_cut {
            Some(value) => Opt::Some { value },
            None => Opt::None,
        };
        let inventory_cut = match ledger.inventory_cut {
            Some(value) => Opt::Some { value },
            None => Opt::None,
        };
        match check_attestation_binding(&covered, &inventory_cut) {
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
        match check_inception_coverage(&ledger.required, &ledger.coverage) {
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
        let (Some(inventory), Some(inventory_at)) = (&ledger.inventory, ledger.inventory_cut)
        else {
            return Verdict::Rejected {
                reason: RejectReason::AttestationMissing,
            };
        };
        let Some(inventory_stamp) = ledger.inventory_stamp else {
            return Verdict::Rejected { reason: RejectReason::AttestationMissing };
        };
        let inventory_time = utc_from_wall_ns(inventory_stamp.wall_ns);
        let received_backfill = ledger.latest_posting_cut.is_some_and(|cut| cut > inventory_at);
        if ledger.posting_inputs.values().any(|posting| posting.effective_at.as_ref()
            .is_some_and(|at| inventory_time.strictly_before(at)))
            || (received_backfill && ledger.positions.values().any(|position| position.postings.keys()
                .any(|id| ledger.posting_inputs.get(id).is_none_or(|posting| posting.effective_at.as_ref()
                    .is_none_or(|at| inventory_time.strictly_before(at)))))) {
            return Verdict::Rejected {
                reason: RejectReason::IncompleteHistory,
            };
        }
        for (key, pinned) in inventory {
            let Some(position) = ledger.positions.get(key) else {
                return Verdict::Rejected {
                    reason: RejectReason::AttestationMissing,
                };
            };
            if *pinned > inventory_at
                || !position.observations.contains_key(pinned)
                || position.observations.range(..=inventory_at).next_back()
                    .is_none_or(|(latest, _)| latest != pinned)
            {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            }
        }
        for (key, position) in &ledger.positions {
            let pinned = inventory.get(key).and_then(|cut| position.observations.get(cut));
            if position.attestation.as_ref().is_some_and(|latest| latest.cut > inventory_at
                && pinned.is_none_or(|record| record.qty != latest.qty)) {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            }
            let amounts: Vec<_> = position.postings.values().cloned().collect();
            let attested = if inventory.contains_key(key) {
                match pinned {
                    Some(record) => Opt::Some {
                        value: record.qty.clone(),
                    },
                    None => Opt::None,
                }
            } else {
                Opt::Some { value: Q::zero() }
            };
            let conservation = check_conservation(
                Coordinate::Position,
                &ledger.required,
                &ledger.coverage,
                &amounts,
                &attested,
                false,
            );
            if !conservation_admits(&conservation) {
                return conservation;
            }
            let mut applications = Vec::new();
            for (id, quantity) in &position.postings {
                let Some(evidence) = ledger.posting_terms.get(&(key.clone(), id.clone())) else {
                    return Verdict::Rejected {
                        reason: RejectReason::PostingTermMissing,
                    };
                };
                applications.push(PostingKey {
                    occurrence_id: evidence.occurrence_id,
                    term_id: evidence.term_id,
                });
                let check = self.check_recorded_position(origin, ledger, &position.listing, id, quantity);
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
            let Some(reconciled) = self.reconciled_order_postings(
                origin, account, &closure.asset, &rkey.2,
            ) else {
                continue;
            };
            let declared: BTreeSet<_> = closure.posting_ids.iter().cloned().collect();
            if declared.len() != closure.posting_ids.len() {
                continue;
            }
            if declared != reconciled.into_iter().collect() {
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
        let mut found = false;
        for ledger in self
            .accounts
            .values()
            .filter(|l| l.origin == origin && l.account == account)
        {
            found = true;
            let cash = ledger.check_inception_cash();
            if !conservation_admits(&cash) {
                return cash;
            }
            let Some(completion) = ledger
                .active_inception_completion
                .and_then(|id| ledger.inception_completions.get(&id))
            else {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            };
            if completion
                .sources
                .iter()
                .any(|source| !self.has_retained_source(source))
            {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            }
            let Some(attestation_source) =
                ledger.attestation_sources.get(&completion.attestation_cut)
            else {
                return Verdict::Rejected {
                    reason: RejectReason::AttestationMissing,
                };
            };
            if !completion.sources.contains(attestation_source) {
                return Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                };
            }
            let applications: Vec<_> = ledger
                .posting_terms
                .values()
                .map(|evidence| PostingKey {
                    occurrence_id: evidence.occurrence_id,
                    term_id: evidence.term_id,
                })
                .collect();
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
            let mut assessed_fee_members = BTreeSet::new();
            for (id, posting) in &ledger.postings {
                if assessed_fee_members.contains(id) { continue; }
                if ledger.fee_posting_inputs.contains_key(id)
                    || ledger.execution_fee_assessments.contains_key(id) {
                    match self.check_recorded_fee_assessment(ledger, id, &posting.amount) {
                        Ok(assessment) if assessment.scope == crate::fee::FeeAssessmentScope::OrderTotal => {
                            if !conservation_admits(&assessment.verdict) { return assessment.verdict; }
                            // The assessed total is consumed only with every native member in
                            // this one cash ledger. It does not certify any member's allocation.
                            for member in assessment.posting_ids {
                                if !ledger.postings.contains_key(&member)
                                    || !assessed_fee_members.insert(member) {
                                    return Verdict::Rejected { reason: RejectReason::PostingTermMissing };
                                }
                            }
                            continue;
                        }
                        Ok(_) => {}
                        Err(_) => return Verdict::Rejected { reason: RejectReason::PostingTermMissing },
                    }
                }
                let check = self.check_recorded_posting(ledger, id, &posting.amount);
                if !conservation_admits(&check) {
                    return check;
                }
            }
            for statement in ledger.market_position_statements.values() {
                let check = self.check_market_position_statement(ledger, statement);
                if !conservation_admits(&check) { return check; }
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

    /// Resolve an individually quoted operation through its original acquired/disposed-asset
    /// record. The wallet movement retains its own identity; neither record impersonates the
    /// other merely because their common operation explains the posting.
    pub fn quoted_trade_for_posting(&self, ledger: &AccountLedger, posting: &WalletTradePosting)
        -> Option<QuotedTrade>
    {
        let retained = |ledger: &AccountLedger, occurrence: u64, record: &str| {
            ledger.occurrence_sources.get(&occurrence).is_some_and(|sources| sources.iter().any(|source| {
                source.record_id == record && self.has_retained_source(&source.source)
            }))
        };
        if !retained(ledger, posting.occurrence_id, &posting.record_id) { return None; }
        let mut candidates = Vec::new();
        for base in self.accounts.values().filter(|candidate|
            candidate.origin == ledger.origin && candidate.account == ledger.account) {
            if let Some(trade) = base.quoted_trades.get(&posting.operation_id) {
                if base.asset != trade.base_asset || !retained(base, trade.occurrence_id, &trade.record_id) {
                    return None;
                }
                candidates.push(trade.clone());
            }
            for quote in base.issuer_trade_quotes.values() {
                if base.asset != quote.base_asset { continue; }
                let mut native = base.wallet_trade_postings.values().filter(|native|
                    native.record_id == quote.transaction_id && native.operation_id == posting.operation_id
                        && native.wallet.as_ref() == Some(&quote.wallet));
                let Some(link) = native.next() else { continue; };
                if native.next().is_some() || !retained(base, link.occurrence_id, &link.record_id)
                    || !retained(base, quote.occurrence_id, &quote.record_id)
                    || ![b"mailbox-response".as_slice(), b"issuer-email".as_slice()].iter().all(|registry|
                        base.occurrence_sources.get(&quote.occurrence_id).is_some_and(|sources|
                            sources.iter().any(|source| source.record_id == quote.record_id
                                && source.source.source.id().registry() == *registry
                                && self.has_retained_source(&source.source)))) { return None; }
                candidates.push(QuotedTrade { operation_id: link.operation_id.clone(),
                    occurrence_id: quote.occurrence_id, record_id: quote.record_id.clone(),
                    side: quote.side, base_asset: quote.base_asset.clone(), quantity: quote.quantity.clone(),
                    cash: quote.cash.clone(), effective_at: quote.issued_at.clone() });
            }
        }
        let mut candidates = candidates.into_iter();
        let mut trade = candidates.next()?;
        for other in candidates {
            if other.side != trade.side || other.base_asset != trade.base_asset || other.quantity != trade.quantity
                || !other.cash.agrees_with(&trade.cash) { return None; }
            if trade.cash.breakdown.is_none() && other.cash.breakdown.is_some() { trade = other; }
        }
        if posting.cash.as_ref().is_some_and(|cash| !trade.cash.agrees_with(cash))
            || posting.side.is_some_and(|side| side != trade.side)
            || (ledger.asset == trade.cash.asset && posting.record_id == trade.record_id) { return None; }
        Some(trade)
    }

    /// Check one recorded cash movement against its retained native cause and applicable law.
    pub fn check_recorded_posting(&self, ledger: &AccountLedger, id: &str, amount: &Q) -> Verdict<Q> {
        if let Some(movement) = ledger.custody_movements.get(id) {
            if self.completed_custody_inputs(ledger, movement).as_ref() != ledger.posting_inputs.get(id) {
                return Verdict::Rejected { reason: RejectReason::PostingTermMissing };
            }
        }
        if ledger.order_cash_legs.contains_key(id) {
            return self.check_order_cash(ledger, id, amount);
        }
        if let Some(posting) = ledger.posting_inputs.get(id).filter(|posting| posting.kind == "paired_collateral_step") {
            let check = self.check_collateral_step(ledger, posting);
            if !conservation_admits(&check) { return check; }
        }
        if ledger.fee_posting_inputs.contains_key(id)
            || ledger.execution_fee_assessments.contains_key(id) {
            return match self.check_recorded_fee_assessment(ledger, id, amount) {
                Ok(assessment) if assessment.scope != crate::fee::FeeAssessmentScope::OrderTotal => assessment.verdict,
                // A proved order total has no per-member allocation. The account query consumes
                // that group explicitly; this single-movement query cannot claim the stronger law.
                Ok(_) | Err(_) => Verdict::Rejected { reason: RejectReason::PostingTermMissing },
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
        if let Some(wallet) = ledger.wallet_trade_postings.get(id) {
            let assessed = ledger.posting_inputs.get(id).is_some_and(|inputs|
                inputs.kind == "completed_exchange_assessment");
            if assessed {
                if self.completed_exchange_inputs(ledger, wallet).as_ref() != ledger.posting_inputs.get(id) {
                    return Verdict::Rejected { reason: RejectReason::PostingTermMissing };
                }
                if !self.has_quote_for_operation(ledger, wallet) {
                    return check_posting_term(&TermPosting { occurrence_id: evidence.occurrence_id,
                        term_id: evidence.term_id, amount: amount.clone() }, occurrence, term);
                }
            }
            let Some(trade) = self.quoted_trade_for_posting(ledger, wallet) else {
                return Verdict::Rejected { reason: RejectReason::PostingTermMissing };
            };
            if assessed {
                let direction = match trade.side { Side::Buy => Q::one(), Side::Sell => Q::one().neg() };
                let (kind, inputs) = if ledger.asset == trade.cash.asset {
                    ("retail_quote_inclusive", vec![("total".to_owned(), trade.cash.total.clone()),
                        ("trade_direction".to_owned(), direction)])
                } else if ledger.asset == trade.base_asset {
                    ("retail_quantity", vec![("quantity".to_owned(), trade.quantity.clone()),
                        ("trade_direction".to_owned(), direction)])
                } else { return Verdict::Rejected { reason: RejectReason::PostingTermMissing }; };
                let quote = PostingInputs { occurrence_id: wallet.occurrence_id,
                    record_id: wallet.record_id.clone(), posting_id: wallet.posting_id.clone(),
                    kind: kind.to_owned(), listing: Agreement::of(Scoped::of(b"retail operation", wallet.operation_id.as_bytes())),
                    inputs, effective_at: Some(wallet.effective_at.clone()), order_id: Some(wallet.operation_id.clone()) };
                let Some((quote_occurrence, quote_term, _)) = self.bind_posting_inputs(&ledger.origin, &quote) else {
                    return Verdict::Rejected { reason: RejectReason::PostingTermMissing };
                };
                let quoted = check_posting_term(&TermPosting { occurrence_id: quote_occurrence.id,
                    term_id: quote_term.id, amount: amount.clone() }, &quote_occurrence, &quote_term);
                if !conservation_admits(&quoted) { return quoted; }
            }
            if ledger.asset == trade.cash.asset {
                let contract_total = match trade.side {
                    Side::Buy => trade.cash.total.neg(),
                    Side::Sell => trade.cash.total.clone(),
                };
                let quoted = check_posting_term(&TermPosting {
                    occurrence_id: evidence.occurrence_id, term_id: evidence.term_id,
                    amount: contract_total,
                }, occurrence, term);
                if !conservation_admits(&quoted) { return quoted; }
            }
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
        if order.filled.is_none() {
            needed.push(Need::FinalExecutionCountAndQuantityLineage);
        }
        if !self.order_posting_closures.contains_key(&(
            origin.to_owned(),
            account.to_owned(),
            order.client_order_id.clone(),
        )) {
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
            if let Some(revision) = self.source_lineage(&version.source).and_then(|lineage| {
                lineage
                    .revisions
                    .iter()
                    .find(|revision| revision.version == version)
            }) {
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

    pub fn source_resolution(&self, source: &Source) -> SourceResolution {
        match self.source_lineages.get(&scoped_key(source.id())) {
            Some(lineage) => lineage.resolution(),
            None => SourceResolution::Unacquired,
        }
    }

    pub fn word(&self) -> Option<&WordState> {
        self.word.as_ref()
    }

    /// Check an explicitly declared exchange component in the original clearing account.
    /// The asset, aggregate observation, component identity and held reserves retain their native
    /// scope. Applicability belongs to the caller; missing component evidence is an error.
    pub fn check_shard_funded(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        listing_code: &str,
        needed: &Q,
    ) -> Result<Funded, &'static str> {
        let listing_exchange = |listing: &str| -> Result<Agreement, &'static str> {
            let index = self.listing_param_scalar(origin, listing, b"exchange_index")
                .ok_or("missing native listing exchange scope")?;
            let number = match index.floored().floor {
                Int::Zero => 0,
                Int::Of { sign: Sign::Pos, mag } => match mag.into_mag() {
                    Mag::Small { value } => value,
                    Mag::Wide { .. } => return Err("native exchange index exceeds its domain"),
                },
                Int::Of { sign: Sign::Neg, .. } => return Err("negative native exchange index"),
            };
            if index != Q::from_u64(number) { return Err("fractional native exchange index"); }
            Ok(Agreement::of(Scoped::of(format!("{origin} exchange").as_bytes(),
                number.to_string().as_bytes())))
        };
        let exchange = listing_exchange(listing_code)?;
        let ledger = self.account(origin, account, asset).ok_or("missing original asset ledger")?;
        let identity = self.account_capital_identity(origin, account, asset)
            .ok_or("missing original clearing-account identity")?;
        let components = match self.account_balance_components(origin, account, asset) {
            Some(components) => components,
            None => self.account_scoped_balance_components(origin, account, asset)
                .ok_or("missing source-bound component inventory")?.into_iter().map(|scope| {
                    if scope.clearing_account != identity.clearing_account
                        || scope.attestation_cut != identity.attestation_cut {
                        return Err("component belongs to a different clearing account or cut");
                    }
                    Ok(scope.original)
                }).collect::<Result<Vec<_>, _>>()?,
        };
        let mut matching = components.iter().filter(|record| record.component.exchange == exchange);
        let component = matching.next().ok_or("missing original exchange component")?;
        if matching.next().is_some() { return Err("ambiguous original exchange component"); }
        if component.component.subaccount.as_ref().is_some_and(|subaccount|
            !ledger.native_account_scopes.values().any(|scope|
                scope.account == identity.clearing_account && scope.subaccount.as_ref() == Some(subaccount))) {
            return Err("component belongs to a different native subaccount");
        }
        let mut reserves = Vec::new();
        for reserve in self.open_reserves.values().filter(|reserve|
            reserve.origin == origin && reserve.account == account && reserve.asset == *asset) {
            if reserve.worst_debit.is_zero() { continue; }
            let mut orders = ledger.orders.values().filter(|order|
                order.client_order_id == reserve.client_order_id);
            let order = orders.next().ok_or("held reserve lacks its native order exchange scope")?;
            if orders.next().is_some() { return Err("held reserve has ambiguous native orders"); }
            let code = std::str::from_utf8(order.listing.id().code())
                .map_err(|_| "native order listing is not textual")?;
            if listing_exchange(code)? == exchange {
                reserves.push(Opt::Some { value: reserve.worst_debit.clone() });
            }
        }
        Ok(funded(&Opt::Some { value: component.component.amount.clone() }, &reserves,
            &Opt::Some { value: needed.clone() }))
    }

    /// Look up the exchange-assigned `order_id` bound to `(origin, account, client_order_id)`.
    pub fn exchange_order_id_for(
        &self,
        origin: &str,
        account: &str,
        client_order_id: &str,
    ) -> Option<String> {
        let mut matching = self.order_id_to_client.iter().filter(|((o, a, _), cid)| {
            o == origin && a == account && *cid == client_order_id
        });
        let ((_, _, order_id), _) = matching.next()?;
        matching.next().is_none().then(|| order_id.clone())
    }

    /// Source-time correspondence only, not complete cash closure. A later acquisition can report
    /// an earlier issuer-effective terminal state, but only the same native statement and
    /// complete execution/cash history can establish it at the balance observation.
    pub fn order_statement_at_attestation(
        &self,
        ledger: &AccountLedger,
        order_id: &str,
        statement: &OrderStatementRecord,
    ) -> bool {
        let (Some(order), Some(attestation_cut)) =
            (ledger.orders.get(order_id), ledger.attested_cut) else { return false; };
        let Some(final_quantity) = order.filled.as_ref().map(|filled| &filled.amount) else {
            return false;
        };
        if !order.terminal || !statement.terminal
            || statement.executed_quantity.as_ref() != Some(final_quantity)
            || (!statement.client_order_id.is_empty()
                && statement.client_order_id != order.client_order_id)
            || !self.has_retained_source(&statement.source)
        {
            return false;
        }
        let cancellations = ledger.order_cancellations.get(order_id);
        if statement.first_received_cut < attestation_cut
            && cancellations.is_none_or(|records| records.iter()
                .all(|record| record.received_cut <= statement.first_received_cut))
        {
            return true;
        }
        let (Some(stamp), Some(assessments)) =
            (ledger.attested_stamp, ledger.order_fee_statements.get(order_id)) else {
                return false;
            };
        let observed_at = crate::terms::utc_from_wall_ns(stamp.wall_ns);
        assessments.iter().any(|(assessment, _)| {
            assessment.terminal && assessment.order_id == order_id
                && assessment.record_id == order_id
                && &assessment.executed_quantity == final_quantity
                && !observed_at.strictly_before(&assessment.updated_at)
                && ledger.occurrence_sources.get(&assessment.occurrence_id).is_some_and(|sources|
                    sources.iter().any(|source| source.record_id == order_id
                        && source.source == statement.source))
                && cancellations.is_none_or(|records| records.iter().all(|record|
                    record.order_id == order_id && self.has_retained_source(&record.source)
                        && !assessment.updated_at.strictly_before(&record.effective_at)))
                && ledger.fills.values().filter(|fill| fill.order_id == order_id).all(|fill|
                    fill.listing == order.listing && ledger.posting_inputs.values().any(|input|
                        input.order_id.as_deref() == Some(order_id)
                            && input.record_id == fill.trade_id && input.listing == order.listing
                            && input.effective_at.as_ref().is_some_and(|at|
                                !assessment.updated_at.strictly_before(at))
                            && ledger.occurrence_sources.get(&input.occurrence_id).is_some_and(|sources|
                                sources.iter().any(|source| source.record_id == fill.trade_id
                                    && self.has_retained_source(&source.source)))))
                && ledger.fee_posting_inputs.values().filter(|input| input.order_id == order_id)
                    .all(|input| input.listing == order.listing
                        && !assessment.updated_at.strictly_before(&input.executed_at))
                && ledger.execution_fee_assessments.values().flatten()
                    .filter(|(input, _)| input.order_id == order_id)
                    .all(|(input, _)| input.listing == order.listing
                        && !assessment.updated_at.strictly_before(&input.executed_at))
        })
    }

    /// Complete native order execution and cash statement at a reconciled keeper snapshot.
    /// Source indexing happens here; exact quantity and conservation decisions stay in exact.
    pub fn reconciled_order_postings(
        &self,
        origin: &str,
        account: &str,
        asset: &Asset,
        client_order_id: &str,
    ) -> Option<Vec<String>> {
        let order_id = self.exchange_order_id_for(origin, account, client_order_id)?;
        let ledger = self.account(origin, account, asset)?;
        let order = ledger.orders.get(&order_id)?;
        if !order.terminal || order.client_order_id != client_order_id {
            return None;
        }
        let final_quantity = &order.filled.as_ref()?.amount;
        if !ledger.order_statements.get(&order_id)?.iter().any(|statement| {
            self.order_statement_at_attestation(ledger, &order_id, statement)
        }) {
            return None;
        }
        if ledger.quote_order_commitments.contains_key(&order_id) {
            if !conservation_admits(&self.check_account_conservation(origin, account)) { return None; }
            return self.completed_quote_order_postings(ledger, &order_id, final_quantity);
        }
        let mut quantities = Vec::new();
        for fill in ledger.fills.values().filter(|fill| fill.order_id == order_id) {
            if fill.listing != order.listing || !ledger.posting_inputs.values().any(|input| {
                input.order_id.as_ref() == Some(&order_id)
                    && input.record_id == fill.trade_id
                    && ledger.occurrence_sources.get(&input.occurrence_id).is_some_and(|sources| {
                        sources.iter().any(|source| source.record_id == fill.trade_id
                            && self.has_retained_source(&source.source))
                    })
            }) {
                return None;
            }
            quantities.push(fill.qty.clone());
        }
        if !conservation_admits(&exact::conservation::check_execution_quantity(final_quantity, &quantities))
            || !conservation_admits(&self.check_account_conservation(origin, account))
        {
            return None;
        }
        let mut members: BTreeSet<_> = ledger.posting_terms.iter()
            .filter(|(_, cause)| cause.order_id.as_ref() == Some(&order_id))
            .map(|(id, _)| id.clone())
            .chain(ledger.posting_inputs.values().filter(|posting|
                posting.order_id.as_ref() == Some(&order_id)).map(|posting| posting.posting_id.clone()))
            .chain(ledger.fee_posting_inputs.values().filter(|posting| posting.order_id == order_id)
                .map(|posting| posting.posting_id.clone())).collect();
        for (id, assessments) in &ledger.execution_fee_assessments {
            if assessments.iter().any(|(assessment, _)| assessment.order_id == order_id) {
                if assessments.iter().any(|(assessment, _)| assessment.order_id != order_id
                    || assessment.posting_id != *id) { return None; }
                members.insert(id.clone());
            }
        }
        Some(members.into_iter().collect())
    }

    pub fn has_client_order_id(&self, origin: &str, account: &str, client_order_id: &str) -> bool {
        let rkey = (
            origin.to_owned(),
            account.to_owned(),
            client_order_id.to_owned(),
        );
        self.open_reserves.contains_key(&rkey)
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
        if !conservation_admits(&self.check_account_conservation(origin, account)) {
            return Funded::Invalid {
                reason: FundingInvalid::ConservationRefused,
            };
        }
        let attested = match self.account(origin, account, asset) {
            Some(ledger) => match &ledger.attested_available {
                Some(avail) => Opt::Some {
                    value: avail.clone(),
                },
                None => Opt::None,
            },
            None => Opt::None,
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
        let code_bytes = ticker_or_code.as_bytes();
        let origin_bytes = origin.as_bytes();
        for listing in self.listings.values() {
            let reg = listing.agreement.id().registry();
            let code = listing.agreement.id().code();
            if code == code_bytes
                && (reg == origin_bytes
                    || reg.split(|&b| b == b'/' || b == b' ').next() == Some(origin_bytes))
            {
                return Some(self.resolved_listing(listing));
            }
        }
        None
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

    /// Look up a scalar parameter on an account/venue/series `Agreement` (e.g. Coinbase
    /// `("coinbase account", account, b"taker_fee_rate")`).
    pub fn agreement_param_scalar(
        &self,
        registry: &str,
        code: &str,
        param_code: &[u8],
    ) -> Option<Q> {
        let key = (registry.as_bytes().to_vec(), code.as_bytes().to_vec());
        let entry = self.agreements.get(&key)?;
        for p in &entry.params {
            if p.quantity.id().code() == param_code {
                if let ParamValue::Scalar { value } = &p.value {
                    return Some(value.clone());
                }
            }
        }
        None
    }

    /// Return the first declared agreement code under `registry` (e.g. `"coinbase account"`),
    /// enabling read-only shadow valuation to read account fee tiers when an explicit account ID
    /// is not supplied by the caller.
    pub fn first_agreement_code(&self, registry: &str) -> Option<String> {
        let reg_bytes = registry.as_bytes();
        for (reg, code) in self.agreements.keys() {
            if reg.as_slice() == reg_bytes {
                return Some(String::from_utf8_lossy(code).into_owned());
            }
        }
        None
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
        for ((term_origin, _), rec) in &self.venue_terms {
            if term_origin != origin || !is_term_active_at(rec, at) {
                continue;
            }
            if let VenueTermRule::CashHistoryStreams(spec) = &rec.rule {
                return Some(spec);
            }
        }
        None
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
                citation.doc_key.is_empty()
                    || citation.from.is_empty()
                    || citation.through.is_empty()
                    || citation.sha256.bytes().iter().all(|byte| *byte == 0)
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
            let source = Source::of(Scoped::of(
                b"governing-document",
                citation.doc_key.as_bytes(),
            ));
            let Some(lineage) = self.source_lineage(&source) else {
                return Err(MirrorResolutionError::MissingRetainedSource {
                    term_id: record.id.clone(),
                    doc_key: citation.doc_key.clone(),
                });
            };
            if lineage.has_conflict() {
                return Err(MirrorResolutionError::ConflictingSource {
                    term_id: record.id.clone(),
                    doc_key: citation.doc_key.clone(),
                });
            }
            let Some(revision) = lineage.active() else {
                return Err(MirrorResolutionError::MissingRetainedSource {
                    term_id: record.id.clone(),
                    doc_key: citation.doc_key.clone(),
                });
            };
            if revision.version.digest != citation.sha256 {
                return Err(MirrorResolutionError::SupersededSource {
                    term_id: record.id.clone(),
                    doc_key: citation.doc_key.clone(),
                });
            }
            if revision.body.is_none() {
                return Err(MirrorResolutionError::MissingRetainedSource {
                    term_id: record.id.clone(),
                    doc_key: citation.doc_key.clone(),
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
        Ok(crate::terms::select_venue_term(
            self.venue_terms.values(), origin, Some(role), &ctx, at,
            |rule| if let VenueTermRule::Rebate(value) = rule { Some(value) } else { None },
        )?.map(|(record, value)| (record.id.clone(), value.clone())))
    }

    /// Resolve every venue-published economic, fee, rebate, rounding, balance-precision, lot,
    /// tick, and contract-spec term for `(origin, account, listing_code)` at `at` purely from
    /// `View` (combining applicable dated listing/account parameters with active document terms).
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
        self.resolve_venue_terms_query(origin, account, listing_code, listing_override, extra_tags,
            crate::terms::TermParameterQuery::Effective(at))
    }

    /// Resolve one explicit temporal query through the same source selector. An observed-cut
    /// query can use an undated response only at its original cut and original UTC stamp.
    pub fn resolve_venue_terms_query(
        &self,
        origin: &str,
        account: &str,
        listing_code: &str,
        listing_override: Option<&Listing>,
        extra_tags: &[(String, String)],
        query: crate::terms::TermParameterQuery<'_>,
    ) -> Result<ResolvedVenueTerms, &'static str> {
        let at = query.at();
        let owned_listing = if listing_override.is_none() {
            self.resolved_listing_by_code(origin, listing_code)
        } else {
            None
        };
        let Some(listing) = listing_override.or(owned_listing.as_ref()) else {
            return Err("missing_listing_terms");
        };
        let parameters = crate::fee::parameter_context_query(self, &listing.agreement, query);
        let account_agreement = Agreement::of(Scoped::of(
            format!("{origin} account").as_bytes(), account.as_bytes(),
        ));
        let account_parameters = crate::fee::parameter_context_query(self, &account_agreement, query);
        let (ctx, parameter_sources) = crate::fee::merged_parameter_context(
            listing_code, &[&parameters, &account_parameters], extra_tags,
        )?;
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

        let quote_asset = crate::contract::denomination(&parameters)?;
        let quote_asset_code = quote_asset.id().code();

        let contract_spec = crate::terms::select_venue_term(
            self.venue_terms.values(), origin, None, &ctx, at,
            |rule| { if let VenueTermRule::ContractSpec(value) = rule { Some(value) } else { None } },
        )?.map(|(record, value)| (record.scope.when.len(), record.id.clone(), value.clone()));
        let order_fold = crate::terms::select_venue_term(
            self.venue_terms.values(), origin, None, &ctx, at,
            |rule| { if let VenueTermRule::OrderFeeFold(value) = rule { Some(value) } else { None } },
        )?.map(|(record, value)| (record.scope.when.len(), record.id.clone(), value.clone()));
        let balance_prec = crate::terms::select_venue_term(
            self.venue_terms.values(), origin, None, &ctx, at,
            |rule| { if let VenueTermRule::BalancePrecision { asset, quantum } = rule {
                    (asset.as_bytes() == quote_asset_code).then_some(quantum)
                } else { None } },
        )?.map(|(record, value)| (record.scope.when.len(), record.id.clone(), value.clone()));
        let venue_least_fill = crate::terms::select_venue_term(
            self.venue_terms.values(), origin, None, &ctx, at,
            |rule| { if let VenueTermRule::LeastFill { quantum } = rule { Some(quantum) } else { None } },
        )?.map(|(record, value)| (record.scope.when.len(), record.id.clone(), value.clone()));
        let venue_price_tick = crate::terms::select_venue_term(
            self.venue_terms.values(), origin, None, &ctx, at,
            |rule| { if let VenueTermRule::PriceTick { quantum } = rule { Some(quantum) } else { None } },
        )?.map(|(record, value)| (record.scope.when.len(), record.id.clone(), value.clone()));
        let taker_formula = crate::terms::select_venue_term(
            self.venue_terms.values(), origin, Some(TermRole::Taker), &ctx, at,
            |rule| { if let VenueTermRule::FeeFormula(value) = rule { Some(value) } else { None } },
        )?.map(|(record, value)| (record.scope.when.len(), record.id.clone(), value.clone()));
        let maker_formula = crate::terms::select_venue_term(
            self.venue_terms.values(), origin, Some(TermRole::Maker), &ctx, at,
            |rule| { if let VenueTermRule::FeeFormula(value) = rule { Some(value) } else { None } },
        )?.map(|(record, value)| (record.scope.when.len(), record.id.clone(), value.clone()));
        let taker_rebate = crate::terms::select_venue_term(
            self.venue_terms.values(), origin, Some(TermRole::Taker), &ctx, at,
            |rule| { if let VenueTermRule::Rebate(value) = rule { Some(value) } else { None } },
        )?.map(|(record, value)| (record.scope.when.len(), record.id.clone(), value.clone()));

        let Some((_, c_id, c_spec)) = contract_spec else {
            return Err("missing_venue_terms");
        };
        let Some((_, f_id, fold_spec)) = order_fold else {
            return Err("missing_venue_terms");
        };
        let Some((_, b_id, balance_grid)) = balance_prec else {
            return Err("missing_venue_terms");
        };
        let Some((_, tf_id, t_formula)) = taker_formula else {
            return Err("missing_venue_terms");
        };

        let mut term_ids_used = vec![c_id, f_id, b_id, tf_id];

        let price_tick = match parameters.scalar(b"price_tick", false)? {
            Some(q) => to_pos_q(q).ok_or("invalid_listing_price_tick")?,
            None => match venue_price_tick {
                Some((_, pt_id, q)) => {
                    term_ids_used.push(pt_id);
                    q
                }
                None => return Err("missing_listing_terms"),
            },
        };
        let least_fill = match parameters.scalar(b"least_fill", false)? {
            Some(q) => to_pos_q(q).ok_or("invalid_listing_least_fill")?,
            None => match venue_least_fill {
                Some((_, lf_id, q)) => {
                    term_ids_used.push(lf_id);
                    q
                }
                None => return Err("missing_listing_terms"),
            },
        };
        let (full_payout, contract_size) =
            crate::contract::contract_coordinates(&parameters, &c_spec)?;

        let resolve_rate = |src: &RateSource| -> Result<Q, &'static str> {
            match src {
                RateSource::Const(q) => Ok(q.clone()),
                RateSource::ListingParam(name) => {
                    parameters.scalar(name.as_bytes(), true)?
                        .ok_or("missing effective-dated fee parameter")
                }
                RateSource::ListingParamScaled { param, factor } => {
                    let mult = parameters.scalar(param.as_bytes(), true)?
                        .ok_or("missing effective-dated fee parameter")?;
                    Ok(mult.mul(factor))
                }
                RateSource::AccountParam(name) => {
                    account_parameters.scalar(name.as_bytes(), true)?
                        .ok_or("missing effective-dated account fee tier")
                }
            }
        };

        let active_rebate = match taker_rebate {
            Some((_, r_id, spec)) => {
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

        let (maker_fee, maker_rate, maker_trade_rounding) = match maker_formula {
            Some((_, mf_id, m_formula)) => {
                match instantiate_fee_schedule(
                    &m_formula,
                    &fold_spec,
                    &balance_grid,
                    None,
                    &resolve_rate,
                ) {
                    Ok(inst_maker) => {
                        term_ids_used.push(mf_id);
                        (
                            Some(inst_maker.schedule),
                            Some(inst_maker.rate),
                            inst_maker.trade_rounding,
                        )
                    }
                    Err(_) => (None, None, None),
                }
            }
            None => (None, None, None),
        };

        Ok(ResolvedVenueTerms {
            origin: origin.to_owned(),
            is_binary: c_spec.is_binary,
            short_unbounded: c_spec.short_unbounded,
            admits_sell: c_spec.admits_sell,
            full_payout,
            contract_size,
            least_fill,
            price_tick,
            balance_grid,
            taker_fee,
            maker_fee,
            order_fold: fold_spec,
            taker_rebate: active_rebate,
            flat_ticket_fee,
            taker_rate,
            maker_rate,
            taker_trade_rounding,
            maker_trade_rounding,
            term_ids_used,
            parameter_sources,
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

    /// Exact operator `--word` cumulative worst-case loss admission across all four custody
    /// buckets (open orders, unresolved filled exposure, wire-uncertain orders, and realized
    /// losses), delegating directly to `#![no_std]` `exact::funding::check_cumulative_loss_admission`.
    pub fn check_loss_room(
        &self,
        origin: &str,
        asset: &Asset,
        candidate_worst_loss: &Q,
    ) -> Option<LossRoom> {
        let word = self.word.as_ref()?;
        if !word.acting.iter().any(|o| o == origin) {
            return None;
        }
        let bound_key = scoped_key(word.bound_asset.id());
        if scoped_key(asset.id()) != bound_key {
            return None;
        }
        let mut open_order_loss = Q::zero();
        let mut unresolved_filled_loss = Q::zero();
        let mut wire_uncertain_loss = Q::zero();
        for reserve in self.open_reserves.values() {
            if scoped_key(reserve.asset.id()) == bound_key {
                if reserve.terminal_filled_cut.is_some() {
                    unresolved_filled_loss = unresolved_filled_loss.add(&reserve.worst_loss);
                } else if matches!(
                    reserve.dispatch_status,
                    Some(DispatchOutcome::WireUncertain)
                ) {
                    wire_uncertain_loss = wire_uncertain_loss.add(&reserve.worst_loss);
                } else {
                    open_order_loss = open_order_loss.add(&reserve.worst_loss);
                }
            }
        }
        for (res_asset, loss) in self.committed_filled_loss.values() {
            if scoped_key(res_asset.id()) == bound_key {
                unresolved_filled_loss = unresolved_filled_loss.add(loss);
            }
        }
        let realized_loss = match self.realized_losses.get(&bound_key) {
            Some(v) => v.clone(),
            None => Q::zero(),
        };
        Some(check_cumulative_loss_admission(
            &word.bound_loss,
            &open_order_loss,
            &unresolved_filled_loss,
            &wire_uncertain_loss,
            &realized_loss,
            candidate_worst_loss,
        ))
    }

    fn epoch_of(&self, origin: &str) -> u64 {
        match self.origin_epoch.get(origin) {
            Some(&e) => e,
            None => 0,
        }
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

    fn btc() -> Asset {
        Asset::of(Scoped::of(b"asset", b"BTC"))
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
    fn word_is_immutable_and_reserves_survive_wire_uncertainty_and_terminal_fills() {
        let mut view = View::new();
        view.apply(
            0,
            stamp(1),
            &Event::WordStated {
                bound_asset: usd(),
                bound_loss: Q::from_u64(50),
                acting: vec!["kalshi".to_owned()],
            },
        );
        // Attempted mid-run escalation is ignored
        view.apply(
            1,
            stamp(2),
            &Event::WordStated {
                bound_asset: usd(),
                bound_loss: Q::from_u64(500),
                acting: vec!["kalshi".to_owned()],
            },
        );
        assert!(view.word().expect("word").bound_loss == Q::from_u64(50));
        // Wrong asset rejected
        assert!(view.check_loss_room("kalshi", &btc(), &Q::one()).is_none());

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
                context: Vec::new(),
                limit: ratio(50, 100),
                size: crate::OrderSize::for_listing(Q::from_u64(80), &(mkt("KX"))),
                filled: (Some(Q::from_u64(80))).map(|amount| crate::OrderSize::for_listing(amount, &(mkt("KX")))),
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
            },
        );
        assert!(
            funding_capacity(&view, "kalshi", "a", &usd(), &Q::from_u64(20))
                == Funded::Short {
                    by: Q::from_u64(40)
                }
        );
        assert!(
            view.check_loss_room("kalshi", &usd(), &Q::from_u64(11))
                == Some(LossRoom::Exceeded { over: Q::one() })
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
        assert!(view.payout_fix(&m).expect("fix").records == vec![Mag::from_u64(7), Mag::from_u64(8)]);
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
        assert!(view.payout_fix(&m).expect("fix").records == vec![Mag::from_u64(7), Mag::from_u64(8), Mag::from_u64(9)]);
        // Future-trained forecast (model_training_cut > issued_cut) rejected even before settlement
        let m2 = mkt("KXCPI-DEC-T35");
        view.apply(
            8,
            stamp(9),
            &Event::ForecastIssued {
                cut: 8,
                model_training_cut: 9,
                weights_sha256: [1; 32],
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
                weights_sha256: [2; 32],
                listing: m,
                probabilities: vec![Q::one()],
            },
        );
        assert!(view.forecasts().is_empty());
    }

    #[test]
    fn monotone_word_tightening_four_bucket_loss_and_cancel_relief() {
        let mut view = View::new();
        // Establish initial `--word` at $50 across kalshi + pmus
        view.apply(
            0,
            stamp(1),
            &Event::WordStated {
                bound_asset: usd(),
                bound_loss: Q::from_u64(50),
                acting: vec!["kalshi".to_owned(), "pmus".to_owned()],
            },
        );
        // Tightening to $30 and restricting to kalshi only MUST take effect
        view.apply(
            1,
            stamp(2),
            &Event::WordStated {
                bound_asset: usd(),
                bound_loss: Q::from_u64(30),
                acting: vec!["kalshi".to_owned()],
            },
        );
        // Attempting to weaken back to $100 and re-add pmus MUST NOT weaken bound or widen acting
        view.apply(
            2,
            stamp(3),
            &Event::WordStated {
                bound_asset: usd(),
                bound_loss: Q::from_u64(100),
                acting: vec!["kalshi".to_owned(), "pmus".to_owned()],
            },
        );
        let word = view.word().expect("word active");
        assert!(word.bound_loss == Q::from_u64(30));
        assert_eq!(word.acting, vec!["kalshi".to_owned()]);
        assert!(view.check_loss_room("pmus", &usd(), &Q::one()).is_none());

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
                context: Vec::new(),
                limit: Q::from_u64(1),
                size: crate::OrderSize::for_listing(Q::from_u64(6), &(mkt("KX-1"))),
                filled: (Some(Q::from_u64(6))).map(|amount| crate::OrderSize::for_listing(amount, &(mkt("KX-1")))),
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
            },
        );

        // Total across all 4 buckets = 8 + 6 + 7 + 4 = $25 against $30 bound -> $5 remaining!
        assert!(
            view.check_loss_room("kalshi", &usd(), &Q::from_u64(5))
                == Some(LossRoom::Within {
                    remaining: Q::zero()
                })
        );
        assert!(
            view.check_loss_room("kalshi", &usd(), &Q::from_u64(6))
                == Some(LossRoom::Exceeded { over: Q::one() })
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
    fn bucket4_real_codec_kinds_effective_at_and_kalshi_terminal_before_fills() {
        use exact::instant::{Precision, UtcInstant};
        use exact::name::{Clock, Scoped};
        use exact::num::PosMag;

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
                bound_asset: usd(),
                bound_loss: Q::from_u64(20),
                acting: vec![
                    "kalshi".to_owned(),
                    "polymarket-us".to_owned(),
                    "coinbase".to_owned(),
                ],
            },
        );
        let clock = Clock::of(Scoped::of(b"clock", b"utc"));
        let ns_prec = Precision::of(PosMag::one());
        let before_word = UtcInstant::on(
            clock.clone(),
            Int::of(Sign::Pos, Mag::from_u64(word_wall_ns - 60_000_000_000)),
            ns_prec.clone(),
        );
        let after_word = UtcInstant::on(
            clock,
            Int::of(Sign::Pos, Mag::from_u64(word_wall_ns + 5_000_000_000)),
            ns_prec,
        );

        // Pre-word historical Coinbase backfill (`effective_at < started_stamp`) MUST NOT drain `--word`!
        view.apply(
            2,
            Stamp {
                wall_ns: word_wall_ns + 10,
                monotonic_ns: 1_010,
            },
            &Event::CashPosting {
                origin: "coinbase".to_owned(),
                account: "cb".to_owned(),
                asset: usd(),
                posting_id: "cb-hist-1".to_owned(),
                amount: Q::from_u64(15).neg(),
                kind: "commission".to_owned(),
                effective_at: Some(before_word),
            },
        );
        assert!(
            view.check_loss_room("kalshi", &usd(), &Q::from_u64(20))
                == Some(LossRoom::Within {
                    remaining: Q::zero()
                })
        );

        // Real codec loss kinds AFTER word start (`fill_fee`, `deposit_fee`, `trade_fee`, negative `position_resolution`):
        for (idx, (origin, kind)) in [
            ("kalshi", "fill_fee"),
            ("kalshi", "deposit_fee"),
            ("polymarket-us", "trade_fee"),
            ("polymarket-us", "position_resolution"),
        ]
        .iter()
        .enumerate()
        {
            let idx_u64 = u64::try_from(idx).expect("idx fits u64");
            view.apply(
                3 + idx_u64,
                Stamp {
                    wall_ns: word_wall_ns + 100 + idx_u64,
                    monotonic_ns: 1_100 + idx_u64,
                },
                &Event::CashPosting {
                    origin: (*origin).to_owned(),
                    account: "a".to_owned(),
                    asset: usd(),
                    posting_id: format!("p-{idx}"),
                    amount: Q::from_u64(1).neg(),
                    kind: (*kind).to_owned(),
                    effective_at: Some(after_word.clone()),
                },
            );
        }
        // $4 realized across the 4 real codec kinds -> $16 left out of $20!
        assert!(
            view.check_loss_room("kalshi", &usd(), &Q::from_u64(16))
                == Some(LossRoom::Within {
                    remaining: Q::zero()
                })
        );
        assert!(
            view.check_loss_room("kalshi", &usd(), &Q::from_u64(17))
                == Some(LossRoom::Exceeded { over: Q::one() })
        );

        // Kalshi terminal-before-fills protection:
        // Submit $10 order -> terminal OrderState(filled=0) arrives FIRST -> late Fill arrives SECOND.
        // The $10 worst_loss MUST be immediately restored into committed_filled_loss!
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
                context: Vec::new(),
                limit: Q::from_u64(1),
                size: crate::OrderSize::for_listing(Q::from_u64(10), &(mkt("KX-LATE"))),
                filled: (Some(Q::zero())).map(|amount| crate::OrderSize::for_listing(amount, &(mkt("KX-LATE")))),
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
                price: Q::from_u64(1),
                qty: Q::from_u64(5),
                fee: Q::zero(),
            },
        );
        // Total exposure is now $4 realized + $10 restored filled loss = $14 -> only $6 left!
        assert!(
            view.check_loss_room("kalshi", &usd(), &Q::from_u64(6))
                == Some(LossRoom::Within {
                    remaining: Q::zero()
                })
        );
        assert!(
            view.check_loss_room("kalshi", &usd(), &Q::from_u64(7))
                == Some(LossRoom::Exceeded { over: Q::one() })
        );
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
                context: Vec::new(),
                limit: Q::from_u64(1),
                size: crate::OrderSize::for_listing(Q::from_u64(100), &(mkt("KX-PART"))),
                filled: (Some(Q::zero())).map(|amount| crate::OrderSize::for_listing(amount, &(mkt("KX-PART")))),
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
                context: Vec::new(),
                limit: Q::from_u64(1),
                size: crate::OrderSize::for_listing(Q::from_u64(100), &(mkt("KX-PART"))),
                filled: (Some(Q::from_u64(1))).map(|amount| crate::OrderSize::for_listing(amount, &(mkt("KX-PART")))),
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

        // LifecycleSignal::Halted immediately retires live resting L2 book on `m`.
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
        assert!(view.book("kalshi", &m).is_none());
        assert_eq!(view.lifecycle_signals().len(), 1);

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
}
