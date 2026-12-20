//! The canonical idiomatic `std` `View` folded deterministically from `Event`s.
//!
//! Live and replay run the identical `View::apply` transition, producing identical state to the
//! bit. All exact-rational financial checks delegate to `#![no_std]` `exact::{cumulative, fees,
//! funding}`.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
mod funding;
pub use funding::FundingRevision;
mod readiness;
pub(crate) use readiness::DepthIntegrity;
mod reservations;
pub use readiness::{CustodyBinding, CustodyValidity};
mod orders;
pub use orders::Executions;
pub mod keeper;
mod physical;
mod claims;
mod law;
mod position_law;
mod pool;
pub use claims::{Claim, Claims};
pub use law::{CashFigure, CashLaw, CheckedPosting};
pub use position_law::{PositionFigure, PositionLaw};
pub use pool::{PoolCause, Unexplained};
mod recovery;
mod retire;
mod planes;
pub use planes::JointOutcomes;
mod stored;
pub use recovery::{QuoteContact, QuoteExercise, held_order_client_key, CapitalRelease, ClaimCash, Resting};
use recovery::Held;

use exact::certificate::{check_cancel_relief, RejectReason, Verdict};
use exact::conservation::{
    check_posting_term, conservation_admits, releasable_after_reconciliation, sum_postings,
    Occurrence, PostingTerm, TermPosting,
};
use exact::cumulative::{cumulative, Cumulative};
use exact::funding::{established_or_lower, funded, less_debits, Funded, FundingInvalid};
use exact::instant::UtcInstant;
use exact::name::{Agreement, Asset, Party, Quantity, Scoped, Source};
use exact::num::{Cmp, Int, Mag, PosQ, Sign, Q};
use exact::opt::Opt;
use exact::schema::{
    Digest, FixBasis, Leg, Param, ParamValue, Side, SourceVersion,
};
use exact::unit::UnitSpec;

use crate::event::{
    scoped_key, AccountFact, CustodyScope, DispatchOutcome, Event, LifecycleKind,
    OrderIntent, PositionBasis, PositionFact, RfqAction, RfqDetails, SettlementClaimInput,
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

/// When two reports of the same posting carry `effective_at` at different precisions on the same
/// clock (for example Kalshi WS `ts` whole seconds and REST `created_time` microseconds), accept
/// the finer instant whenever it falls strictly inside the coarser tick `[t, t + step_ns)`.
/// Any timestamp outside that tick, on a different clock, or differing at equal precision is a
/// conflict (`None`).
fn refine_effective_at(
    a: &Option<UtcInstant>,
    b: &Option<UtcInstant>,
) -> Option<Option<UtcInstant>> {
    if a == b {
        return Some(a.clone());
    }
    let (Some(ia), Some(ib)) = (a, b) else {
        return None;
    };
    if ia.clock() != ib.clock() {
        return None;
    }
    let (coarse, fine) = match ia.precision().step_ns().compare(ib.precision().step_ns()) {
        Cmp::Greater => (ia, ib),
        Cmp::Less => (ib, ia),
        Cmp::Equal => return None,
    };
    let lower_ok = !matches!(fine.ticks_ns().compare(coarse.ticks_ns()), Cmp::Less);
    let upper = coarse
        .ticks_ns()
        .plus(coarse.precision().step_ns().as_mag());
    let upper_ok = matches!(fine.ticks_ns().compare(&upper), Cmp::Less);
    if lower_ok && upper_ok {
        Some(Some(fine.clone()))
    } else {
        None
    }
}

fn order_fee_inputs_refined(
    existing: &OrderFeeInputs,
    incoming: &OrderFeeInputs,
) -> Option<OrderFeeInputs> {
    if existing == incoming {
        return Some(existing.clone());
    }
    let refined_at = refine_effective_at(&existing.effective_at, &incoming.effective_at)?;
    let mut lhs = existing.clone();
    let mut rhs = incoming.clone();
    lhs.effective_at = refined_at.clone();
    rhs.effective_at = refined_at;
    (lhs == rhs).then_some(lhs)
}

fn posting_inputs_refined(
    existing: &PostingInputs,
    incoming: &PostingInputs,
) -> Option<PostingInputs> {
    if existing == incoming {
        return Some(existing.clone());
    }
    let refined_at = refine_effective_at(&existing.effective_at, &incoming.effective_at)?;
    let mut lhs = existing.clone();
    let mut rhs = incoming.clone();
    lhs.effective_at = refined_at.clone();
    rhs.effective_at = refined_at;
    (lhs == rhs).then_some(lhs)
}

/// Canonical `BTreeMap` key for any `exact::name::Scoped` identifier `(registry, code)`.
pub type Key = (Vec<u8>, Vec<u8>);

/// Canonical account-asset key `(origin, account_id, asset_key)`.
pub type AccountKey = (String, String, Key);

/// Canonical account-private term/lifecycle key `(origin, account_id, scope_key)`.
pub type AccountTermKey = (String, String, Key);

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
    pub basis: PositionBasis,
    pub realized_pnl: Option<Q>,
    pub unrealized_pnl: Option<Q>,
    pub cut: u64,
    pub stamp: Stamp,
}

impl PositionRecord {
    /// The native total for the remaining position. Its refund or future
    /// payout is a separate question governed by the listing's terms.
    pub fn total_principal(&self) -> Option<(&Asset, &Q)> {
        Some((self.asset.as_ref()?, self.basis.principal.as_ref()?))
    }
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
    /// Membership in a complete walk is independent of when the terms changed.
    pub last_seen_cut: u64,
    /// Wall clock (ns) when this solicitation was last stated, independent of `stamp`.
    pub last_seen_wall_ns: u64,
    pub cut: u64,
    pub stamp: Stamp,
}

impl RfqRecord {
    fn incompatible_exercise(&self, other: &Self) -> bool {
        fn disagree<T: Eq>(a: &Option<T>, b: &Option<T>) -> bool {
            matches!((a, b), (Some(x), Some(y)) if x != y)
        }
        let a = &self.details;
        let b = &other.details;
        self.listing != other.listing
            || disagree(&self.side, &other.side)
            || disagree(&self.qty, &other.qty)
            || disagree(&a.subaccount, &b.subaccount)
            || disagree(&a.order_id, &b.order_id)
            || disagree(&a.requester_order_id, &b.requester_order_id)
            || disagree(&a.yes_bid, &b.yes_bid)
            || disagree(&a.no_bid, &b.no_bid)
            || disagree(&a.yes_qty, &b.yes_qty)
            || disagree(&a.no_qty, &b.no_qty)
    }

    fn inherit_terms(&mut self, old: &Self) {
        if self.listing != old.listing {
            return;
        }
        if self.qty.is_none() && self.details.quote_id.is_some() && self.details.quote_id == old.details.quote_id {
            self.qty.clone_from(&old.qty);
        }
        if self.qty.is_none() && self.details.target_cost.is_none() {
            // A ticket can accept fewer contracts than the solicitation or either offer.
            if self.details.quote_id.is_none() {
                self.qty.clone_from(&old.qty);
            }
            self.details.target_cost.clone_from(&old.details.target_cost);
        }
        let details = &mut self.details;
        let previous = &old.details;
        if details.legs.is_empty() {
            details.legs.clone_from(&previous.legs);
        }
        details.allowed_leg_misses = details.allowed_leg_misses.or(previous.allowed_leg_misses);
        details.batch_child_index = details.batch_child_index.or(previous.batch_child_index);
        details.target_cost_excludes_fees = details.target_cost_excludes_fees.or(previous.target_cost_excludes_fees);
        details.batch_id = details.batch_id.take().or_else(|| previous.batch_id.clone());
        details.collection_id = details.collection_id.take().or_else(|| previous.collection_id.clone());
        details.tick_size = details.tick_size.take().or_else(|| previous.tick_size.clone());
        details.yes_bid = details.yes_bid.take().or_else(|| previous.yes_bid.clone());
        details.no_bid = details.no_bid.take().or_else(|| previous.no_bid.clone());
        details.yes_qty = details.yes_qty.take().or_else(|| previous.yes_qty.clone());
        details.no_qty = details.no_qty.take().or_else(|| previous.no_qty.clone());
        details.subaccount = details.subaccount.or(previous.subaccount);
        details.confirmation_deadline = details.confirmation_deadline.take()
            .or_else(|| previous.confirmation_deadline.clone());
        details.execution_deadline = details.execution_deadline.take()
            .or_else(|| previous.execution_deadline.clone());
        details.order_id = details.order_id.take().or_else(|| previous.order_id.clone());
        details.requester_order_id = details.requester_order_id.take()
            .or_else(|| previous.requester_order_id.clone());
        self.side = self.side.or(old.side);
        self.price = self.price.take().or_else(|| old.price.clone());
    }

    // A page or stream retransmission cannot restart an exercise window.
    fn same_terms(&self, other: &Self) -> bool {
        if self.action != other.action || self.listing != other.listing || self.side != other.side
            || self.qty != other.qty || self.price != other.price
        {
            return false;
        }
        let mut details = self.details.clone();
        details.sending_ts.clone_from(&other.details.sending_ts);
        details == other.details
    }
}

/// Ordered key uniquely identifying one concrete acquisition obligation.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ObligationKey {
    ParentAgreement(Key),
    GoverningSource(Key),
    GoverningBody(Key, Vec<u8>),
}

/// Identified acquisition obligation naming the exact missing artifact.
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
    pub normative_conflicts: usize,
}

impl AcquisitionGapSummary {
    pub fn total_acquisition_gaps(&self) -> usize {
        self.parent_agreements_missing
            + self.governing_sources_unfetched
            + self.governing_bodies_missing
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
    fn scalar(&self, param_code: &[u8]) -> Option<&Q> {
        for p in &self.params {
            if p.quantity.id().code() == param_code {
                if let ParamValue::Scalar { value } = &p.value {
                    return Some(value);
                }
            }
        }
        None
    }

    /// Origin qualification is part of the agreement registry, not a
    /// search for a first listing with matching display text.
    pub fn belongs_to(&self, origin: &str) -> bool {
        Self::registry_belongs_to(self.agreement.id().registry(), origin)
    }

    /// Qualify a registry before materializing the declaration.
    pub fn registry_belongs_to(registry: &[u8], origin: &str) -> bool {
        stored::registry_belongs_to(registry, origin)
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



impl SharedBookMirrorRule {
    pub(crate) fn alias_code(&self, code: &str) -> Option<String> {
        mirror_code(code, &self.canonical_suffix, &self.mirror_suffix)
    }
}

fn mirror_code(code: &str, from: &str, to: &str) -> Option<String> {
    let bytes = code.as_bytes();
    let msuf = from.as_bytes();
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
    Some(format!("{prefix}{to}"))
}






/// Official payout determination / settlement fix for a listing.
#[derive(Clone, PartialEq, Eq)]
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
#[derive(Clone, PartialEq, Eq)]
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
    /// Every complete inventory received since custody began whose quantities differ from the
    /// one kept before it, by its cut: its receipt on the wall clock and its quantities.
    pub snapshots: BTreeMap<u64, (u64, BTreeMap<Key, Q>)>,
    pub latest_posting_cut: Option<u64>,
    last_quantity_change: u64,
    execution_span: Option<keeper::ExecutionSpan>,
    pub conflicts: Vec<String>,
    pub posting_terms: BTreeMap<(Key, String), PostingEvidence>,
    pub occurrences: BTreeMap<u64, Occurrence>,
    pub occurrence_sources: BTreeMap<u64, Vec<OccurrenceSource>>,
    pub posting_inputs: BTreeMap<String, PostingInputs>,
    pub evidence_cut: u64,
    pub published_posting_terms: BTreeMap<u64, (PostingTerm, SourceVersion)>,
    /// How many position postings, and how many attestations, the ledger has taken.
    postings_held: u64,
    attestations_held: u64,
    /// The conservation law's standing state for the account's positions ([`PositionLaw`]).
    pub law: PositionLaw,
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
        // The inventory names the instruments the account holds. Each one's quantity is its
        // latest attestation at or since the inventory's: a venue that restates one instrument
        // between inventories (TWS, on every account update) states that instrument now.
        for (key, pinned) in inventory {
            let record = self.positions.get(key)?.attestation.as_ref()?;
            if record.cut < *pinned {
                return None;
            }
            quantities.insert(key.clone(), record.qty.clone());
        }
        Some(quantities)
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
        if let Some(held) = self.attestations_held.checked_add(1) {
            self.attestations_held = held;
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

/// The records the view holds of one account, by kind ([`View::records_held`]).
#[derive(Default, PartialEq, Eq)]
struct RecordsHeld {
    counts: [usize; 14],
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
    pub postings: BTreeMap<String, PostingRecord>,
    pub fills: Executions,
    pub orders: BTreeMap<String, OrderRecord>,
    /// Nonterminal exchange order ids, indexed independently of whether
    /// their governing terms have arrived or the order has a client id.
    live_orders: BTreeSet<String>,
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
    /// Every statement of total cash, by the cut of its receipt. The conservation law opens the
    /// account at one of them and explains every later one.
    pub cash_attestations: BTreeMap<u64, CashAttested>,
    pub conflicts: Vec<String>,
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
    /// The conservation law's standing state for this ledger's cash ([`CashLaw`]).
    pub law: CashLaw,
    /// The partition of this ledger's cash by settlement claim, as a standing state
    /// ([`Claims`]).
    pub claims: Claims,
}

impl AccountLedger {
    fn new(origin: String, account: String, asset: Asset) -> Self {
        Self {
            origin,
            account,
            asset,
            postings: BTreeMap::new(),
            fills: Executions::default(),
            orders: BTreeMap::new(),
            live_orders: BTreeSet::new(),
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
            law: CashLaw::default(),
            claims: Claims::default(),
        }
    }

    /// Re-evaluate every settlement claim on `listing_key` against the ledger's recorded four-way
    /// fills, binding cash application strictly once causal fill intents establish the discharged
    /// `(yes_claim, no_claim)` decomposition. Returns the updated `(posting_id, effective_at,
    /// Reconcile any recorded settlement claims for `listing_key`, returning `(posting_id, is_new)`
    /// for every posting created, updated, or removed so stepped states advance without deriving.
    fn reconcile_settlement_claims_for(&mut self, listing_key: &Key) -> Vec<(String, bool)> {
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
                        claim.applied_cash = Some(explicit);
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
                        claim.applied_cash = Some(explicit);
                        updates.push((claim.posting_id.clone(), true));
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
                let mut is_new = false;
                let mut changed = false;
                match self.postings.get(&claim.posting_id) {
                    None => {
                        is_new = true;
                        changed = true;
                    }
                    Some(stands)
                        if stands.amount != cash
                            || stands.cut != posting_cut
                            || stands.effective_at != claim.effective_at =>
                    {
                        self.law.stale = true;
                        changed = true;
                    }
                    Some(_) => {}
                }
                if changed {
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
                }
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
                    if self
                        .posting_inputs
                        .get(&claim.posting_id)
                        .and_then(|old| old.order_id.as_ref())
                        .is_some()
                    {
                        self.law.stale = true;
                    }
                    self.posting_inputs
                        .insert(claim.posting_id.clone(), next_inputs);
                    self.occurrences.remove(&claim.occurrence_id);
                    self.posting_terms.remove(&claim.posting_id);
                    changed = true;
                }
                claim.bound_yes_claim = Some(yes_claim.clone());
                claim.bound_no_claim = Some(no_claim.clone());
                claim.applied_cash = Some(cash);
                if changed {
                    updates.push((claim.posting_id.clone(), is_new));
                }
            } else if claim.applied_cash.is_some() {
                self.law.stale = true;
                self.postings.remove(&claim.posting_id);
                self.posting_inputs.remove(&claim.posting_id);
                self.occurrences.remove(&claim.occurrence_id);
                self.posting_terms.remove(&claim.posting_id);
                claim.bound_yes_claim = None;
                claim.bound_no_claim = None;
                claim.applied_cash = None;
                updates.push((claim.posting_id.clone(), false));
            }
        }
        updates
    }

    /// Exact cumulative fill-quantity consistency check for one order via `exact::cumulative`.
    /// Returns `None` when `order_id` is absent from this account's order table.
    pub fn check_order_cumulative(&self, order_id: &str) -> Option<Cumulative> {
        let order = self.orders.get(order_id)?;
        let stated_filled = match &order.filled {
            Some(q) => Opt::Some { value: q.clone() },
            None => Opt::None,
        };
        Some(self.fills.compare(order_id, &stated_filled, order.terminal))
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

    /// Why no statement since custody began opens the account: how many there are, and the
    /// postings the latest of them does not place.
    fn no_opening(
        &self,
        custody: u64,
        own: &BTreeSet<String>,
        clock: Option<ClockBound>,
    ) -> PoolCause {
        let statements = self.cash_attestations.range(custody..).count();
        let unplaced = match self.cash_attestations.range(custody..).next_back() {
            Some((cut, attested)) => {
                let stated = Stated {
                    cut: *cut,
                    received_wall_ns: attested.received_wall_ns,
                    as_of: attested.as_of.as_ref(),
                };
                self.postings
                    .iter()
                    .filter(|(id, posting)| {
                        !posting.amount.is_zero()
                            && place(&self.placeable(id, posting, own), &stated, clock)
                                == Placement::Unplaced
                    })
                    .map(|(id, _)| id.clone())
                    .collect()
            }
            None => Vec::new(),
        };
        PoolCause::NoOpening {
            statements,
            unplaced,
        }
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
    place_reading(posting, stated, clock).0
}

/// [`place`], and whether the placement read the clock bound: a different bound may then place
/// the posting differently.
pub fn place_reading(
    posting: &Placeable,
    stated: &Stated,
    clock: Option<ClockBound>,
) -> (Placement, bool) {
    place_bounded(posting, stated, &ClockBounds::of(stated, clock))
}

/// What the clock bound places against one statement: the instants before which a booking was
/// before custody began, and after which it was after the statement's receipt. Read once for a
/// statement, whichever postings are placed against it.
pub struct ClockBounds {
    measured: bool,
    begun: Option<UtcInstant>,
    received: Option<UtcInstant>,
}

impl ClockBounds {
    pub fn of(stated: &Stated, clock: Option<ClockBound>) -> Self {
        match clock {
            // A bound past either end of the wall clock's range places nothing on that side.
            Some(clock) => Self {
                measured: true,
                begun: clock
                    .custody_wall_ns
                    .checked_sub(clock.bound_ns)
                    .map(utc_from_wall_ns),
                received: stated
                    .received_wall_ns
                    .checked_add(clock.bound_ns)
                    .map(utc_from_wall_ns),
            },
            None => Self {
                measured: false,
                begun: None,
                received: None,
            },
        }
    }
}

/// [`place`] against a statement whose clock bounds are already read.
pub fn place_bounded(
    posting: &Placeable,
    stated: &Stated,
    bounds: &ClockBounds,
) -> (Placement, bool) {
    if let (Some(at), Some(booked)) = (stated.as_of, posting.booked) {
        if at.clock() == booked.clock() {
            return (
                if booked.strictly_before(at) {
                    Placement::Within
                } else if at.strictly_before(booked) {
                    Placement::After
                } else {
                    Placement::Unplaced
                },
                false,
            );
        }
    }
    if posting.cut <= stated.cut {
        return (Placement::Within, false);
    }
    if posting.own {
        return (Placement::After, false);
    }
    match posting.booked {
        Some(booked) if bounds.measured => {
            let placement = if bounds
                .begun
                .as_ref()
                .is_some_and(|begun| booked.strictly_before(begun))
            {
                Placement::Within
            } else if bounds
                .received
                .as_ref()
                .is_some_and(|received| received.strictly_before(booked))
            {
                Placement::After
            } else {
                Placement::Unplaced
            };
            (placement, true)
        }
        Some(_) => (Placement::Unplaced, true),
        None => (Placement::Unplaced, false),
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
    /// Source admission uses only bytes whose digest and recorded length were checked when the
    /// state took them: kept whole, or, for a body the tape's blob store holds, kept by that
    /// digest. The blob-storage flag records physical availability; it does not replace retained
    /// evidence.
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

fn newer_than(a: &SourceRevision, b: &SourceRevision) -> bool {
    if a.supersedes.as_ref() == Some(&b.version.digest) {
        return true;
    }
    if b.supersedes.as_ref() == Some(&a.version.digest) {
        return false;
    }
    for pair in [
        (&a.published_at, &b.published_at),
        (&a.effective_at, &b.effective_at),
    ] {
        if let (Some(left), Some(right)) = pair {
            match left.ticks_ns().compare(right.ticks_ns()) {
                Cmp::Greater => return true,
                Cmp::Less => return false,
                Cmp::Equal => {}
            }
        }
    }
    false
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
        if self.has_conflict() {
            return None;
        }
        self.revisions.get(self.active_index)
    }

    pub fn has_conflict(&self) -> bool {
        !self.conflicts.is_empty()
    }

    /// Record one issuer-served revision into canonical publication/amendment order (never using
    /// fetch arrival order to override legal precedence).
    /// Returns `true` when the lineage actually changed (new revision, new body, new precedence
    /// metadata, or recovery from unavailability); returns `false` on an unchanged restatement.
    fn record_revision(&mut self, incoming: SourceRevision) -> bool {
        let had_unavail = self.unavailable.take().is_some();
        let cut = incoming.observed_cut;
        if let Some(existing) = self
            .revisions
            .iter_mut()
            .find(|r| r.version.digest == incoming.version.digest)
        {
            let precedence_changed = (existing.published_at.is_none() && incoming.published_at.is_some())
                || (existing.effective_at.is_none() && incoming.effective_at.is_some())
                || (existing.supersedes.is_none() && incoming.supersedes.is_some());
            let body_arrived = existing.body.is_none() && incoming.body.is_some();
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
            // A checked body the blob store holds replaces the same bytes kept whole.
            if let Some(document) = incoming.body {
                if existing.body.is_none() || document.is_stored() {
                    existing.body = Some(document);
                }
            }
            if existing.body_len.is_none() {
                existing.body_len = incoming.body_len;
            }
            if incoming.body_stored {
                existing.body_stored = true;
            }
            if !precedence_changed && !body_arrived {
                return had_unavail;
            }
            // A late amendment link or verified body is part of the evidence cut
            // even when the bytes have already been observed.
            existing.record = incoming.record;
            if !precedence_changed && !self.has_conflict() {
                return true;
            }
        } else {
            self.revisions.push(incoming);
        }
        self.resolve_precedence(cut);
        true
    }

    /// Only this source's editions participate. An amendment eliminates its
    /// predecessors, never an incomparable head. Visit from newest to oldest
    /// so a cycle cannot manufacture a unique winner.
    fn resolve_precedence(&mut self, cut: u64) {
        let mut newer: Vec<_> = self.revisions.iter().map(|edition| {
            self.revisions.iter().filter(|rival| newer_than(rival, edition)).count()
        }).collect();
        let mut heads: Vec<_> = (0..newer.len()).filter(|&i| newer[i] == 0).collect();
        let mut queue = heads.clone();
        while let Some(index) = queue.pop() {
            let edition = &self.revisions[index];
            for (other, count) in newer.iter_mut().enumerate() {
                if *count != 0 && newer_than(edition, &self.revisions[other]) {
                    *count -= 1;
                    if *count == 0 {
                        queue.push(other);
                    }
                }
            }
        }
        heads.extend((0..newer.len()).filter(|&i| newer[i] != 0));
        self.conflicts.clear();
        if let [only] = heads.as_slice() {
            self.active_index = *only;
            return;
        }
        let mut competing: Vec<_> = heads.into_iter().map(|i| self.revisions[i].clone()).collect();
        competing.sort_by(|a, b| a.version.digest.bytes().cmp(b.version.digest.bytes()));
        self.conflicts.push(NormativeConflict {
            source: self.source.clone(),
            competing,
            detected_cut: cut,
        });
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
#[derive(Clone, PartialEq, Eq)]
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

    /// Whether the venue's declaration states `term:can_close_early` as a boolean flag.
    pub fn can_close_early(&self) -> Option<bool> {
        let quantity = Quantity::of(Scoped::of(b"term", b"can_close_early"));
        let mut found: Option<bool> = None;
        for param in &self.params {
            if param.quantity == quantity {
                if let ParamValue::Flag { value } = &param.value {
                    match found {
                        None => found = Some(*value),
                        Some(prev) if prev == *value => {}
                        Some(_) => return None,
                    }
                }
            }
        }
        found
    }

    /// Strictly ex-ante scheduled expiry instant for predictive models: uses declared
    /// `term:close time` only when `can_close_early != Some(true)` (on early-closing contracts,
    /// `close_time` mutates to the realized determination instant and is hindsight), falling back
    /// solely to an explicit ex-ante `term:window_end` when declared.
    pub fn ex_ante_scheduled_expiry(&self) -> Option<UtcInstant> {
        if self.can_close_early() == Some(true) {
            return self.declared_settlement_window_end();
        }
        match self.scheduled_trading_close() {
            ScheduledTradingClose::Declared(instant) => Some(instant),
            ScheduledTradingClose::Absent | ScheduledTradingClose::Conflicting(_) => {
                self.declared_settlement_window_end()
            }
        }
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

/// Derived subscription of the order boundary. A clone or a restored
/// checkpoint must rebuild its own subscription from the live orders.
#[derive(Default)]
struct ReserveNotices(std::sync::Mutex<ReserveWatch>);

impl Clone for ReserveNotices {
    fn clone(&self) -> Self {
        Self::default()
    }
}

#[derive(Default)]
struct ReserveWatch {
    owner: std::sync::Weak<()>,
    watching: BTreeSet<ReserveKey>,
    changed: BTreeSet<ReserveKey>,
}

impl ReserveNotices {
    fn changed(&mut self, key: &ReserveKey) {
        let watch = self.0.get_mut().expect("reserve notices");
        if let Some(key) = watch.watching.take(key) {
            watch.changed.insert(key);
        }
    }
}

/// One cursor follows one live custody fold. A boundary switch, clone or
/// restore causes a cold rebind. New intents wait for their exclusive cut.
#[derive(Default)]
pub struct ReserveCursor {
    owner: std::sync::Arc<()>,
    pending: BTreeSet<(u64, ReserveKey)>,
}

impl ReserveCursor {
    pub fn register(&mut self, seq: u64, key: ReserveKey) {
        self.pending.insert((seq, key));
    }

    pub fn closed<'a>(
        &mut self,
        view: &View,
        live: impl Iterator<Item = (&'a ReserveKey, u64)>,
    ) -> Vec<ReserveKey> {
        let mut watch = view.reserve_notices.0.lock().expect("reserve notices");
        let owner = std::sync::Arc::downgrade(&self.owner);
        if !watch.owner.ptr_eq(&owner) {
            self.owner = std::sync::Arc::new(());
            *watch = ReserveWatch {
                owner: std::sync::Arc::downgrade(&self.owner),
                ..ReserveWatch::default()
            };
            self.pending = live.map(|(key, seq)| (seq, key.clone())).collect();
        }
        while self.pending.first().is_some_and(|(seq, _)| *seq < view.cut_u64()) {
            let (_, key) = self.pending.pop_first().expect("pending intent");
            watch.changed.insert(key);
        }
        let mut closed = Vec::new();
        // Removal and reappearance can occur between two reads. Only the
        // final reserve at this cut determines whether a guard can retire.
        for key in std::mem::take(&mut watch.changed) {
            if view.open_reserves.get(&key).is_none_or(|r| r.terminal_filled_cut.is_some()) {
                closed.push(key);
            } else {
                watch.watching.insert(key);
            }
        }
        closed
    }
}

// classified(estimated_band): venue RFQ invitations expire within tens of seconds; five minutes bounds unclosed solicitations without dropping live quote windows
const RFQ_OPEN_HORIZON_NS: i128 = 300_000_000_000;

#[derive(Default, Clone)]
struct RfqDeadlines {
    entries: BTreeSet<(i128, (String, String))>,
    ready: bool,
}

fn instant_ns(when: &UtcInstant) -> i128 {
    match when.ticks_ns() {
        Int::Zero => 0,
        Int::Of { sign: Sign::Neg, .. } => -1,
        Int::Of { sign: Sign::Pos, mag } => match mag.as_mag() {
            Mag::Small { value } => i128::from(*value),
            Mag::Wide { .. } => i128::MAX,
        },
    }
}

fn rfq_expiry_ns(row: &RfqRecord) -> i128 {
    if let Some(deadline) = &row.details.execution_deadline {
        return instant_ns(deadline);
    }
    if let Some(deadline) = &row.details.confirmation_deadline {
        return instant_ns(deadline);
    }
    i128::from(row.last_seen_wall_ns) + RFQ_OPEN_HORIZON_NS
}

/// One canonical world view folded from events.
#[derive(Default, Clone)]
pub struct View {
    cut: u64,
    session_start: u64,
    /// For each entity, the digest of the last declaration recorded for it
    /// ([`Event::declares`]).
    declared: BTreeMap<Vec<u8>, [u8; 32]>,
    /// Canonical order- and subset-invariant semantic guard digest per live `ListingDeclared` /
    /// `AgreementTerms` entity ([`Event::semantic_guard_digest`]), updated strictly when standing
    /// governing fields actually change.
    semantic_declared: BTreeMap<Vec<u8>, [u8; 32]>,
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
    /// Index of non-`RestingReward` keys in `venue_terms`, grouped by `origin`, so hot-path
    /// contract, fee, mirror, endpoint, and conservation lookups skip tens of thousands of
    /// `RestingReward` incentive periods with zero per-lookup allocation.
    structural_venue_terms: BTreeMap<String, BTreeSet<(String, String)>>,
    structural_terms_cache: std::sync::OnceLock<BTreeMap<String, Vec<VenueTermRecord>>>,
    reward_specs_cache: std::sync::OnceLock<Vec<crate::terms::RestingRewardSpec>>,
    venue_term_records: BTreeMap<(String, String), Vec<Mag>>,
    rfqs: BTreeMap<(String, String), RfqRecord>,
    rfq_deadlines: RfqDeadlines,
    quotes: BTreeMap<(String, String, String), RfqRecord>,
    liquidity_reservations: BTreeMap<ReserveKey, crate::liquidity::RecordedLiquidityReservation>,
    reservation_index: std::sync::OnceLock<reservations::Index>,
    liquidity_reservation_conflicts: BTreeSet<ReserveKey>,
    liquidity_dispatches: BTreeMap<ReserveKey, Vec<(u64, DispatchOutcome)>>,
    origin_epoch: BTreeMap<String, u64>,
    maintenance_active: BTreeMap<String, bool>,
    payout_fixes: BTreeMap<Key, PayoutFix>,
    official_releases: BTreeMap<ReleaseKey, OfficialReleaseState>,
    observations:
        BTreeMap<crate::release::Series, Vec<std::sync::Arc<crate::release::Observation>>>,
    lifecycle_signals: BTreeMap<Key, Vec<LifecycleRecord>>,
    clock_truths: BTreeMap<Key, ClockTruth>,
    accounts: BTreeMap<AccountKey, AccountLedger>,
    funding_index: funding::FundingIndex,
    bindings: readiness::Bindings,
    adoption: readiness::Adoption,
    reserve_notices: ReserveNotices,
    deliveries: std::sync::OnceLock<physical::Deliveries>,
    pub(crate) depth_events: crate::liquidity::DepthEvents,
    account_positions: BTreeMap<(String, String), AccountPositions>,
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
    order_id_to_client: orders::NativeOrders,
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
    /// What each completed walk or whole statement of an account's history established, by its
    /// stream (origin, account, channel) and its identity: the sources it was taken from. A later
    /// delivery of the same walk or statement is checked against it and never taken twice, across
    /// runs and restarts ([`Op::HistoryRevision`]).
    history_revisions: BTreeMap<(String, String, String), BTreeMap<String, Vec<SourceVersion>>>,
    /// The cut at which a record last added to or changed each account ([`Self::account_changed_at`]).
    account_changes: BTreeMap<(String, String), u64>,
    cash_readers: std::sync::OnceLock<law::Readers>,
    term_changes: std::sync::OnceLock<BTreeMap<(String, String), u64>>,
    /// Ended listings leave the state, except those our records name ([`retire`]).
    retirement: retire::Retirement,
    /// What custody holds of each pinned listing: the newest pin of it on the tape, by the catalog
    /// cut it was extracted at (`Op::PinListing`'s `held`), the same in every plane that folds pin
    /// records.
    pinned: BTreeMap<Key, crate::custody::Pinned>,
    /// Each endpoint's whole set of open listings, by (origin, channel, path), as its walks' pages
    /// state it (`Op::OpenSet`).
    open_sets: BTreeMap<(String, String, String), OpenSet>,
    /// Plane 1 Custody mode: drops public market data, forecasts, official releases, and unpinned
    /// catalog listings/agreements in O(1) before interning names or digests.
    custody_only: bool,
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

/// The members of one endpoint's whole set of open listings, as its walks' pages state them, and
/// its latest complete walk.
#[derive(Clone, Default)]
pub struct OpenSet {
    /// Each member and the cut of its latest page or explicit venue activation.
    pub members: BTreeMap<Key, (Agreement, u64)>,
    /// The latest complete walk: the cut of its first request and of its last page.
    pub completed: Option<(u64, u64)>,
    /// Each listing a complete walk of the endpoint closed by its absence, with that walk's last
    /// page's cut, until a page of the endpoint lists it again.
    pub closed: BTreeMap<Key, (Agreement, u64)>,
}

/// The cut a record states: a receipt's, below 2^64, so a [`Mag::Small`]; `None` for a
/// [`Mag::Wide`], which states no receipt and so orders before every one.
fn record_cut(record: &Mag) -> Option<u64> {
    match record {
        Mag::Small { value } => Some(*value),
        Mag::Wide { .. } => None,
    }
}

/// Records merged in order, each once, as [`View::inherit`] gathers them from an agreement and its
/// parents: whether a record is held already is decided by a set, where a scan of the list made a
/// merge quadratic in the records of a listing's series and event. A record is a receipt's cut,
/// below 2^64 and so always [`Mag::Small`] (a [`Mag::Wide`] is only ever a number at or above
/// it), and the set holds those; a wide one is checked against the list.
struct MergedRecords {
    list: Vec<Mag>,
    cuts: BTreeSet<u64>,
}

impl MergedRecords {
    fn of(list: Vec<Mag>) -> MergedRecords {
        let cuts = list
            .iter()
            .filter_map(|record| match record {
                Mag::Small { value } => Some(*value),
                Mag::Wide { .. } => None,
            })
            .collect();
        MergedRecords { list, cuts }
    }

    /// Add `record` after the others unless one equal to it is held.
    fn push(&mut self, record: &Mag) {
        let new = match record {
            Mag::Small { value } => self.cuts.insert(*value),
            Mag::Wide { .. } => !self.list.iter().any(|held| held == record),
        };
        if new {
            self.list.push(record.clone());
        }
    }
}

/// A batch of resolutions from one immutable view. A parent walk is valid
/// only inside this borrow, even when another cut has identical listing keys.
pub struct ListingResolver<'a> {
    view: &'a View,
    walks: ParentWalks<'a>,
}

impl<'a> ListingResolver<'a> {
    pub fn view(&self) -> &'a View {
        self.view
    }

    pub fn listing_with_lineage(&mut self, agreement: &Agreement) -> Option<(Listing, Vec<Key>)> {
        let raw = self.view.listings.get(&scoped_key(agreement.id()))?;
        Some(self.view.resolve_using(raw, self.view.current_utc().as_ref(), Some(&mut self.walks)))
    }

    /// Resolve `agreement` as of `at`, reusing cached parent walks across sibling listings.
    pub fn listing_at(&mut self, agreement: &Agreement, at: &UtcInstant) -> Option<Listing> {
        let raw = self.view.listings.get(&scoped_key(agreement.id()))?;
        Some(self.view.resolve_using(raw, Some(at), Some(&mut self.walks)).0)
    }
}

type ParentWalks<'a> = std::collections::HashMap<stored::Name, ParentWalk<'a>>;

/// A parent can be common to thousands of different combinations. Only
/// cache its own contribution, before applying any nearer field masks.
/// In particular a missing parent, a listing and an agreement are distinct.
struct ParentWalk<'a> {
    key: Key,
    source: Option<ParentSource<'a>>,
}

struct ParentSource<'a> {
    params: &'a [stored::StoredParam],
    records: &'a [Mag],
    agreement: bool,
    decoded: Vec<std::cell::OnceCell<Param>>,
}

/// Params merged in order, as [`View::inherit`] gathers them, with the positions of each
/// quantity's params indexed: a merge's test looks at the params of the quantity it adds alone,
/// where a scan of the list made it quadratic in a listing's params.
struct MergedParams {
    list: Vec<stored::StoredParam>,
    at: BTreeMap<stored::Name, Vec<usize>>,
}

impl MergedParams {
    fn of(list: Vec<stored::StoredParam>) -> MergedParams {
        let mut at: BTreeMap<stored::Name, Vec<usize>> = BTreeMap::new();
        for (position, param) in list.iter().enumerate() {
            at.entry(param.quantity).or_default().push(position);
        }
        MergedParams { list, at }
    }

    fn iter(&self) -> std::slice::Iter<'_, stored::StoredParam> {
        self.list.iter()
    }

    /// Whether a param equal to `param` is held: the same quantity and the same value.
    fn holds(&self, param: &stored::StoredParam) -> bool {
        self.at
            .get(&param.quantity)
            .is_some_and(|positions| positions.iter().any(|position| self.list.get(*position) == Some(param)))
    }

    fn push(&mut self, param: stored::StoredParam) {
        self.at.entry(param.quantity).or_default().push(self.list.len());
        self.list.push(param);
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

    /// Plane 1 Custody view: folds only authority, clocks, venue terms, governing sources,
    /// account/order/position/fill/cash/evidence events, and pinned listings + their parent chains.
    pub fn custody() -> Self {
        Self {
            custody_only: true,
            ..Self::default()
        }
    }

    /// Whether this view runs in Plane 1 Custody mode (dropping unpinned catalog and market data).
    pub fn is_custody_only(&self) -> bool {
        self.custody_only
    }

    /// Switch Plane 1 Custody mode on or off.
    pub fn set_custody_only(&mut self, custody_only: bool) {
        if self.custody_only != custody_only {
            self.adoption = Default::default();
        }
        self.custody_only = custody_only;
    }

    /// Whether Plane 1 Custody keeps `event`: always for `CustodyScope::Always`, only when its
    /// agreement is pinned for `CustodyScope::IfPinned`, and never for `CustodyScope::Never`.
    pub fn keeps_in_custody(&self, event: &Event) -> bool {
        match event.custody_scope() {
            CustodyScope::Always => true,
            CustodyScope::IfPinned(agreement) => self.is_pinned(agreement),
            CustodyScope::Never => false,
        }
    }

    /// Pin `listing` and every transitive parent agreement currently known for it in this view so
    /// custody keeps its declaration, parent chain, lifecycle, determinations, and settlement.
    pub fn pin_listing(&mut self, listing: &Agreement) {
        for key in self.agreement_lineage_keys(listing) {
            self.pin_key(&key);
        }
    }

    /// What custody holds of each pinned listing, as the newest pin record of it states.
    pub fn pinned(&self) -> impl Iterator<Item = &crate::custody::Pinned> {
        self.pinned.values()
    }

    /// What custody holds of the listing `key` names, where a pin record has pinned it.
    pub fn held_pin(&self, key: &Key) -> Option<&crate::custody::Pinned> {
        self.pinned.get(key)
    }

    /// Each endpoint's whole set of open listings, by (origin, channel, path).
    pub fn open_sets(&self) -> &BTreeMap<(String, String, String), OpenSet> {
        &self.open_sets
    }

    /// The members of the endpoint's open set that a complete walk begun at `began` omits: each
    /// one last stated before the walk's first request, and not among `stated`, its last page's.
    /// Every earlier page of the walk restated the members it listed at its own cut, after
    /// `began`, so those stay.
    pub fn open_set_omitted(
        &self,
        endpoint: &(String, String, String),
        began: u64,
        stated: &[Agreement],
    ) -> Vec<Agreement> {
        let listed: BTreeSet<Key> = stated.iter().map(|listing| scoped_key(listing.id())).collect();
        self.open_sets
            .get(endpoint)
            .into_iter()
            .flat_map(|set| set.members.iter())
            .filter(|(key, (_, at))| *at < began && !listed.contains(*key))
            .map(|(_, (listing, _))| listing.clone())
            .collect()
    }

    /// The listings among `stated`, a page of the endpoint's walk, that a complete walk of the
    /// endpoint closed by their absence and whose life its venue last stated is still that close:
    /// listed again, each is among the venue's open listings there once more. A listing whose
    /// venue stated its life since (a determination, its own close) is not among them, so a
    /// walk's listing never reopens what the venue itself ended.
    pub fn open_set_relisted(&self, endpoint: &(String, String, String), stated: &[Agreement]) -> Vec<Agreement> {
        let Some(set) = self.open_sets.get(endpoint) else {
            return Vec::new();
        };
        let mut seen = BTreeSet::new();
        stated
            .iter()
            .filter(|listing| {
                let key = scoped_key(listing.id());
                set.closed.get(&key).is_some_and(|(_, closed_at)| {
                    self.lifecycle(&endpoint.0, listing)
                        .is_some_and(|life| life.kind == LifecycleKind::Closed && life.cut == *closed_at)
                }) && self.payout_fix(listing).is_none() && seen.insert(key)
            })
            .cloned()
            .collect()
    }

    /// A page states `stated` as members of the endpoint's open set at `cut`; a complete walk's
    /// last page (`completes`, its first request's cut) also leaves the set holding only the
    /// members stated since, and is the set's latest completion.
    pub(crate) fn state_open_set(
        &mut self,
        origin: &str,
        channel: &str,
        path: &str,
        stated: &[Agreement],
        completes: Option<u64>,
        cut: u64,
    ) {
        let set = self
            .open_sets
            .entry((origin.to_owned(), channel.to_owned(), path.to_owned()))
            .or_default();
        for listing in stated {
            let key = scoped_key(listing.id());
            let was_closed = set.closed.remove(&key).is_some();
            let was_member = set.members.insert(key.clone(), (listing.clone(), cut)).is_some();
            if was_closed || !was_member {
                self.depth_events.listing(cut, key);
            }
        }
        if let Some(began) = completes {
            let (kept, left): (BTreeMap<_, _>, BTreeMap<_, _>) =
                std::mem::take(&mut set.members).into_iter().partition(|(_, (_, at))| *at >= began);
            set.members = kept;
            for (key, (listing, _)) in left {
                self.depth_events.listing(cut, key.clone());
                set.closed.insert(key, (listing, cut));
            }
            set.completed = Some((began, cut));
        }
    }

    /// Custody holds `held`, unless it holds a pin of the listing extracted at a later catalog cut:
    /// pins reach the tape from more than one sender, so a pin extracted earlier can be recorded
    /// later, and custody keeps the newer. Custody's own view takes the life `held` states as the
    /// venue stated it, at the cut and stamp it was stated at, not the pin record's.
    pub(crate) fn hold_pin(&mut self, held: &crate::custody::Pinned) {
        self.funding_index.clear();
        let key = scoped_key(held.listing.id());
        if self
            .pinned
            .get(&key)
            .is_some_and(|current| current.catalog_cut > held.catalog_cut)
        {
            return;
        }
        if self.custody_only {
            self.take_pinned_life(held);
        }
        self.bindings.repin(&key);
        self.adoption.adopted(&self.pinned, &key, &held.origin);
        self.pinned.insert(key, held.clone());
    }

    /// Custody's own view takes a pinned listing's life from its newest pin, as stated, and only
    /// where it is newer than what custody holds: a lifecycle record stated after the newest one it
    /// holds from that origin (a halt custody took directly at h is not reversed by a pin
    /// extracted before h and recorded after it), and a determination where none stands, or where
    /// a preliminary one stands that the pin's is final to or stated after.
    fn take_pinned_life(&mut self, held: &crate::custody::Pinned) {
        if let Some(record) = &held.lifecycle {
            let records = self
                .lifecycle_signals
                .entry(scoped_key(record.target.id()))
                .or_default();
            if records
                .iter()
                .rev()
                .find(|r| r.origin == record.origin)
                .is_none_or(|newest| newest.cut < record.cut)
            {
                records.push(record.clone());
            }
        }
        if let Some(fix) = &held.payout_fix {
            let key = scoped_key(fix.listing.id());
            if self.payout_fixes.get(&key).is_none_or(|existing| {
                existing.preliminary
                    && (!fix.preliminary || record_cut(&existing.record) < record_cut(&fix.record))
            }) {
                self.payout_fixes.insert(key, fix.clone());
            }
        }
    }

    /// Every agreement in `agreement`'s current inheritance lineage (itself plus every transitive
    /// `ParamValue::Agreement` parent currently held in `self.listings` or `self.agreements`).
    pub fn agreement_lineage(&self, agreement: &Agreement) -> Vec<Agreement> {
        self.agreement_lineage_keys(agreement)
            .into_iter()
            .map(|(reg, code)| Agreement::of(Scoped::of(&reg, &code)))
            .collect()
    }

    /// Extract a complete, self-contained [`crate::custody::PinListing`] for `(origin, listing)`
    /// from this view (used by Plane 3's catalog service and custody tests so zero translation
    /// glue exists between Plane 3 and Plane 1). Returns `None` if `listing` is not declared.
    ///
    /// Each cited document goes into the pin whole: a body the view keeps by its digest is read
    /// through `read`, the blob read of the tape the view was folded from
    /// ([`crate::source::RetainedSourceDocument::bytes`]). A cited body that cannot be read so,
    /// with no read given, a failed read, or bytes that are not its digest's or its length, is
    /// refused by name, so a pin never goes out short of a document it cites.
    pub fn extract_pin_listing(
        &self,
        origin: &str,
        listing: &Agreement,
        catalog_chain: [u8; 32],
        read: Option<crate::source::BlobRead<'_>>,
    ) -> Result<Option<crate::custody::PinListing>, String> {
        let root_key = scoped_key(listing.id());
        let Some(raw) = self.listings.get(&root_key) else {
            return Ok(None);
        };
        let constituting_source = Source::of(self.names.scoped(raw.constituting_source));
        let params: Vec<Param> = raw.params.iter().map(|p| self.names.param(p)).collect();
        let legs: Vec<Leg> = raw.legs.iter().map(|l| self.names.leg(l)).collect();

        // Walk the full transitive parent chain via FIFO BFS (same order as `Self::inherit`).
        let mut agreements: Vec<(Agreement, Vec<Param>)> = Vec::new();
        let mut seen_agreements: BTreeSet<Key> = BTreeSet::new();
        let mut queue: VecDeque<Key> = VecDeque::new();
        // Include same-agreement terms if any exist in `self.agreements`.
        if let Some(entry) = self.agreements.get(&root_key) {
            let own_params: Vec<Param> = entry.params.iter().map(|p| self.names.param(p)).collect();
            for p in &own_params {
                if let ParamValue::Agreement { agreement } = &p.value {
                    queue.push_back(scoped_key(agreement.id()));
                }
            }
            seen_agreements.insert(root_key.clone());
            agreements.push((listing.clone(), own_params));
        }
        for p in &params {
            if let ParamValue::Agreement { agreement } = &p.value {
                queue.push_back(scoped_key(agreement.id()));
            }
        }
        while let Some(pk) = queue.pop_front() {
            if !seen_agreements.insert(pk.clone()) {
                continue;
            }
            let parent_ag = Agreement::of(Scoped::of(&pk.0, &pk.1));
            if let Some(entry) = self.agreements.get(&pk) {
                let p_params: Vec<Param> =
                    entry.params.iter().map(|p| self.names.param(p)).collect();
                for p in &p_params {
                    if let ParamValue::Agreement { agreement } = &p.value {
                        queue.push_back(scoped_key(agreement.id()));
                    }
                }
                agreements.push((parent_ag, p_params));
            } else if let Some(parent_listing) = self.listings.get(&pk) {
                let p_params: Vec<Param> = parent_listing
                    .params
                    .iter()
                    .map(|p| self.names.param(p))
                    .collect();
                for p in &p_params {
                    if let ParamValue::Agreement { agreement } = &p.value {
                        queue.push_back(scoped_key(agreement.id()));
                    }
                }
                agreements.push((parent_ag, p_params));
            }
        }

        // Collect all cited governing sources that have active retained bytes.
        let mut cited_source_keys: BTreeSet<Key> = BTreeSet::new();
        cited_source_keys.insert(scoped_key(constituting_source.id()));
        for p in params
            .iter()
            .chain(agreements.iter().flat_map(|(_, ps)| ps.iter()))
        {
            if let ParamValue::Source { source } = &p.value {
                cited_source_keys.insert(scoped_key(source.id()));
            }
        }
        let mut sources = Vec::new();
        for sk in cited_source_keys {
            let Some(lineage) = self.source_lineages.get(&sk) else {
                continue;
            };
            let Some(rev) = lineage.active() else {
                continue;
            };
            let Some(doc) = &rev.body else {
                continue;
            };
            sources.push(crate::custody::PinnedSource {
                source: rev.version.source.clone(),
                digest: rev.version.digest.clone(),
                content_type: rev.content_type.clone(),
                version_tag: rev.version_tag.clone(),
                published_at: rev.published_at.clone(),
                effective_at: rev.effective_at.clone(),
                body: doc.bytes(read)?.into_owned(),
            });
        }

        let lifecycle = self
            .lifecycle_signals
            .get(&root_key)
            .and_then(|records| records.iter().rev().find(|record| record.origin == origin).cloned());
        let payout_fix = self.payout_fixes.get(&root_key).cloned();
        let settlement_finalized = payout_fix.as_ref().is_some_and(|f| !f.preliminary);

        Ok(Some(crate::custody::PinListing {
            origin: origin.to_owned(),
            listing: listing.clone(),
            constituting_source,
            params,
            legs,
            agreements,
            sources,
            lifecycle,
            payout_fix,
            settlement_finalized,
            catalog_cut: self.cut_u64(),
            catalog_chain,
        }))
    }

    /// Check whether applying `pin` to this view conflicts with any already-held declaration,
    /// parent agreement parameter, or final determination.
    ///
    /// Exact restatements and additive/monotone lifecycle or determination re-pins pass (`Ok(())`);
    /// conflicting restatements of `constituting_source`, `legs`, existing parameters, or final
    /// determinations fail closed.
    pub fn check_pin_conflicts(
        &self,
        pin: &crate::custody::PinListing,
    ) -> Result<(), &'static str> {
        // Against what custody holds, as the tape's pin records state it ([`Self::pinned`]), so
        // every plane that folds a pin record accepts or refuses it as custody does.
        let restates = |held: &[Param], incoming: &[Param]| {
            incoming.iter().any(|new| {
                held.iter()
                    .any(|old| old.quantity == new.quantity && old.value != new.value)
            })
        };
        if let Some(held) = self.pinned.get(&scoped_key(pin.listing.id())) {
            if held.constituting_source != pin.constituting_source {
                return Err("pin_listing_conflicting_constituting_source");
            }
            if !held.legs.is_empty() && !pin.legs.is_empty() && held.legs != pin.legs {
                return Err("pin_listing_conflicting_legs");
            }
            if restates(&held.params, &pin.params) {
                return Err("pin_listing_conflicting_listing_param");
            }
            if let (Some(existing_pf), Some(incoming_pf)) = (&held.payout_fix, &pin.payout_fix) {
                if !existing_pf.preliminary
                    && !incoming_pf.preliminary
                    && (existing_pf.value != incoming_pf.value
                        || existing_pf.unit != incoming_pf.unit)
                {
                    return Err("pin_listing_conflicting_final_payout_fix");
                }
            }
        }
        for (agreement, incoming) in &pin.agreements {
            for held in self.pinned.values() {
                for (other, params) in &held.agreements {
                    if other == agreement && restates(params, incoming) {
                        return Err("pin_listing_conflicting_agreement_param");
                    }
                }
            }
        }
        Ok(())
    }

    /// Every `(origin, listing)` referenced by our accounts, positions, fills, orders, settlement
    /// claims, open reserves, or liquidity reservations whose declaration (`ListingDeclared`) is
    /// not yet held in this view.
    ///
    /// Custody uses this to trigger immediate Plane 3 pinning for adopted held orders, fills, or
    /// positions on restart so no listing rests unpinned.
    pub fn unpinned_account_listings(&self) -> Vec<(String, Agreement)> {
        let catalog;
        let missing = if self.custody_only {
            self.adoption.0.get_or_init(|| self.missing_references())
        } else {
            catalog = self.missing_references();
            &catalog
        };
        missing.keys().map(|(origin, (reg, code))| {
            (origin.clone(), Agreement::of(Scoped::of(reg, code)))
        }).collect()
    }

    fn missing_references(&self) -> BTreeMap<(String, Key), usize> {
        let mut missing = BTreeMap::new();
        let mut reference = |(origin, key): (String, Key)| {
            let held = if self.custody_only {
                self.held_pin(&key).is_some_and(|pin| pin.origin == origin)
            } else {
                self.listings.contains_key(&key)
            };
            if !held && !key.1.is_empty() {
                *missing.entry((origin, key)).or_default() += 1;
            }
        };
        for ledger in self.accounts.values() {
            for fill in ledger.fills.values() {
                reference((ledger.origin.clone(), scoped_key(fill.listing.id())));
            }
            for order in ledger.orders.values() {
                reference((ledger.origin.clone(), scoped_key(order.listing.id())));
            }
            for inputs in ledger.order_fee_inputs.values() {
                reference((ledger.origin.clone(), scoped_key(inputs.listing.id())));
            }
            for claim in ledger.settlement_claims.values() {
                reference((ledger.origin.clone(), scoped_key(claim.listing.id())));
            }
            for leg in ledger.wallet_legs.values() {
                reference((ledger.origin.clone(), scoped_key(leg.listing.id())));
            }
        }
        for ((origin, _), positions) in &self.account_positions {
            for key in positions.positions.keys() {
                reference((origin.clone(), key.clone()));
            }
            if let Some(inventory) = &positions.inventory {
                for key in inventory.keys() {
                    reference((origin.clone(), key.clone()));
                }
            }
            for inputs in positions.posting_inputs.values() {
                reference((origin.clone(), scoped_key(inputs.listing.id())));
            }
        }
        for reserve in self.open_reserves.values() {
            if let Some(listing) = &reserve.listing {
                reference((reserve.origin.clone(), scoped_key(listing.id())));
            }
        }
        for reservation in self.liquidity_reservations.values() {
            for route in &reservation.uses {
                reference((
                    route.native.origin.clone(),
                    scoped_key(route.native.listing.id()),
                ));
            }
        }
        missing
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

    /// Canonical merged standing-state [`crate::event::canonical_listing_digest`] /
    /// [`crate::event::canonical_agreement_digest`] of `entity` (`b'L'` / `b'A'`) for
    /// [`crate::SemanticGuard`] verification. Served from the derived cache during live folding
    /// and derived identically from persisted `listings`/`agreements` after checkpoint restore
    /// (preserving exact `View` checkpoint form compatibility).
    pub fn semantic_declared(&self, entity: &[u8]) -> Option<[u8; 32]> {
        if let Some(&cached) = self.semantic_declared.get(entity) {
            return Some(cached);
        }
        let (&kind, rest) = entity.split_first()?;
        let id = match crate::encoding::decode_all::<Scoped>(rest) {
            Ok(id) => id,
            Err(_) => return None,
        };
        let key = scoped_key(&id);
        match kind {
            b'L' => {
                let existing = self.listings.get(&key)?;
                let listing = Agreement::of(id);
                let source = Source::of(self.names.scoped(existing.constituting_source));
                let params: Vec<Param> = existing
                    .params
                    .iter()
                    .map(|p| self.names.param(p))
                    .collect();
                let legs: Vec<Leg> = existing.legs.iter().map(|l| self.names.leg(l)).collect();
                Some(crate::event::canonical_listing_digest(
                    &listing, &source, &params, &legs,
                ))
            }
            b'A' => {
                let entry = self.agreements.get(&key)?;
                if entry.records.is_empty() {
                    return None;
                }
                let agreement = Agreement::of(id);
                let params: Vec<Param> =
                    entry.params.iter().map(|p| self.names.param(p)).collect();
                Some(crate::event::canonical_agreement_digest(&agreement, &params))
            }
            _ => None,
        }
    }

    /// SHA-256 content digest of the currently active governing document for `key`, or `None` when
    /// unacquired, unavailable, or in normative conflict.
    pub fn source_content_digest(&self, key: &Key) -> Option<[u8; 32]> {
        let lineage = self.source_lineages.get(key)?;
        match lineage.resolution() {
            SourceResolution::Active { version, .. } => {
                let bytes = version.digest.bytes();
                let mut out = [0u8; 32];
                if bytes.len() == out.len() {
                    out.copy_from_slice(bytes);
                    Some(out)
                } else {
                    None
                }
            }
            SourceResolution::NormativeConflict { .. }
            | SourceResolution::Unavailable { .. }
            | SourceResolution::Unacquired => None,
        }
    }

    /// Check whether a [`crate::SemanticGuard`] still holds against this view at wall clock
    /// `wall_ns`. Checks `valid_until_ns`, every watched listing/ancestor declaration digest held
    /// by this view, open/undetermined status of every watched listing, and bound governing-source
    /// digests. Fails closed with a specific static reason on any breach.
    pub fn check_semantic_guard(
        &self,
        guard: &crate::SemanticGuard,
        wall_ns: u64,
    ) -> Result<(), &'static str> {
        if guard.valid_until_ns.is_some_and(|until| wall_ns >= until) {
            return Err("semantic_guard_expired");
        }
        for (decl_key, expected) in &guard.declarations {
            if self
                .semantic_declared(decl_key)
                .is_some_and(|actual| actual != *expected)
            {
                return Err("semantic_guard_declaration_changed");
            }
        }
        for listing_key in &guard.open_listings {
            let ag = Agreement::of(Scoped::of(&listing_key.0, &listing_key.1));
            if self.payout_fix(&ag).is_some() || self.is_retired(&ag) {
                return Err("semantic_guard_listing_not_open");
            }
            if let Some(latest) = self.lifecycle_signals.get(listing_key).and_then(|v| v.last()) {
                if matches!(
                    latest.kind,
                    LifecycleKind::Halted
                        | LifecycleKind::Closed
                        | LifecycleKind::Finalized
                        | LifecycleKind::CorporateAction
                ) {
                    return Err("semantic_guard_listing_not_open");
                }
            }
        }
        for (source_key, expected_sha) in &guard.sources {
            if let Some(lineage) = self.source_lineages.get(source_key) {
                match lineage.resolution() {
                    SourceResolution::Active { version, .. }
                        if version.digest.bytes() == expected_sha.as_slice() => {}
                    SourceResolution::Active { .. }
                    | SourceResolution::NormativeConflict { .. }
                    | SourceResolution::Unavailable { .. } => {
                        return Err("semantic_guard_source_changed");
                    }
                    SourceResolution::Unacquired => {}
                }
            }
        }
        Ok(())
    }

    /// Earliest future `ContractSpec` / `TradingClose` effective boundary (strictly `> wall_ns`)
    /// matching `(origin, listing)`. Used to cap a [`crate::SemanticGuard`]'s `valid_until_ns`.
    pub fn next_structural_term_boundary_after(
        &self,
        origin: &str,
        listing: &Listing,
        wall_ns: u64,
    ) -> Option<u64> {
        let Ok(code) = std::str::from_utf8(listing.agreement.id().code()) else {
            return None;
        };
        let mut ctx: Option<BTreeMap<String, String>> = None;
        let mut earliest: Option<u64> = None;
        for term in self.all_structural_venue_terms() {
            if term.origin != origin
                || !matches!(
                    term.rule,
                    VenueTermRule::ContractSpec(_) | VenueTermRule::TradingClose { .. }
                )
            {
                continue;
            }
            if term.effective_from.is_none() && term.effective_until.is_none() {
                continue;
            }
            let scope_matches = if term.scope.role.is_some() {
                false
            } else if term.scope.when.is_empty() {
                true
            } else {
                let map = ctx.get_or_insert_with(|| {
                    crate::terms::build_term_context(code, Some(listing), &[])
                });
                crate::terms::scope_specificity(&term.scope, None, map).is_some()
            };
            if !scope_matches {
                continue;
            }
            for instant in term.effective_from.iter().chain(&term.effective_until) {
                let ns = match instant.ticks_ns() {
                    Int::Zero => Some(0u64),
                    Int::Of { sign: Sign::Pos, mag } => {
                        let m = mag.as_mag();
                        (m.limb_len() <= 1).then(|| m.limb_at(0))
                    }
                    Int::Of { sign: Sign::Neg, .. } => None,
                };
                if let Some(boundary) = ns.filter(|&b| b > wall_ns) {
                    earliest = Some(match earliest {
                        Some(prior) => prior.min(boundary),
                        None => boundary,
                    });
                }
            }
        }
        earliest
    }

    /// The canonical declaration keys of current listings only. A restored recorder
    /// needs neither a resolved copy of every contract nor tombstones of retired ones.
    pub fn listed_entities(&self) -> impl ExactSizeIterator<Item = Vec<u8>> + '_ {
        self.listings.keys().map(|(registry, code)| {
            crate::event::declaration_key(b'L', &Scoped::of(registry, code))
        })
    }

    /// Test local declaration evidence at the paired receipt before expanding
    /// inheritance. A missing record cannot establish an unchanged declaration.
    pub fn declaration_changed_at(&self, event: &Event, cut: u64) -> bool {
        let last = if let Event::ListingDeclared { listing, .. } = event {
            self.listings.get(&scoped_key(listing.id())).and_then(|entry| entry.records.last())
        } else if let Event::AgreementTerms { agreement, .. } = event {
            self.agreements.get(&scoped_key(agreement.id())).and_then(|entry| entry.records.last())
        } else {
            return true;
        };
        last.and_then(record_cut).is_none_or(|record| record >= cut)
    }

    /// Whether applying `event` at `cut` would leave every persistent field of this view
    /// unchanged (after advancing `(cut, stamp)`).
    ///
    /// Covers standing declarations (`ListingDeclared` and `AgreementTerms`) restated identically
    /// by periodic whole-set REST crawls: skipping `Op::Apply` for them eliminates redundant
    /// catalog ring/ops-ledger writes while preserving exact `View::encode()`, `Op::OpenSet`,
    /// retirement, and pin propagation semantics.
    pub fn is_unchanged_declaration(&self, cut: u64, event: &Event) -> bool {
        let (kind, target) = if let Event::ListingDeclared { listing, .. } = event {
            (b'L', listing)
        } else if let Event::AgreementTerms { agreement, .. } = event {
            (b'A', agreement)
        } else {
            return false;
        };
        if self.has_pending_retirement(cut) {
            return false;
        }
        let entity = crate::event::declaration_key(kind, target.id());
        let Some(prev_digest) = self.declared.get(&entity) else {
            return false;
        };
        if self.restates_retired(event) {
            return *prev_digest == event.declaration_digest();
        }
        let key = scoped_key(target.id());
        let mut scratch = Vec::new();
        if let Event::ListingDeclared {
            listing,
            constituting_source,
            params,
            legs,
        } = event
        {
            let Some(existing) = self.listings.get(&key) else {
                return false;
            };
            if self.names.find_name(constituting_source.id())
                != Some(existing.constituting_source)
            {
                return false;
            }
            let mut seen_quantities = BTreeSet::new();
            for p in params.iter().rev() {
                if !seen_quantities.insert((p.quantity.id().registry(), p.quantity.id().code())) {
                    continue;
                }
                let Some(stored) = self.names.find_param_with(p, &mut scratch) else {
                    return false;
                };
                if !existing.params.contains(&stored) {
                    return false;
                }
            }
            if !legs.is_empty() {
                if existing.legs.len() != legs.len() {
                    return false;
                }
                for (expected, incoming) in existing.legs.iter().zip(legs) {
                    if self.names.find_leg_with(incoming, &mut scratch).as_ref() != Some(expected)
                    {
                        return false;
                    }
                }
            }
            if self.is_pinned(listing) {
                for p in params {
                    if let ParamValue::Agreement { agreement } = &p.value {
                        if !self.is_pinned(agreement) {
                            return false;
                        }
                    }
                }
            }
            return true;
        }
        if let Event::AgreementTerms { agreement, params } = event {
            let Some(entry) = self.agreements.get(&key) else {
                return self.is_dead_reward_agreement_params(&key, params)
                    && *prev_digest == event.declaration_digest();
            };
            if entry.records.is_empty() {
                return false;
            }
            let mut seen_quantities = BTreeSet::new();
            for p in params.iter().rev() {
                if !seen_quantities.insert((p.quantity.id().registry(), p.quantity.id().code())) {
                    continue;
                }
                let Some(stored) = self.names.find_param_with(p, &mut scratch) else {
                    return false;
                };
                if !entry.params.contains(&stored) {
                    return false;
                }
            }
            if self.is_pinned(agreement) {
                for p in params {
                    if let ParamValue::Agreement { agreement: parent } = &p.value {
                        if !self.is_pinned(parent) {
                            return false;
                        }
                    }
                }
            }
            return true;
        }
        false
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

    fn cached_structural_terms(&self) -> &BTreeMap<String, Vec<VenueTermRecord>> {
        self.structural_terms_cache.get_or_init(|| {
            let mut out = BTreeMap::new();
            for (origin, keys) in &self.structural_venue_terms {
                let mut list = Vec::with_capacity(keys.len());
                for key in keys {
                    if let Some(term) = self.venue_terms.get(key) {
                        list.push(term.clone());
                    }
                }
                out.insert(origin.clone(), list);
            }
            out
        })
    }

    /// Structural (non-`RestingReward`) venue terms declared for `origin`, in canonical ID order.
    pub fn structural_venue_terms_for<'a>(
        &'a self,
        origin: &str,
    ) -> impl Iterator<Item = &'a VenueTermRecord> + 'a {
        self.cached_structural_terms()
            .get(origin)
            .into_iter()
            .flat_map(|terms| terms.iter())
    }

    /// All structural (non-`RestingReward`) venue terms across every origin, in canonical order.
    pub fn all_structural_venue_terms(&self) -> impl Iterator<Item = &VenueTermRecord> {
        self.cached_structural_terms()
            .values()
            .flat_map(|terms| terms.iter())
    }

    pub(super) fn cached_reward_specs(&self) -> &[crate::terms::RestingRewardSpec] {
        self.reward_specs_cache.get_or_init(|| {
            self.venue_terms
                .values()
                .filter_map(|record| match &record.rule {
                    VenueTermRule::RestingReward(spec) => Some((**spec).clone()),
                    VenueTermRule::PostingFormula(_)
                    | VenueTermRule::FeeFormula(_)
                    | VenueTermRule::OrderFeeFold(_)
                    | VenueTermRule::Rebate(_)
                    | VenueTermRule::BalancePrecision { .. }
                    | VenueTermRule::LeastFill { .. }
                    | VenueTermRule::PriceTick { .. }
                    | VenueTermRule::TradingClose { .. }
                    | VenueTermRule::ContractSpec(_)
                    | VenueTermRule::OrderEndpoints(_)
                    | VenueTermRule::RateQuota(_)
                    | VenueTermRule::SharedBookMirror(_)
                    | VenueTermRule::CashHistoryStreams(_)
                    | VenueTermRule::FeedManifest(_)
                    | VenueTermRule::CapitalEnvironment(_)
                    | VenueTermRule::TransferEndpoint(_)
                    | VenueTermRule::ConversionEndpoint(_) => None,
                })
                .collect()
        })
    }

    /// Whether an incoming `AgreementTerms` belongs to a declared `RestingReward` incentive
    /// program registry that can never pay future resting rewards — either because its target
    /// market has already retired (and is unpinned) or its explicit fixed period `end` has
    /// already elapsed at `current_utc` — while the program itself is not pinned.
    pub(super) fn is_dead_reward_agreement_params(&self, key: &Key, params: &[Param]) -> bool {
        if self.retirement.is_pinned_key(key) {
            return false;
        }
        let specs = self.cached_reward_specs();
        if specs.is_empty() {
            return false;
        }
        let now = self.current_utc();
        specs.iter().any(|spec| {
            if key.0 != spec.program_registry.as_bytes() {
                return false;
            }
            let market_retired = params.iter().any(|p| {
                p.quantity.id().code() == spec.market.as_bytes()
                    && match &p.value {
                        ParamValue::Agreement { agreement } => {
                            let mk = scoped_key(agreement.id());
                            self.retirement.is_retired_key(&mk)
                                && !self.retirement.is_pinned_key(&mk)
                        }
                        ParamValue::Scalar { .. }
                        | ParamValue::Instant { .. }
                        | ParamValue::Asset { .. }
                        | ParamValue::Quantity { .. }
                        | ParamValue::Flag { .. }
                        | ParamValue::Legs { .. }
                        | ParamValue::Source { .. }
                        | ParamValue::Inline { .. } => false,
                    }
            });
            if market_retired {
                return true;
            }
            now.as_ref().is_some_and(|at| {
                params.iter().any(|p| {
                    p.quantity.id().code() == spec.end.as_bytes()
                        && match &p.value {
                            ParamValue::Instant { value: end } => !at.strictly_before(end),
                            ParamValue::Scalar { .. }
                            | ParamValue::Asset { .. }
                            | ParamValue::Quantity { .. }
                            | ParamValue::Flag { .. }
                            | ParamValue::Legs { .. }
                            | ParamValue::Agreement { .. }
                            | ParamValue::Source { .. }
                            | ParamValue::Inline { .. } => false,
                        }
                })
            })
        })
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
        self.funding_index.account_changed(&key.0, &key.1);
        for route in &reservation.uses {
            self.pin(&route.native.listing);
        }
        if self.liquidity_reservation_conflicts.contains(&key) {
            return Err(crate::liquidity::LiquidityReservationConflict { key });
        }
        match self.liquidity_reservations.get(&key) {
            Some(existing) if existing != &reservation => {
                self.bindings.depth_changed();
                self.liquidity_reservation_conflicts.insert(key.clone());
                Err(crate::liquidity::LiquidityReservationConflict { key })
            }
            Some(_) => Ok(()),
            None => {
                for route in &reservation.uses {
                    self.adoption.add(&self.pinned, &route.native.origin, &route.native.listing);
                }
                if let Some(index) = self.reservation_index.get_mut() {
                    index.record(&reservation);
                }
                self.liquidity_reservations.insert(key.clone(), reservation);
                self.refresh_reservation(&key);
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


    /// The sources the walk or statement `id` of `stream` (origin, account, channel) was taken
    /// from, if it has been taken ([`Self::record_history_revision`]).
    pub fn history_revision(&self, stream: &(String, String, String), id: &str) -> Option<&[SourceVersion]> {
        self.history_revisions.get(stream)?.get(id).map(Vec::as_slice)
    }

    /// Record that the walk or statement `id` of `stream` was taken from `sources`. The first
    /// record of an identity stands: a later one for the same identity changes nothing.
    pub fn record_history_revision(&mut self, stream: (String, String, String), id: String, sources: Vec<SourceVersion>) {
        self.history_revisions.entry(stream).or_default().entry(id).or_insert(sources);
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
        self.depth_events.begin(self.cut);
        if cut >= self.cut {
            if let Some(next) = cut.checked_add(1) {
                self.cut = next;
            }
        }
        let stamp = match self.last_stamp {
            Some(prev) => Stamp {
                wall_ns: prev.wall_ns.max(stamp.wall_ns),
                monotonic_ns: prev.monotonic_ns.max(stamp.monotonic_ns),
            },
            None => stamp,
        };
        self.last_stamp = Some(stamp);
        self.evict_expired_rfqs(stamp.wall_ns);
    }

    pub(super) fn evict_expired_rfqs(&mut self, wall_ns: u64) {
        if self.rfqs.is_empty() {
            self.rfq_deadlines.entries.clear();
            self.rfq_deadlines.ready = true;
            return;
        }
        if !self.rfq_deadlines.ready {
            self.rfq_deadlines.entries.clear();
            for (key, row) in &self.rfqs {
                self.rfq_deadlines.entries.insert((rfq_expiry_ns(row), key.clone()));
            }
            self.rfq_deadlines.ready = true;
        }
        let now = i128::from(wall_ns);
        while self.rfq_deadlines.entries.first().is_some_and(|(exp, _)| *exp <= now) {
            let Some((exp, key)) = self.rfq_deadlines.entries.pop_first() else {
                break;
            };
            if self.rfqs.get(&key).is_some_and(|cur| rfq_expiry_ns(cur) == exp) {
                self.rfqs.remove(&key);
                self.bindings.tender(&key);
            }
        }
    }

    /// Advance the cut and timestamp for a record that carries no domain events.
    pub fn advance(&mut self, cut: u64, stamp: Stamp) {
        self.advance_clock(cut, stamp);
    }

    /// Apply one of the ledger's events at `cut` and `stamp`. The market's events are the
    /// market's ([`crate::Folded::apply_delivery`] sends each to its side).
    pub(crate) fn apply_ledger(&mut self, cut: u64, stamp: Stamp, event: &Event) {
        self.advance_clock(cut, stamp);
        if self.custody_only && !self.keeps_in_custody(event) {
            return;
        }
        // Recorded for a retired listing too, so a crawl restating it is told apart from news.
        // For live `ListingDeclared` / `AgreementTerms`, partial-subset or reordered restatements
        // that leave every standing param, constituting source, and leg unchanged neither overwrite
        // `declared` / `semantic_declared` nor invalidate custody bindings.
        let is_standing_terms =
            matches!(event, Event::ListingDeclared { .. } | Event::AgreementTerms { .. });
        let retired_restatement = self.restates_retired(event);
        let unchanged_declaration = if is_standing_terms && !retired_restatement {
            self.is_unchanged_declaration(cut, event)
        } else {
            match event.declares() {
                Some((entity, digest)) => self.declared.insert(entity, digest) == Some(digest),
                None => false,
            }
        };
        let unchanged_lifecycle = match event {
            Event::LifecycleSignal {
                origin,
                target,
                kind,
                detail,
                ..
            } => self
                .lifecycle_signals
                .get(&scoped_key(target.id()))
                .and_then(|records| records.iter().rev().find(|r| r.origin == *origin))
                .is_some_and(|prev| prev.kind == *kind && prev.detail == *detail),
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::VenueTermDeclared(_)
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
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
            | Event::ForecastIssued { .. } => false,
        };
        if !unchanged_declaration && !unchanged_lifecycle {
            self.bindings.observe(event);
        }
        self.funding_index.observe(event);
        self.depth_events.observe(cut, event);
        self.retire_ended(cut);
        if self.restates_retired(event) {
            return;
        }
        self.note_retirement(cut, event);
        let held_before = self.records_held(event);
        let mut reconciled = Vec::new();
        let rec_mag = Mag::from_u64(cut);

        match event {
            Event::ListingDeclared {
                listing,
                constituting_source,
                params,
                legs,
            } => {
                let key = scoped_key(listing.id());
                let source = self.names.name(constituting_source.id());
                let mut stated: Vec<stored::StoredParam> = Vec::with_capacity(params.len());
                stored::upsert(
                    &mut stated,
                    params.iter().map(|p| self.names.store_param(p)).collect(),
                );
                let stated_legs: Vec<stored::StoredLeg> =
                    legs.iter().map(|l| self.names.store_leg(l)).collect();
                match self.listings.get_mut(&key) {
                    Some(existing) => {
                        let changed = existing.constituting_source != source
                            || stated.iter().any(|p| !existing.params.contains(p))
                            || (!stated_legs.is_empty() && existing.legs != stated_legs);
                        if changed {
                            existing.constituting_source = source;
                            stored::upsert(&mut existing.params, stated);
                            if !stated_legs.is_empty() {
                                existing.legs = stated_legs;
                            }
                            if let Some((entity, digest)) = event.declares() {
                                self.declared.insert(entity, digest);
                            }
                            let merged_source =
                                Source::of(self.names.scoped(existing.constituting_source));
                            let merged_params: Vec<Param> = existing
                                .params
                                .iter()
                                .map(|p| self.names.param(p))
                                .collect();
                            let merged_legs: Vec<Leg> =
                                existing.legs.iter().map(|l| self.names.leg(l)).collect();
                            let sem_digest = crate::event::canonical_listing_digest(
                                listing,
                                &merged_source,
                                &merged_params,
                                &merged_legs,
                            );
                            self.semantic_declared
                                .insert(crate::event::declaration_key(b'L', listing.id()), sem_digest);
                            self.depth_events.listing(cut, key.clone());
                            push_unique_record(&mut existing.records, rec_mag);
                        } else {
                            let dk = crate::event::declaration_key(b'L', listing.id());
                            if !self.semantic_declared.contains_key(&dk) {
                                let merged_source =
                                    Source::of(self.names.scoped(existing.constituting_source));
                                let merged_params: Vec<Param> = existing
                                    .params
                                    .iter()
                                    .map(|p| self.names.param(p))
                                    .collect();
                                let merged_legs: Vec<Leg> =
                                    existing.legs.iter().map(|l| self.names.leg(l)).collect();
                                let sem_digest = crate::event::canonical_listing_digest(
                                    listing,
                                    &merged_source,
                                    &merged_params,
                                    &merged_legs,
                                );
                                self.semantic_declared.insert(dk, sem_digest);
                            }
                        }
                    }
                    None => {
                        if let Some((entity, digest)) = event.declares() {
                            self.declared.insert(entity, digest);
                        }
                        if let Some((entity, sem_digest)) = event.semantic_guard_digest() {
                            self.semantic_declared.insert(entity, sem_digest);
                        }
                        self.depth_events.listing(cut, key.clone());
                        let agreement = self.names.name(listing.id());
                        self.listing_codes.insert((agreement.code, agreement.registry));
                        self.listings.insert(
                            key,
                            stored::StoredListing {
                                agreement,
                                constituting_source: source,
                                params: stated,
                                legs: stated_legs,
                                records: vec![rec_mag],
                            },
                        );
                    }
                }
                if self.is_pinned(listing) {
                    for p in params {
                        if let ParamValue::Agreement { agreement } = &p.value {
                            self.pin(agreement);
                        }
                    }
                }
            }
            Event::AgreementTerms { agreement, params } => {
                let key = scoped_key(agreement.id());
                if self.is_dead_reward_agreement_params(&key, params) {
                    if let Some((entity, digest)) = event.declares() {
                        self.declared.insert(entity, digest);
                    }
                    if self.agreements.remove(&key).is_some() {
                        self.semantic_declared.remove(&crate::event::declaration_key(
                            b'A',
                            agreement.id(),
                        ));
                        self.depth_events.agreement(cut, key);
                        self.retirement.note_retired_agreement();
                    }
                    return;
                }
                let mut stated: Vec<stored::StoredParam> = Vec::with_capacity(params.len());
                stored::upsert(
                    &mut stated,
                    params.iter().map(|p| self.names.store_param(p)).collect(),
                );
                let question_time = self.names.find(b"question_time");
                let entry = self.agreements.entry(key.clone()).or_default();
                let changed = stated.iter().any(|p| !entry.params.contains(p));
                let first = entry.records.is_empty();
                // A question revision replaces all coordinates parsed from that
                // question, including when the new wording omits a precise time.
                if changed {
                    if params.iter().any(|p| p.quantity.id().code() == b"question") {
                        if let Some(question_time) = question_time {
                            entry.params.retain(|p| p.quantity.code != question_time);
                        }
                    }
                    stored::upsert(&mut entry.params, stated);
                }
                if changed || first {
                    if let Some((entity, digest)) = event.declares() {
                        self.declared.insert(entity, digest);
                    }
                    let merged_params: Vec<Param> =
                        entry.params.iter().map(|p| self.names.param(p)).collect();
                    let sem_digest =
                        crate::event::canonical_agreement_digest(agreement, &merged_params);
                    self.semantic_declared
                        .insert(crate::event::declaration_key(b'A', agreement.id()), sem_digest);
                    push_unique_record(&mut entry.records, rec_mag);
                    self.depth_events.agreement(cut, key);
                } else {
                    let dk = crate::event::declaration_key(b'A', agreement.id());
                    if !self.semantic_declared.contains_key(&dk) {
                        let merged_params: Vec<Param> =
                            entry.params.iter().map(|p| self.names.param(p)).collect();
                        let sem_digest =
                            crate::event::canonical_agreement_digest(agreement, &merged_params);
                        self.semantic_declared.insert(dk, sem_digest);
                    }
                }
                if self.is_pinned(agreement) {
                    for p in params {
                        if let ParamValue::Agreement { agreement: parent } = &p.value {
                            self.pin(parent);
                        }
                    }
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
                let changed = if *replace_scope {
                    // Match the fold's last value per quantity, even if a
                    // replacement repeats a key while withdrawing another.
                    let mut next = Vec::with_capacity(params.len());
                    upsert_params(&mut next, params);
                    let changed = entry.params != next;
                    entry.params = next;
                    changed
                } else {
                    let mut effective = Vec::with_capacity(params.len());
                    upsert_params(&mut effective, params);
                    let changed = effective.iter().any(|param| !entry.params.contains(param));
                    upsert_params(&mut entry.params, &effective);
                    changed
                };
                if changed || entry.records.is_empty() {
                    push_unique_record(&mut entry.records, rec_mag);
                    self.note_private_terms(origin, account, cut);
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
                self.note_private_terms(origin, account, cut);
            }
            Event::VenueTermDeclared(record) => {
                let key = (record.origin.clone(), record.id.clone());
                let changed = self.venue_terms.get(&key) != Some(record);
                let records = self.venue_term_records.entry(key.clone()).or_default();
                if changed || records.is_empty() {
                    push_unique_record(records, rec_mag.clone());
                }
                if !changed {
                    return;
                }
                self.depth_events.terms(cut, record.origin.clone());
                let is_reward = matches!(record.rule, VenueTermRule::RestingReward(_));
                let was_reward = self
                    .venue_terms
                    .get(&key)
                    .is_some_and(|prev| matches!(prev.rule, VenueTermRule::RestingReward(_)));
                let was_structural = self
                    .structural_venue_terms
                    .get(&record.origin)
                    .is_some_and(|keys| keys.contains(&key));
                self.venue_terms.insert(key.clone(), record.clone());
                if is_reward || was_reward {
                    self.reward_specs_cache = std::sync::OnceLock::new();
                }
                if is_reward {
                    if let Some(keys) = self.structural_venue_terms.get_mut(&record.origin) {
                        keys.remove(&key);
                        if keys.is_empty() {
                            self.structural_venue_terms.remove(&record.origin);
                        }
                    }
                    if was_structural {
                        self.structural_terms_cache = std::sync::OnceLock::new();
                    }
                } else {
                    self.structural_venue_terms
                        .entry(record.origin.clone())
                        .or_default()
                        .insert(key);
                    self.structural_terms_cache = std::sync::OnceLock::new();
                }
            }
            Event::RfqSignal { origin, listing, rfq_id, action, side, qty, price, details } => self.rfq(
                origin,
                listing,
                rfq_id,
                *action,
                *side,
                qty.as_ref(),
                price.as_ref(),
                details.as_deref(),
                cut,
                stamp,
            ),
            // The market's events reach only the market: Folded applies each op to its side.
            Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::StreamTick { .. } => {
                unreachable!("a market event applied to the ledger view")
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
                // An activation received during a walk supersedes the walk's older
                // absence evidence. It can refresh only a membership already established
                // by that endpoint. The next walk starts after this statement.
                if matches!(kind, LifecycleKind::Activated | LifecycleKind::Resumed) {
                    for ((issuer, _, _), set) in &mut self.open_sets {
                        if issuer == origin {
                            if let Some((_, last)) = set.members.get_mut(&key) {
                                *last = cut;
                            }
                        }
                    }
                }
                let records = self.lifecycle_signals.entry(key.clone()).or_default();
                let same_pos = records
                    .iter()
                    .rposition(|r| r.origin == *origin)
                    .filter(|&pos| {
                        let prev = &records[pos];
                        prev.kind == *kind
                            && prev.detail == *detail
                            && prev.effective_at == *effective_at
                    });
                if let Some(pos) = same_pos {
                    let mut rec = if pos + 1 == records.len() {
                        records.pop().expect("valid lifecycle index")
                    } else {
                        records.remove(pos)
                    };
                    rec.stamp = stamp;
                    rec.cut = cut;
                    records.push(rec);
                } else {
                    records.push(LifecycleRecord {
                        origin: origin.clone(),
                        target: target.clone(),
                        kind: *kind,
                        detail: detail.clone(),
                        effective_at: effective_at.clone(),
                        stamp,
                        cut,
                    });
                    self.depth_events.lifecycle(cut, key);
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
                    if ledger.cash_attestations.contains_key(&cut) {
                        ledger.law.stale = true;
                    }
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
                basis,
                realized_pnl,
                unrealized_pnl,
            } => {
                let ledger = self.account_positions.entry((origin.clone(), account.clone())).or_default();
                if !ledger.positions.contains_key(&scoped_key(listing.id())) {
                    self.adoption.add(&self.pinned, origin, listing);
                }
                ledger.attest(PositionRecord {
                    origin: origin.clone(),
                    account: account.clone(),
                    asset: asset.clone(),
                    listing: listing.clone(),
                    qty: qty.clone(),
                    basis: basis.clone(),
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
                match ledger.postings.get_mut(posting_id) {
                    Some(existing) => {
                        if existing.amount != *amount {
                            ledger
                                .conflicts
                                .push(format!("conflicting posting_id {posting_id}"));
                        } else if let Some(refined) =
                            refine_effective_at(&existing.effective_at, effective_at)
                        {
                            if refined != existing.effective_at {
                                existing.effective_at = refined;
                                ledger.law.stale = true;
                            }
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
                self.update_delivery(origin, account, asset, physical::Change::Posting(posting_id));
            }
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact,
            } => {
                self.apply_account_fact(origin, account, asset, fact, cut, &mut reconciled);
                if let AccountFact::PhysicalFill { trade_id, .. } = fact {
                    self.update_delivery(origin, account, asset, physical::Change::Trade(trade_id));
                }
                if let AccountFact::WalletLeg { posting_id, .. } = fact {
                    self.update_delivery(origin, account, asset, physical::Change::Posting(posting_id));
                }
            }
            Event::PositionEvidence {
                origin,
                account,
                fact,
            } => {
                self.apply_position_fact(origin, account, fact, cut, stamp);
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
                            self.adoption.add(&self.pinned, origin, listing);
                            ledger.fills.record(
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
                            reconciled = ledger.reconcile_settlement_claims_for(&listing_key);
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
                                            self.reserve_notices.changed(&rkey);
                                        }
                                    } else if let Some(saved) =
                                        self.released_zero_fill_reserves.remove(&rkey)
                                    {
                                        self.recoveries.close_changed(&rkey, true);
                                        self.committed_filled_loss.entry(rkey).or_insert(saved);
                                    }
                                }
                            }
                        }
                    }
                }
                self.update_delivery(origin, account, asset, physical::Change::Trade(trade_id));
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
                let unstated_ticket = listing.id().code().is_empty() || limit.is_zero();
                let submitted = if unstated_ticket && !resolved_cid.is_empty() {
                    self.acknowledged_terms(
                        &(origin.clone(), account.clone(), resolved_cid.clone()), asset, qty,
                    )
                    .filter(|(listed, _, _)| listing.id().code().is_empty() || listing == listed)
                } else {
                    None
                };
                let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
                let ledger = self.accounts.entry(key).or_insert_with(|| {
                    AccountLedger::new(origin.clone(), account.clone(), asset.clone())
                });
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
                    let (listing, side, intent, limit) = match (&submitted, previous) {
                        (_, Some(old))
                            if unstated_ticket
                                && !old.listing.id().code().is_empty()
                                && !old.limit.is_zero()
                                && (listing.id().code().is_empty() || *listing == old.listing) =>
                        {
                            (&old.listing, old.side, old.intent, &old.limit)
                        }
                        (Some((listed, direction, price)), _) => {
                            (listed, direction.yes_side(), *direction, price)
                        }
                        _ => (listing, *side, *intent, limit),
                    };
                    let terminal = *terminal || cancellation_known;
                    let record = OrderRecord {
                        order_id: order_id.clone(),
                        client_order_id: resolved_cid.clone(),
                        listing: listing.clone(),
                        side,
                        intent,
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
                    if terminal {
                        ledger.live_orders.remove(order_id);
                    } else {
                        ledger.live_orders.insert(order_id.clone());
                    }
                    self.adoption.add(&self.pinned, origin, &record.listing);
                    if let Some(old) = ledger.orders.insert(order_id.clone(), record) {
                        self.adoption.remove(origin, &old.listing);
                    }
                }
                self.funding_index.live_orders_changed(ledger);
                if identified {
                    self.order_id_to_client.bind(
                        (origin.clone(), account.clone(), order_id.clone()), resolved_cid.clone(),
                    );
                    let terminal = ledger.orders.get(order_id).is_some_and(|o| o.terminal);
                    let rkey = (origin.clone(), account.clone(), resolved_cid);
                    self.restore_named_reserve(&rkey);
                    if terminal {
                        if let Some(res) = self.open_reserves.get_mut(&rkey) {
                            res.terminal_filled_cut.get_or_insert(cut);
                            self.reserve_notices.changed(&rkey);
                        }
                    }
                }
                self.update_delivery(origin, account, asset, physical::Change::Order(order_id));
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
                    // Bytes are evidence once checked here against the digest and the declared
                    // length. A body the tape's blob store holds (`body_stored`) is then kept by
                    // that digest alone, its bytes left in the blob store for a reader to read
                    // there ([`crate::source::RetainedSourceDocument::bytes`]); a body made from a
                    // frame's own bytes is kept whole.
                    body: body.as_ref().and_then(|bytes| {
                        if body_len.is_some_and(|length| {
                            !matches!(u64::try_from(bytes.len()), Ok(actual) if actual == length)
                        }) {
                            return None;
                        }
                        let document = if *body_stored {
                            crate::source::RetainedSourceDocument::stored_from(source.clone(), bytes)
                        } else {
                            crate::source::RetainedSourceDocument::from_bytes(source.clone(), bytes.clone())
                        };
                        (document.version().digest == *digest).then_some(document)
                    }),
                    body_len: *body_len,
                    body_stored: *body_stored,
                };
                let source_changed = match self.source_lineages.get_mut(&key) {
                    Some(lineage) => lineage.record_revision(rev),
                    None => {
                        self.source_lineages
                            .insert(key.clone(), SourceLineage::new_with_revision(rev));
                        true
                    }
                };
                if source_changed {
                    self.depth_events.source(cut, key);
                }
            }
            Event::AccountSourceServed {
                source,
                digest,
                body,
                body_len,
                body_stored,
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
                        let document = if *body_stored {
                            crate::source::RetainedSourceDocument::stored_from(source.clone(), bytes)
                        } else {
                            crate::source::RetainedSourceDocument::from_bytes(source.clone(), bytes.clone())
                        };
                        (document.version().digest == *digest).then_some(document)
                    }),
                    body_len: *body_len,
                    body_stored: *body_stored,
                };
                match self.account_evidence_lineages.get_mut(&key) {
                    Some(lineage) => {
                        let _ = lineage.record_revision(rev);
                    }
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
                let unavail_changed = match self.source_lineages.get_mut(&key) {
                    Some(lineage) => {
                        if lineage.revisions.is_empty() {
                            let same = lineage.unavailable.as_ref().is_some_and(|prev| {
                                prev.status_code == unavail.status_code
                                    && prev.detail == unavail.detail
                                    && prev.observed_utc == unavail.observed_utc
                            });
                            lineage.unavailable = Some(unavail);
                            !same
                        } else {
                            false
                        }
                    }
                    None => {
                        self.source_lineages.insert(
                            key.clone(),
                            SourceLineage {
                                source: source.clone(),
                                revisions: Vec::new(),
                                active_index: 0,
                                conflicts: Vec::new(),
                                unavailable: Some(unavail),
                            },
                        );
                        true
                    }
                };
                if unavail_changed {
                    self.depth_events.source(cut, key);
                }
            }
            Event::Maintenance { origin, active } => {
                self.maintenance_active.insert(origin.clone(), *active);
                if *active {
                    let epoch = self.origin_epoch.entry(origin.clone()).or_insert(0);
                    if let Some(next) = epoch.checked_add(1) {
                        *epoch = next;
                    }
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
                    self.track_submission(
                        rkey,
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
                        cut,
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
                self.remember_dispatch(&rkey,*outcome);
                let dispatches = self.liquidity_dispatches.entry(rkey.clone()).or_default();
                if !dispatches.contains(&(cut, *outcome)) {
                    dispatches.push((cut, *outcome));
                }
                match outcome {
                    DispatchOutcome::PreSendRefused | DispatchOutcome::VenueRejected => {
                        // A private order stream can identify the order before the
                        // transport reports its outcome. Neither ordering can free it.
                        let safe_to_remove = self.open_reserves.get(&rkey).is_some_and(|r| {
                            r.dispatch_status.is_none() && r.terminal_filled_cut.is_none()
                        }) && !self.names_any_order(&rkey);
                        if safe_to_remove {
                            self.remove_reserve(&rkey);
                        }
                    }
                    DispatchOutcome::Accepted => {
                        let zero_reserve = matches!(
                            self.open_reserves.get(&rkey),
                            Some(res) if res.worst_debit.is_zero() && res.worst_loss.is_zero()
                        );
                        if zero_reserve {
                            if let Some(res) = self.remove_reserve(&rkey) {
                                self.released_zero_fill_reserves
                                    .insert(rkey.clone(), (res.asset, res.worst_loss));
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
                self.refresh_reservation(&rkey);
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
        // A record the account already held, delivered again and identical (a venue's history
        // is read whole on every poll), adds nothing: nothing that reads the account has
        // anything new to read.
        if held_before.is_some() && held_before == self.records_held(event) {
            return;
        }
        self.settle_claims(event, &reconciled);
        self.settle_cash_law(event, cut, &reconciled);
        self.settle_position_law(event, cut);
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
        }
        | Event::OrderDispatched {
            origin, account, ..
        } = event
        {
            self.account_changes
                .insert((origin.clone(), account.clone()), cut);
            self.refresh_account_reserves(origin, account, cut);
            self.refresh_recovery(origin, account, cut);
        }
        if let Event::SourceServed { .. } = event {
            let accounts: BTreeSet<_> = self
                .order_posting_closures
                .keys()
                .map(|(origin, account, _)| (origin.clone(), account.clone()))
                .collect();
            for (origin, account) in accounts {
                self.refresh_account_reserves(&origin, &account, cut);
                self.refresh_recovery(&origin, &account, cut);
            }
        }
    }

    fn structural_terms_of<'a, 'b>(
        &'a self, listing: &'b Listing,
    ) -> impl Iterator<Item = &'a VenueTermRecord> + 'b where 'a: 'b {
        self.cached_structural_terms()
            .iter()
            .filter(move |(origin, _)| listing.belongs_to(origin))
            .flat_map(|(_, terms)| terms.iter())
    }

    /// Only these symbolic parameters can affect structural scope matches.
    /// Keep the original listing intact for award fields and source checks.
    fn structural_context(&self, listing: &Listing) -> BTreeMap<String, String> {
        let mut names = BTreeSet::new();
        for term in self.structural_terms_of(listing) {
            if let VenueTermRule::ContractSpec(spec) = &term.rule {
                for (scope, _) in spec.answer_side.iter().chain(&spec.trading_close) {
                    names.extend(scope.when.iter().map(|condition| condition.term.as_str()));
                }
            } else if !matches!(term.rule, VenueTermRule::TradingClose { .. }) {
                continue;
            }
            names.extend(term.scope.when.iter().map(|condition| condition.term.as_str()));
        }
        let code = String::from_utf8_lossy(listing.agreement.id().code());
        crate::terms::matching_term_context(&code, Some(listing), &[], |name| names.contains(name))
    }

    fn select_contract(
        &self,
        listing: &Listing,
        context: &BTreeMap<String, String>,
        at: &UtcInstant,
    ) -> Result<Option<(&VenueTermRecord, &ContractSpecRule)>, &'static str> {
        let mut best = None;
        let mut tied = false;
        for term in self.structural_terms_of(listing) {
            let VenueTermRule::ContractSpec(spec) = &term.rule else {
                continue;
            };
            if !is_term_active_at(term, at) {
                continue;
            }
            let Some(score) = scope_specificity(&term.scope, None, context) else {
                continue;
            };
            // A series declaration scoped to the edition served at a listing's
            // URL has no authority over a missing, competing or amended body.
            if let Some(observation) = spec.measured.as_ref().and_then(|rule| rule.observation.as_ref()) {
                if observation.governing_records(self, listing).is_none() {
                    continue;
                }
            }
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
        let at = self.current_utc().ok_or("public payout has no recorded time")?;
        self.public_spec_at(listing, &at)
    }

    pub fn public_spec_at(
        &self,
        listing: &Listing,
        at: &UtcInstant,
    ) -> Result<Option<(&VenueTermRecord, &ContractSpecRule)>, String> {
        let context = self.structural_context(listing);
        self.select_contract(listing, &context, at)
            .map_err(str::to_owned)
    }

    fn product_schedules(
        &self,
        listing: &Listing,
        context: &BTreeMap<String, String>,
        at: &UtcInstant,
    ) -> Vec<&VenueTermRecord> {
        self.structural_terms_of(listing)
            .filter(|term| {
                matches!(term.rule, VenueTermRule::TradingClose { .. })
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
        let context = self.structural_context(listing);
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
    fn bind_contract_fields(&self, listing: &mut Listing, at: &UtcInstant) {
        let context = self.structural_context(listing);
        self.bind_product_clocks(listing, &context, at);
        let Ok(Some((term, spec))) = self.select_contract(listing, &context, at) else {
            return;
        };
        if let Some(observation) = spec.measured.as_ref().and_then(|rule| rule.observation.as_ref()) {
            if let Some(receipts) = observation.governing_records(self, listing) {
                for receipt in receipts {
                    push_unique_record(&mut listing.records, receipt);
                }
            }
        }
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

    /// The params and records an agreement states: `params` and `records` (a listing's own
    /// declaration, or none), then the terms stated on the agreement itself, then those of its
    /// stated parents by FIFO BFS; with an obligation for each parent the view holds no terms
    /// for. One resolution, for listings and for agreements that are not listings.
    fn inherit(
        &self,
        native_key: Key,
        params: Vec<stored::StoredParam>,
        records: Vec<Mag>,
    ) -> (Vec<stored::StoredParam>, Vec<Mag>, Vec<ObligationKind>, Vec<Key>) {
        self.inherit_using(native_key, params, records, None, |p, _| p.clone())
    }

    fn parent_of(&self, name: stored::Name, shared: bool) -> ParentWalk<'_> {
        let key = self.names.key(name);
        let held = if let Some(entry) = self.agreements.get(&key) {
            Some((entry.params.as_slice(), entry.records.as_slice(), true))
        } else {
            self.listings.get(&key).map(|entry| (entry.params.as_slice(), entry.records.as_slice(), false))
        };
        let source = held.map(|(params, records, agreement)| ParentSource {
            params, records, agreement,
            decoded: if shared {
                vec![std::cell::OnceCell::new(); params.len()]
            } else {
                Vec::new()
            },
        });
        ParentWalk { key, source }
    }

    fn inherit_using<'a, T>(
        &'a self,
        native_key: Key,
        params: Vec<stored::StoredParam>,
        records: Vec<Mag>,
        mut cache: Option<&mut ParentWalks<'a>>,
        project: impl Fn(&stored::StoredParam, Option<&std::cell::OnceCell<Param>>) -> T,
    ) -> (Vec<T>, Vec<Mag>, Vec<ObligationKind>, Vec<Key>) {
        let mut params = MergedParams::of(params);
        let mut records = MergedRecords::of(records);
        let mut obligations: Vec<ObligationKind> = Vec::new();
        let mut queue: VecDeque<stored::Name> = VecDeque::new();
        if let Some(entry) = self.agreements.get(&native_key) {
            for record in &entry.records {
                records.push(record);
            }
            for parameter in &entry.params {
                if !params.holds(parameter) {
                    params.push(parameter.clone());
                }
            }
        }
        for p in params.iter() {
            if let stored::Value::Agreement(agreement) = &p.value {
                queue.push_back(*agreement);
            }
        }
        let mut out: Vec<T> = params.iter().map(|p| project(p, None)).collect();
        let mut visited: Vec<Key> = vec![native_key];
        if queue.is_empty() {
            return (out, records.list, obligations, visited);
        }
        let close_time = self.names.find(b"close time");
        let mut held: std::collections::HashSet<_> = params.at.keys().copied().collect();
        let mut seen = std::collections::HashSet::new();
        while let Some(parent) = queue.pop_front() {
            // Names interns both components by exact byte equality. The root
            // and the FIFO visited set belong to this listing alone.
            if !seen.insert(parent) {
                continue;
            }
            let local;
            let walk = match cache.as_deref_mut() {
                Some(walks) => &*walks.entry(parent).or_insert_with(|| self.parent_of(parent, true)),
                None => {
                    local = self.parent_of(parent, false);
                    &local
                }
            };
            if visited.first() == Some(&walk.key) {
                continue;
            }
            visited.push(walk.key.clone());
            let Some(source) = &walk.source else {
                obligations.push(ObligationKind::ParentAgreementMissing {
                    agreement: Agreement::of(self.names.scoped(parent)),
                });
                continue;
            };
            for r in source.records {
                records.push(r);
            }
            for (index, p) in source.params.iter().enumerate() {
                // Traverse even a link shadowed by an earlier quantity.
                if let stored::Value::Agreement(agreement) = &p.value {
                    queue.push_back(*agreement);
                }
                let first = held.insert(p.quantity);
                if Some(p.quantity.code) == close_time {
                    // Only agreement parents can add a distinct close time.
                    // Keep closes from listing parents for later equality checks.
                    if !first && (!source.agreement || params.holds(p)) {
                        continue;
                    }
                    params.push(p.clone());
                } else if !first {
                    continue;
                }
                out.push(project(p, source.decoded.get(index)));
            }
        }
        (out, records.list, obligations, visited)
    }

    /// Every agreement key visited by [`Self::inherit`] starting from `agreement`: the agreement
    /// itself plus every transitive parent agreement currently linked in `self.listings` or
    /// `self.agreements`. Used by [`CashLaw`] to invalidate only the post-opening postings whose
    /// listing or ancestor terms changed.
    pub(super) fn agreement_lineage_keys(&self, agreement: &Agreement) -> Vec<Key> {
        let root = scoped_key(agreement.id());
        let mut visited: Vec<Key> = vec![root.clone()];
        let mut queue: VecDeque<Key> = VecDeque::new();
        queue.push_back(root);
        while let Some(pk) = queue.pop_front() {
            if let Some(entry) = self.agreements.get(&pk) {
                for p in &entry.params {
                    if let stored::Value::Agreement(parent) = &p.value {
                        let next = self.names.key(*parent);
                        if !visited.iter().any(|k| k == &next) {
                            visited.push(next.clone());
                            queue.push_back(next);
                        }
                    }
                }
            }
            if let Some(listing) = self.listings.get(&pk) {
                for p in &listing.params {
                    if let stored::Value::Agreement(parent) = &p.value {
                        let next = self.names.key(*parent);
                        if !visited.iter().any(|k| k == &next) {
                            visited.push(next.clone());
                            queue.push_back(next);
                        }
                    }
                }
            }
        }
        visited
    }

    /// Every agreement that is not a listing (a series, an event, a program) whose identifier is
    /// of `registry`, in identifier order: what a reader that indexes one kind of agreement from
    /// its declarations reads from the state instead, where it did not take them.
    pub fn agreements_in<'a>(&'a self, registry: &'a [u8]) -> impl Iterator<Item = Agreement> + 'a {
        self.agreements
            .range((registry.to_vec(), Vec::new())..)
            .take_while(move |(key, _)| key.0 == registry)
            .map(|(key, _)| Agreement::of(Scoped::of(&key.0, &key.1)))
    }

    /// The declared params of `agreement`, an agreement that is not a listing (a series, an
    /// event, a collection): its own terms, then its stated parents', resolved as a listing's are.
    /// None when the view holds no terms stated on it.
    pub fn agreement_params(&self, agreement: &Agreement) -> Option<Vec<Param>> {
        let key = scoped_key(agreement.id());
        if !self.agreements.contains_key(&key) {
            return None;
        }
        let (params, _, _, _) = self.inherit(key, Vec::new(), Vec::new());
        Some(params.iter().map(|p| self.names.param(p)).collect())
    }

    /// Combine the native declaration with terms stated on that same agreement, then traverse
    /// stated parents by FIFO BFS. Same-agreement disagreements remain visible; only parent
    /// inheritance follows listing -> direct parent -> grandparent precedence.
    fn resolved_listing(&self, raw: &stored::StoredListing) -> Listing {
        self.resolve_with_lineage(raw, self.current_utc().as_ref()).0
    }

    fn resolve_with_lineage(&self, raw: &stored::StoredListing, at: Option<&UtcInstant>) -> (Listing, Vec<Key>) {
        self.resolve_using(raw, at, None)
    }

    fn resolve_using<'a>(
        &'a self, raw: &stored::StoredListing, at: Option<&UtcInstant>, walks: Option<&mut ParentWalks<'a>>,
    ) -> (Listing, Vec<Key>) {
        let (params, records, mut obligations, lineage) = self.inherit_using(
            self.names.key(raw.agreement),
            raw.params.clone(),
            raw.records.clone(),
            walks,
            |p, cached| match cached {
                Some(slot) => slot.get_or_init(|| self.names.param(p)).clone(),
                None => self.names.param(p),
            },
        );
        let mut out = Listing {
            agreement: Agreement::of(self.names.scoped(raw.agreement)),
            constituting_source: Source::of(self.names.scoped(raw.constituting_source)),
            params,
            legs: raw.legs.iter().map(|l| self.names.leg(l)).collect(),
            records,
            obligations: Vec::new(),
        };

        if let Some(at) = at {
            self.bind_contract_fields(&mut out, at);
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
        (out, lineage)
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

    /// Each held listing's agreement and earliest establishing record, without cloning or
    /// resolving inherited parameters unless the raw listing itself holds no direct record.
    pub fn listing_first_records(&self) -> impl ExactSizeIterator<Item = (Agreement, Option<Mag>)> + '_ {
        self.listings.values().map(|raw| {
            let agreement = Agreement::of(self.names.scoped(raw.agreement));
            let first = match raw.records.first() {
                Some(first) => Some(first.clone()),
                None => self.resolved_listing(raw).records.into_iter().next(),
            };
            (agreement, first)
        })
    }

    pub fn listings(&self) -> Vec<Listing> {
        self.resolved_listings().collect()
    }

    pub fn has_listing_key(&self, key: &Key) -> bool {
        self.listings.contains_key(key)
    }

    /// Reuse parent walks across sibling listings at this immutable cut.
    pub fn listing_resolver(&self) -> ListingResolver<'_> {
        ListingResolver { view: self, walks: ParentWalks::new() }
    }

    /// Resolve the listing and its exact read set in one traversal. Includes
    /// absent parents and references whose fields nearer terms supersede.
    pub fn listing_with_lineage(&self, agreement: &Agreement) -> Option<(Listing, Vec<Key>)> {
        self.listings.get(&scoped_key(agreement.id())).map(|raw| self.resolve_with_lineage(raw, self.current_utc().as_ref()))
    }

    pub fn listing_with_lineage_at(&self, agreement: &Agreement, at: &UtcInstant) -> Option<(Listing, Vec<Key>)> {
        self.listings.get(&scoped_key(agreement.id())).map(|raw| self.resolve_with_lineage(raw, Some(at)))
    }

    pub fn listing_at(&self, agreement: &Agreement, at: &UtcInstant) -> Option<Listing> {
        self.listing_with_lineage_at(agreement, at).map(|(listing, _)| listing)
    }

    pub fn listing(&self, agreement: &Agreement) -> Option<Listing> {
        self.listings
            .get(&scoped_key(agreement.id()))
            .map(|l| self.resolved_listing(l))
    }

    /// Whether the view holds `agreement` as a listing: [`Self::listing`] is `Some` exactly then,
    /// but this builds nothing, where a listing resolved for the asking merges its whole lineage.
    pub fn holds_listing(&self, agreement: &Agreement) -> bool {
        self.listings.contains_key(&scoped_key(agreement.id()))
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





    pub fn payout_fix(&self, agreement: &Agreement) -> Option<&PayoutFix> {
        self.payout_fixes.get(&scoped_key(agreement.id()))
    }

    pub fn payout_fixes(&self) -> &BTreeMap<Key, PayoutFix> {
        &self.payout_fixes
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
        if self.custody_only {
            return Ok(());
        }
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
    /// The bytes each part of the state encodes to: what a checkpoint of it holds, part by part.
    pub fn encoded_sizes(&self) -> Vec<(&'static str, u64)> {
        fn size(value: &impl crate::encoding::Encoded) -> u64 {
            let mut bytes = Vec::new();
            value.encode(&mut bytes);
            u64::try_from(bytes.len()).expect("a length fits u64")
        }
        vec![
            ("declared", size(&self.declared)),
            ("semantic_declared", size(&self.semantic_declared)),
            ("decision_receipt", size(&self.decision_receipt)),
            ("last_stamp", size(&self.last_stamp)),
            ("names", size(&self.names)),
            ("listings", size(&self.listings)),
            ("listing_codes", size(&self.listing_codes)),
            ("agreements", size(&self.agreements)),
            ("account_terms", size(&self.account_terms)),
            ("keeper_reports", size(&self.keeper_reports)),
            ("account_lifecycles", size(&self.account_lifecycles)),
            ("venue_terms", size(&self.venue_terms)),
            ("structural_venue_terms", size(&self.structural_venue_terms)),
            ("venue_term_records", size(&self.venue_term_records)),
            ("rfqs", size(&self.rfqs)),
            ("quotes", size(&self.quotes)),
            ("liquidity_reservations", size(&self.liquidity_reservations)),
            ("liquidity_reservation_conflicts", size(&self.liquidity_reservation_conflicts)),
            ("liquidity_dispatches", size(&self.liquidity_dispatches)),
            ("origin_epoch", size(&self.origin_epoch)),
            ("maintenance_active", size(&self.maintenance_active)),
            ("payout_fixes", size(&self.payout_fixes)),
            ("official_releases", size(&self.official_releases)),
            ("observations", size(&self.observations)),
            ("lifecycle_signals", size(&self.lifecycle_signals)),
            ("clock_truths", size(&self.clock_truths)),
            ("accounts", size(&self.accounts)),
            ("account_positions", size(&self.account_positions)),
            ("source_lineages", size(&self.source_lineages)),
            ("account_evidence_lineages", size(&self.account_evidence_lineages)),
            ("word", size(&self.word)),
            ("open_reserves", size(&self.open_reserves)),
            ("order_posting_closures", size(&self.order_posting_closures)),
            ("recoveries", size(&self.recoveries)),
            ("order_id_to_client", size(&self.order_id_to_client)),
            ("order_addresses", size(&self.order_addresses)),
            ("released_zero_fill_reserves", size(&self.released_zero_fill_reserves)),
            ("committed_filled_loss", size(&self.committed_filled_loss)),
            ("forecasts", size(&self.forecasts)),
            ("history_revisions", size(&self.history_revisions)),
            ("account_changes", size(&self.account_changes)),
            ("retirement", size(&self.retirement)),
            ("pinned", size(&self.pinned)),
            ("open_sets", size(&self.open_sets)),
        ]
    }

    pub fn census(&self) -> Vec<(&'static str, u64)> {
        fn n(len: usize) -> u64 {
            u64::try_from(len).expect("a count fits u64")
        }
        let (names, name_bytes) = self.names.held();
        vec![
            ("declared", n(self.declared.len())),
            ("names", names),
            ("name_bytes", name_bytes),
            ("listings", n(self.listings.len())),
            ("listing_params", n(self.listings.values().map(|l| l.params.len()).sum())),
            ("listing_records", n(self.listings.values().map(|l| l.records.len()).sum())),
            ("pinned_listings", n(self.retirement.held().0)),
            ("pins_held", n(self.pinned.len())),
            ("open_set_members", n(self.open_sets.values().map(|set| set.members.len()).sum())),
            ("ended_listings_waiting", n(self.retirement.held().1)),
            ("retired_listings", n(self.retirement.held().2)),
            ("agreements", n(self.agreements.len())),
            ("agreement_params", n(self.agreements.values().map(|a| a.params.len()).sum())),
            ("agreement_records", n(self.agreements.values().map(|a| a.records.len()).sum())),
            ("account_terms", n(self.account_terms.len())),
            ("account_lifecycle_records", n(self.account_lifecycles.values().map(Vec::len).sum())),
            ("venue_terms", n(self.venue_terms.len())),
            ("venue_term_records", n(self.venue_term_records.values().map(Vec::len).sum())),
            ("payout_fixes", n(self.payout_fixes.len())),
            ("official_releases", n(self.official_releases.len())),
            ("observation_series", n(self.observations.len())),
            ("observations", n(self.observations.values().map(Vec::len).sum())),
            ("lifecycle_listings", n(self.lifecycle_signals.len())),
            ("lifecycle_records", n(self.lifecycle_signals.values().map(Vec::len).sum())),
            ("clock_truths", n(self.clock_truths.len())),
            ("accounts", n(self.accounts.len())),
            ("account_positions", n(self.account_positions.len())),
            ("source_lineages", n(self.source_lineages.len())),
            ("account_evidence_lineages", n(self.account_evidence_lineages.len())),
            ("open_reserves", n(self.open_reserves.len())),
            ("order_addresses", n(self.order_addresses.len())),
            ("forecasts", n(self.forecasts.len())),
            ("history_revisions", n(self.history_revisions.values().map(BTreeMap::len).sum())),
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
        reconciled: &mut Vec<(String, bool)>,
    ) {
        if let AccountFact::HeldOrder {
            client_order_id,
            order_id,
            order_intent,
            listing,
            qty,
            adopted_filled,
            limit,
            worst_debit,
            worst_loss,
        } = fact
        {
            self.hold_order(
                (origin.to_owned(), account.to_owned(), client_order_id.clone()),
                Held {
                    order_id,
                    asset,
                    order_intent: *order_intent,
                    listing,
                    qty,
                    adopted_filled,
                    limit,
                    worst_debit,
                    worst_loss,
                },
                cut,
            );
        }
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
            // Held above, before the ledger is borrowed: the hold is the view's reserve.
            AccountFact::HeldOrder { .. } => {}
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
                } else if !ledger.wallet_legs.contains_key(posting_id) {
                    self.adoption.add(&self.pinned, origin, &leg.listing);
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
                    Some(existing) => match posting_inputs_refined(existing, posting) {
                        Some(refined) => {
                            if refined != *existing {
                                ledger
                                    .posting_inputs
                                    .insert(posting.posting_id.clone(), refined);
                                ledger.law.stale = true;
                            }
                        }
                        None => ledger.conflicts.push(format!(
                            "conflicting recorded inputs {}",
                            posting.posting_id
                        )),
                    },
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
                    Some(existing) => match order_fee_inputs_refined(existing, inputs.as_ref()) {
                        Some(refined) => {
                            if refined != *existing {
                                ledger
                                    .order_fee_inputs
                                    .insert(inputs.posting_id.clone(), refined);
                                ledger.law.stale = true;
                            }
                        }
                        None => ledger.conflicts.push(format!(
                            "conflicting order fee inputs {}",
                            inputs.posting_id
                        )),
                    },
                    None => {
                        self.adoption.add(&self.pinned, origin, &inputs.listing);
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
                        ledger.live_orders.remove(order_id);
                        order.terminal = true;
                        order.filled = None;
                        order.cut = cut;
                    }
                    order.status = "canceled".to_owned();
                }
                self.funding_index.live_orders_changed(ledger);
                if let Some(client) = resolved_client {
                    let key = (origin.to_owned(), account.to_owned(), client);
                    if let Some(reserve) = self.open_reserves.get_mut(&key) {
                        reserve.terminal_filled_cut.get_or_insert(cut);
                        self.reserve_notices.changed(&key);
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
                        self.adoption.add(&self.pinned, origin, listing);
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
                    reconciled.extend(ledger.reconcile_settlement_claims_for(&listing_key));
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
        if let PositionFact::WholeInventory { listings } = fact {
            // Each listed instrument was attested by this receipt, at this cut.
            let attestations = listings.iter().map(|listing| (listing.clone(), cut)).collect();
            return self.apply_position_fact(
                origin,
                account,
                &PositionFact::Inventory { attestations },
                cut,
                stamp,
            );
        }
        let inventory_source_retained = match fact {
            PositionFact::AbsentFromInventory {
                inventory_source, ..
            } => self.has_retained_source(inventory_source),
            PositionFact::PostingInputs { .. }
            | PositionFact::OccurrenceSource { .. }
            | PositionFact::Posting { .. }
            | PositionFact::Attestation { .. }
            | PositionFact::Inventory { .. }
            | PositionFact::WholeInventory { .. }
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
                    if !ledger.positions.contains_key(&scoped_key(listing.id())) {
                        self.adoption.add(&self.pinned, origin, listing);
                    }
                    ledger.attest(PositionRecord {
                        origin: origin.to_owned(),
                        account: account.to_owned(),
                        asset: None,
                        listing: listing.clone(),
                        qty: Q::zero(),
                        basis: PositionBasis::default(),
                        realized_pnl: None,
                        unrealized_pnl: None,
                        cut: *source_cut,
                        stamp: *source_stamp,
                    });
                }
            }
            PositionFact::PostingInputs { posting } => {
                match ledger.posting_inputs.get(&posting.posting_id) {
                    Some(existing) => match posting_inputs_refined(existing, posting) {
                        Some(refined) => {
                            if refined != *existing {
                                ledger
                                    .posting_inputs
                                    .insert(posting.posting_id.clone(), refined);
                                ledger.law.stale = true;
                            }
                        }
                        None => ledger.conflicts.push(format!(
                            "conflicting position inputs {}",
                            posting.posting_id
                        )),
                    },
                    None => {
                        self.adoption.add(&self.pinned, origin, &posting.listing);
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
                if !ledger.positions.contains_key(&scoped_key(listing.id())) {
                    self.adoption.add(&self.pinned, origin, listing);
                }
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
                        if let Some(held) = ledger.postings_held.checked_add(1) {
                            ledger.postings_held = held;
                        }
                    }
                }
            }
            PositionFact::Attestation { listing, quantity } => {
                if !ledger.positions.contains_key(&scoped_key(listing.id())) {
                    self.adoption.add(&self.pinned, origin, listing);
                }
                ledger.attest(PositionRecord {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: None,
                    listing: listing.clone(),
                    qty: quantity.clone(),
                    basis: PositionBasis::default(),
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
                if let Some(index) = self.adoption.0.get_mut() {
                    for key in ledger.inventory.iter().flat_map(|rows| rows.keys()) {
                        readiness::Adoption::release(index, origin, key);
                    }
                    for key in inventory.keys() {
                        readiness::Adoption::retain(index, &self.pinned, origin, key);
                    }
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
            // Applied above, as the inventory it states.
            PositionFact::WholeInventory { .. } => {}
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

    /// The account's positions from their opening (ACCEPTANCE B2, [`PositionLaw`]): the first
    /// complete inventory received since custody began relative to which every position posting
    /// received so far is placed ([`place`]). The current inventory states for each listing the
    /// opening's quantity plus the position postings after the opening received before it;
    /// while it does not, the account is pending, until the venue states an inventory that does.
    /// Each posting after the opening is held to the term that governs it. Nothing before the
    /// opening is a condition.
    pub fn check_account_positions(&self, origin: &str, account: &str) -> Verdict<Q> {
        let Some(ledger) = self.account_positions(origin, account) else {
            return Verdict::Rejected {
                reason: RejectReason::AttestationMissing,
            };
        };
        self.position_law(origin, account, ledger)
            .verdict(self, origin, ledger)
    }

    /// The conservation law's state for an account's positions: the one the fold keeps stepped,
    /// or, where a record it has not read has arrived, the law over the ledger as it stands.
    pub fn position_law<'a>(
        &self,
        origin: &str,
        account: &str,
        ledger: &'a AccountPositions,
    ) -> std::borrow::Cow<'a, PositionLaw> {
        let (custody, clock) = self.law_basis(origin);
        if ledger.law.current(ledger, custody, clock) {
            std::borrow::Cow::Borrowed(&ledger.law)
        } else {
            let mut law = PositionLaw::derive(self, origin, account, ledger);
            law.resettle(self, origin, ledger);
            std::borrow::Cow::Owned(law)
        }
    }

    /// Every account's stepped positions state has read every record its ledger holds and is
    /// the law over that ledger ([`PositionLaw::derive`]); the first that is not, named. What
    /// the fold's steps are held to on recorded tapes.
    pub fn check_position_laws(&self) -> Result<(), String> {
        for ((origin, account), ledger) in &self.account_positions {
            let (custody, clock) = self.law_basis(origin);
            if !ledger.law.current(ledger, custody, clock) {
                return Err(format!("{origin}: the stepped positions state is behind its ledger"));
            }
            let mut stepped = ledger.law.clone();
            stepped.resettle(self, origin, ledger);
            let mut derived = PositionLaw::derive(self, origin, account, ledger);
            derived.resettle(self, origin, ledger);
            if !stepped.same(&derived) {
                return Err(format!(
                    "{origin}: the stepped positions state is not the law over the ledger"
                ));
            }
        }
        Ok(())
    }

    /// Every inventory and every total the venue stated after an account's opening that the
    /// postings never explained while it stood, by account and, for cash, asset: the cut each
    /// was received at. None blocks a pool once a later statement is explained; each is a
    /// movement the venue posted nothing for, or posted out of the order it stated it in.
    pub fn never_explained(&self) -> Vec<(String, String, Option<Asset>, u64)> {
        let mut never = Vec::new();
        for ledger in self.accounts.values() {
            for cut in &self.cash_law(ledger).never {
                never.push((
                    ledger.origin.clone(),
                    ledger.account.clone(),
                    Some(ledger.asset.clone()),
                    *cut,
                ));
            }
        }
        for ((origin, account), ledger) in &self.account_positions {
            for cut in &self.position_law(origin, account, ledger).never {
                never.push((origin.clone(), account.clone(), None, *cut));
            }
        }
        never
    }

    /// Position posting `id` of instrument `key`, held to the term that governs it.
    pub(crate) fn position_posting_term(
        &self,
        origin: &str,
        ledger: &AccountPositions,
        key: &Key,
        id: &str,
    ) -> Verdict<Q> {
        let missing = Verdict::Rejected {
            reason: RejectReason::PostingTermMissing,
        };
        let Some(quantity) = ledger.positions.get(key).and_then(|p| p.postings.get(id)) else {
            return missing;
        };
        let Some(evidence) = ledger.posting_terms.get(&(key.clone(), id.to_owned())) else {
            return missing;
        };
        let Some(occurrence) = ledger.occurrences.get(&evidence.occurrence_id) else {
            return missing;
        };
        let Some((term, source)) = ledger.published_posting_terms.get(&evidence.term_id) else {
            return missing;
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
            return missing;
        }
        if ledger.posting_inputs.get(id).is_some_and(|inputs| {
            !self.posting_declaration_matches(origin, inputs, occurrence, term, source)
        }) {
            return missing;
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
        if conservation_admits(&check) {
            Verdict::Established { checked: Q::zero() }
        } else {
            check
        }
    }

    /// Step the positions law's state for the accounts `event` reached, by the one record it
    /// brought ([`PositionLaw`]); where the step does not decide the state, derive it.
    fn settle_position_law(&mut self, event: &Event, cut: u64) {
        use position_law::Brought;
        let one = |origin: &String, account: &String| vec![(origin.clone(), account.clone())];
        let (keys, brought): (Vec<(String, String)>, Brought<'_>) = match event {
            Event::PositionEvidence {
                origin,
                account,
                fact,
            } => (
                one(origin, account),
                match fact {
                    PositionFact::Posting {
                        listing,
                        posting_id,
                        ..
                    } => Brought::Posting(scoped_key(listing.id()), posting_id),
                    PositionFact::PostingInputs { posting } => Brought::Inputs(&posting.posting_id),
                    PositionFact::PostingCause {
                        listing,
                        posting_id,
                        ..
                    } => Brought::Cause(scoped_key(listing.id()), posting_id),
                    PositionFact::Inventory { .. } | PositionFact::WholeInventory { .. } => {
                        Brought::Inventory
                    }
                    PositionFact::Attestation { listing, .. }
                    | PositionFact::AbsentFromInventory { listing, .. } => {
                        Brought::Attested(scoped_key(listing.id()))
                    }
                    PositionFact::Occurrence { .. }
                    | PositionFact::PostingTerm { .. }
                    | PositionFact::OccurrenceSource { .. } => Brought::Rest,
                },
            ),
            Event::PositionAttested {
                origin,
                account,
                listing,
                ..
            } => (
                one(origin, account),
                Brought::Attested(scoped_key(listing.id())),
            ),
            Event::OrderState {
                origin,
                account,
                order_id,
                ..
            } => (one(origin, account), Brought::Order(order_id)),
            Event::OrderSubmitted {
                origin, account, ..
            } => (one(origin, account), Brought::Submissions),
            Event::AccountEvidence {
                origin,
                account,
                fact,
                ..
            } => (
                one(origin, account),
                match fact {
                    AccountFact::HeldOrder { .. } => Brought::Submissions,
                    AccountFact::Recourse { .. }
                    | AccountFact::PhysicalFill { .. }
                    | AccountFact::WalletLeg { .. }
                    | AccountFact::AttestationSource { .. }
                    | AccountFact::OrderAddress { .. }
                    | AccountFact::OccurrenceSource { .. }
                    | AccountFact::Occurrence { .. }
                    | AccountFact::PostingTerm { .. }
                    | AccountFact::OrderCancellation { .. }
                    | AccountFact::OrderPostingClosure { .. }
                    | AccountFact::SettlementClaim(_)
                    | AccountFact::PostingInputs { .. }
                    | AccountFact::OrderFeeInputs(_)
                    | AccountFact::PostingCause { .. }
                    | AccountFact::ExecutionPosting { .. }
                    | AccountFact::SeparateCommission { .. } => Brought::Rest,
                },
            ),
            Event::BalanceAttested {
                origin, account, ..
            }
            | Event::CashPosting {
                origin, account, ..
            }
            | Event::AccountSourceServed {
                origin, account, ..
            }
            | Event::Fill {
                origin, account, ..
            } => (one(origin, account), Brought::Rest),
            Event::ClockReading { .. } | Event::WordStated { .. } => {
                (self.account_positions.keys().cloned().collect(), Brought::Rest)
            }
            // A term declared may govern a posting already held to another.
            Event::VenueTermDeclared(_) => {
                for ledger in self.account_positions.values_mut() {
                    ledger.law.stale = true;
                }
                (self.account_positions.keys().cloned().collect(), Brought::Rest)
            }
            // No record of an account's positions.
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
            | Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => return,
        };
        for key in keys {
            let Some(mut law) = self
                .account_positions
                .get_mut(&key)
                .map(|ledger| std::mem::take(&mut ledger.law))
            else {
                continue;
            };
            let Some(ledger) = self.account_positions.get(&key) else {
                continue;
            };
            let (origin, account) = (&key.0, &key.1);
            let (custody, clock) = self.law_basis(origin);
            let stepped = !law.stale
                && law.custody == custody
                && law.step(self, origin, account, ledger, &brought, cut, clock)
                && law.current(ledger, custody, clock);
            if !stepped {
                let derived = law.derived.checked_add(1);
                law = PositionLaw::derive(self, origin, account, ledger);
                if let Some(derived) = derived {
                    law.derived = derived;
                }
            }
            law.resettle(self, origin, ledger);
            debug_assert!(
                {
                    let mut derived = PositionLaw::derive(self, origin, account, ledger);
                    derived.resettle(self, origin, ledger);
                    law.same(&derived)
                },
                "the positions law's stepped state is not the law over the ledger"
            );
            if let Some(ledger) = self.account_positions.get_mut(&key) {
                ledger.law = law;
            }
        }
    }

    fn refresh_account_reserves(&mut self, origin: &str, account: &str, cut: u64) {
        let start = (origin.to_owned(), account.to_owned(), String::new());
        let closures: Vec<_> = self.order_posting_closures.range(start..)
            .take_while(|((o, a, _), _)| o == origin && a == account)
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        if closures.is_empty() {
            return;
        }
        let mut reconciled = conservation_admits(&self.check_account_conservation(origin, account));
        for (rkey, closure) in closures {
            // Re-evaluate a previous closure from the durable intent. A late
            // fee, missing term or new keeper residual invalidates its slack.
            let committed = self.committed_filled_loss.contains_key(&rkey);
            let Some(mut reserve) = self.open_reserves.get(&rkey).cloned().or_else(|| {
                self.entry_intent(&rkey).filter(|_| committed).map(|(_, r)| r.clone())
            }) else {
                continue;
            };
            let mut due = reserve.original_debit.clone();
            if reconciled && reserve.asset == closure.asset {
                if let Some(debit) = self.closure_debit(&rkey, &closure) {
                    let release = releasable_after_reconciliation(
                        &reserve.original_debit, &debit, &closure.remaining_debit, true, true,
                    );
                    if conservation_admits(&release) {
                        due = closure.remaining_debit;
                    } else {
                        reconciled = false;
                        let key = (origin.to_owned(), account.to_owned(), scoped_key(reserve.asset.id()));
                        if let Some(ledger) = self.accounts.get_mut(&key) {
                            ledger.conflicts.push(format!("invalid continuation reserve for {}", rkey.2));
                        }
                    }
                }
            }
            if due.is_zero() && !committed {
                self.remove_reserve(&rkey);
                self.recoveries.close_changed(&rkey, true);
                self.committed_filled_loss.insert(rkey, (reserve.asset, reserve.worst_loss));
                self.note_capital_change(cut);
            } else if !due.is_zero() && (committed || due != reserve.worst_debit) {
                self.committed_filled_loss.remove(&rkey);
                reserve.worst_debit = due;
                self.put_reserve(rkey, reserve);
                self.note_capital_change(cut);
            }
        }
    }

    fn closure_debit(&self, rkey: &ReserveKey, closure: &OrderPostingClosure) -> Option<Q> {
        let ledger = self.account(&rkey.0, &rkey.1, &closure.asset)?;
        let declared: BTreeSet<_> = closure.posting_ids.iter().cloned().collect();
        if declared.len() != closure.posting_ids.len() {
            return None;
        }
        let order_id = self.posting_order(rkey)?;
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
            return None;
        }
        let amounts: Option<Vec<_>> = closure
            .posting_ids
            .iter()
            .map(|id| ledger.postings.get(id).map(|p| p.amount.clone()))
            .collect();

        Some(sum_postings(&amounts?).neg())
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

    /// The cut at which a record last added to, or changed, what the view holds of
    /// `(origin, account)`. A record delivered again and identical does not move it.
    pub fn account_changed_at(&self, origin: &str, account: &str) -> Option<u64> {
        self.account_changes
            .get(&(origin.to_owned(), account.to_owned()))
            .copied()
    }

    /// How many records of each kind the view holds where `event` can only add one or state a
    /// conflict: a posting, a fill, and the facts that state a posting's inputs, cause, term,
    /// occurrence or source. None for any other event. An event of these kinds that leaves every
    /// count as it was added nothing (each of them inserts under a new key, or pushes a
    /// conflict, or finds what it states already held).
    fn records_held(&self, event: &Event) -> Option<RecordsHeld> {
        let cash = |origin: &String, account: &String, asset: &Asset, occurrence: Option<u64>| {
            let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
            let mut held = RecordsHeld::default();
            if let Some(ledger) = self.accounts.get(&key) {
                held.counts = [
                    1,
                    ledger.postings.len(),
                    ledger.posting_inputs.len(),
                    ledger.order_fee_inputs.len(),
                    ledger.posting_terms.len(),
                    ledger.occurrences.len(),
                    ledger.published_posting_terms.len(),
                    ledger.execution_postings.len(),
                    ledger.conflicts.len(),
                    ledger.attestation_sources.len(),
                    ledger.fills.len(),
                    ledger.occurrence_sources.len(),
                    match occurrence.and_then(|id| ledger.occurrence_sources.get(&id)) {
                        Some(sources) => sources.len(),
                        None => 0,
                    },
                    usize::from(ledger.law.stale),
                ];
            }
            held
        };
        let positions = |origin: &String,
                         account: &String,
                         listing: Option<&Agreement>,
                         occurrence: Option<u64>| {
            let mut held = RecordsHeld::default();
            if let Some(ledger) = self
                .account_positions
                .get(&(origin.clone(), account.clone()))
            {
                held.counts = [
                    1,
                    ledger.positions.len(),
                    ledger.posting_inputs.len(),
                    0,
                    ledger.posting_terms.len(),
                    ledger.occurrences.len(),
                    ledger.published_posting_terms.len(),
                    match listing.and_then(|listing| ledger.positions.get(&scoped_key(listing.id()))) {
                        Some(position) => position.postings.len(),
                        None => 0,
                    },
                    ledger.conflicts.len(),
                    0,
                    0,
                    ledger.occurrence_sources.len(),
                    match occurrence.and_then(|id| ledger.occurrence_sources.get(&id)) {
                        Some(sources) => sources.len(),
                        None => 0,
                    },
                    0,
                ];
            }
            held
        };
        match event {
            Event::CashPosting {
                origin,
                account,
                asset,
                ..
            }
            | Event::Fill {
                origin,
                account,
                asset,
                ..
            } => Some(cash(origin, account, asset, None)),
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact,
            } => match fact {
                AccountFact::AttestationSource { .. }
                | AccountFact::PostingInputs { .. }
                | AccountFact::ExecutionPosting { .. }
                | AccountFact::OrderFeeInputs(_)
                | AccountFact::Occurrence { .. }
                | AccountFact::PostingTerm { .. }
                | AccountFact::PostingCause { .. } => Some(cash(origin, account, asset, None)),
                AccountFact::OccurrenceSource { occurrence_id, .. } => {
                    Some(cash(origin, account, asset, Some(*occurrence_id)))
                }
                AccountFact::HeldOrder { .. }
                | AccountFact::Recourse { .. }
                | AccountFact::PhysicalFill { .. }
                | AccountFact::WalletLeg { .. }
                | AccountFact::SeparateCommission { .. }
                | AccountFact::OrderAddress { .. }
                | AccountFact::OrderCancellation { .. }
                | AccountFact::OrderPostingClosure { .. }
                | AccountFact::SettlementClaim(_) => None,
            },
            Event::PositionEvidence {
                origin,
                account,
                fact,
            } => match fact {
                PositionFact::Posting { listing, .. } => {
                    Some(positions(origin, account, Some(listing), None))
                }
                PositionFact::PostingInputs { .. }
                | PositionFact::Occurrence { .. }
                | PositionFact::PostingTerm { .. }
                | PositionFact::PostingCause { .. } => Some(positions(origin, account, None, None)),
                PositionFact::OccurrenceSource { occurrence_id, .. } => {
                    Some(positions(origin, account, None, Some(*occurrence_id)))
                }
                PositionFact::AbsentFromInventory { .. }
                | PositionFact::Attestation { .. }
                | PositionFact::Inventory { .. }
                | PositionFact::WholeInventory { .. } => None,
            },
            Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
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
            | Event::PositionAttested { .. }
            | Event::OrderState { .. }
            | Event::AccountSourceServed { .. }
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::WordStated { .. }
            | Event::OrderSubmitted { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => None,
        }
    }

    /// What the law's placements read for `origin`: the cut custody of it began at, and the
    /// clock bound from there.
    pub(crate) fn law_basis(&self, origin: &str) -> (Option<u64>, Option<ClockBound>) {
        let custody = self.custody_start(origin);
        let clock = custody.and_then(|(_, custody_wall_ns)| {
            self.clock_bound_ns().map(|bound_ns| ClockBound {
                custody_wall_ns,
                bound_ns,
            })
        });
        (custody.map(|(cut, _)| cut), clock)
    }

    /// The conservation law's state for a cash ledger: the one the fold keeps stepped, or,
    /// where a record it has not read has arrived, the law over the ledger as it stands.
    pub fn cash_law<'a>(&self, ledger: &'a AccountLedger) -> std::borrow::Cow<'a, CashLaw> {
        let (custody, clock) = self.law_basis(&ledger.origin);
        if ledger.law.current(ledger, custody, clock) {
            std::borrow::Cow::Borrowed(&ledger.law)
        } else {
            std::borrow::Cow::Owned(CashLaw::derive(self, ledger))
        }
    }

    /// Every cash ledger's stepped state has read every record its ledger holds and is the
    /// law over that ledger ([`CashLaw::derive`]); the first that is not, named. What the
    /// fold's steps are held to on recorded tapes.
    pub fn check_cash_laws(&self) -> Result<(), String> {
        for ledger in self.accounts.values() {
            let (custody, clock) = self.law_basis(&ledger.origin);
            let name = || {
                format!(
                    "{} {}",
                    ledger.origin,
                    String::from_utf8_lossy(ledger.asset.id().code())
                )
            };
            if !ledger.law.current(ledger, custody, clock) {
                return Err(format!("{}: the stepped state is behind its ledger", name()));
            }
            if !ledger.law.same(&CashLaw::derive(self, ledger)) {
                return Err(format!("{}: the stepped state is not the law over the ledger", name()));
            }
        }
        Ok(())
    }

    /// O(1) check that every cash, position, and claims stepped state is current with its ledger
    /// (not stale and every record counter matches). Faster than [`Self::check_laws`] on envelopes
    /// whose ledgers did not change.
    pub fn check_laws_current(&self) -> Result<(), String> {
        for ledger in self.accounts.values() {
            let (custody, clock) = self.law_basis(&ledger.origin);
            let name = || {
                format!(
                    "{} {}",
                    ledger.origin,
                    String::from_utf8_lossy(ledger.asset.id().code())
                )
            };
            if !ledger.law.current(ledger, custody, clock) {
                return Err(format!("{}: the stepped state is behind its ledger", name()));
            }
            if !ledger.claims.current(ledger) {
                return Err(format!("{}: the stepped claims are behind their ledger", name()));
            }
        }
        for ((origin, _), ledger) in &self.account_positions {
            let (custody, clock) = self.law_basis(origin);
            if !ledger.law.current(ledger, custody, clock) {
                return Err(format!("{origin}: the stepped positions state is behind its ledger"));
            }
        }
        Ok(())
    }

    /// Every stepped state of the conservation law, cash and positions, is the law over its
    /// ledger ([`Self::check_cash_laws`], [`Self::check_position_laws`]), and every stepped
    /// partition of cash by claim is the partition over its ledger ([`Self::check_claims`]).
    pub fn check_laws(&self) -> Result<(), String> {
        self.check_cash_laws()?;
        self.check_position_laws()?;
        self.check_claims()
    }

    /// Every cash ledger's stepped partition by settlement claim has read every record its
    /// ledger holds and is [`AccountLedger::claim_cash`] over that ledger; the first that is
    /// not, named.
    pub fn check_claims(&self) -> Result<(), String> {
        for ledger in self.accounts.values() {
            let name = || {
                format!(
                    "{} {}",
                    ledger.origin,
                    String::from_utf8_lossy(ledger.asset.id().code())
                )
            };
            if !ledger.claims.current(ledger) {
                return Err(format!("{}: the stepped claims are behind their ledger", name()));
            }
            let over = ledger.claim_cash();
            let same = match (ledger.claims.groups(), &over) {
                (Some(stepped), Ok(over)) => stepped == over,
                (None, Err(_)) => true,
                (Some(_), Err(_)) | (None, Ok(_)) => false,
            };
            if !same {
                return Err(format!(
                    "{}: the stepped claims are not the partition over the ledger",
                    name()
                ));
            }
        }
        Ok(())
    }

    /// Step the partition by claim of the ledger `event` reached, by the one record it brought
    /// ([`Claims`]); where a posting was restated or withdrawn, or the step left a record
    /// unread, derive it.
    fn settle_claims(&mut self, event: &Event, reconciled: &[(String, bool)]) {
        use claims::Brought;
        let (origin, account, asset, brought) = match event {
            Event::CashPosting {
                origin,
                account,
                asset,
                posting_id,
                ..
            } => (origin, account, asset, Brought::Posting(posting_id)),
            Event::Fill {
                origin,
                account,
                asset,
                trade_id,
                ..
            } => (origin, account, asset, Brought::Fill(trade_id)),
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact,
            } => (
                origin,
                account,
                asset,
                match fact {
                    AccountFact::PostingInputs { posting } => Brought::Posting(&posting.posting_id),
                    AccountFact::OrderFeeInputs(inputs) => Brought::Posting(&inputs.posting_id),
                    AccountFact::ExecutionPosting { posting_id, .. }
                    | AccountFact::PostingCause { posting_id, .. } => Brought::Posting(posting_id),
                    AccountFact::SeparateCommission {
                        trade_id,
                        posting_id,
                    } => Brought::Commission {
                        trade: trade_id,
                        posting: posting_id,
                    },
                    AccountFact::SettlementClaim(claim) => Brought::Posting(&claim.posting_id),
                    AccountFact::HeldOrder { .. }
                    | AccountFact::Recourse { .. }
                    | AccountFact::PhysicalFill { .. }
                    | AccountFact::WalletLeg { .. }
                    | AccountFact::AttestationSource { .. }
                    | AccountFact::OrderAddress { .. }
                    | AccountFact::OccurrenceSource { .. }
                    | AccountFact::Occurrence { .. }
                    | AccountFact::PostingTerm { .. }
                    | AccountFact::OrderCancellation { .. }
                    | AccountFact::OrderPostingClosure { .. } => Brought::Rest,
                },
            ),
            // No record a posting's claim is read from.
            Event::BalanceAttested { .. }
            | Event::PositionAttested { .. }
            | Event::PositionEvidence { .. }
            | Event::AccountSourceServed { .. }
            | Event::OrderState { .. }
            | Event::OrderSubmitted { .. }
            | Event::ClockReading { .. }
            | Event::WordStated { .. }
            | Event::ListingDeclared { .. }
            | Event::AgreementTerms { .. }
            | Event::AccountTerms { .. }
            | Event::AccountLifecycle { .. }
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
            | Event::SourceServed { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => return,
        };
        let key = (origin.clone(), account.clone(), scoped_key(asset.id()));
        let Some(ledger) = self.accounts.get_mut(&key) else {
            return;
        };
        let mut claims = std::mem::take(&mut ledger.claims);
        claims.step(ledger, &brought);
        claims.reconcile(ledger, reconciled);
        if !claims.current(ledger) {
            let derived = claims.derived.checked_add(1);
            claims = Claims::derive(ledger);
            if let Some(derived) = derived {
                claims.derived = derived;
            }
        }
        debug_assert!(
            match (claims.groups(), ledger.claim_cash()) {
                (Some(stepped), Ok(over)) => *stepped == over,
                (None, Err(_)) => true,
                (Some(_), Err(_)) | (None, Ok(_)) => false,
            },
            "the stepped claims are not the partition over the ledger"
        );
        ledger.claims = claims;
    }

    /// Step the law's state for the ledgers `event` reached, by the one record it brought
    /// (`state::law`); where the step does not decide the state, derive it.
    fn settle_cash_law(&mut self, event: &Event, cut: u64, reconciled: &[(String, bool)]) {
        enum Brought<'a> {
            Statement,
            Posting(&'a str),
            Link(&'a str),
            SeparateCommission { trade: &'a str, posting: &'a str },
            Occurrence(u64),
            PostingTerm(u64),
            SettlementClaim,
            Fill { trade: &'a str, order: &'a str },
            Order(&'a str),
            Submissions,
            Agreement { key: Key, code: Option<&'a [u8]> },
            Terms,
            Rest,
        }
        let ledger_key = |origin: &String, account: &String, asset: &Asset| {
            (origin.clone(), account.clone(), scoped_key(asset.id()))
        };
        let (keys, brought): (Vec<AccountKey>, Brought<'_>) = match event {
            Event::BalanceAttested {
                origin,
                account,
                asset,
                total_cash,
                ..
            } => (
                vec![ledger_key(origin, account, asset)],
                match total_cash {
                    Some(_) => Brought::Statement,
                    None => Brought::Rest,
                },
            ),
            Event::CashPosting {
                origin,
                account,
                asset,
                posting_id,
                ..
            } => (
                vec![ledger_key(origin, account, asset)],
                Brought::Posting(posting_id),
            ),
            Event::AccountEvidence {
                origin,
                account,
                asset,
                fact,
            } => match fact {
                AccountFact::PostingInputs { posting } => (
                    vec![ledger_key(origin, account, asset)],
                    Brought::Link(&posting.posting_id),
                ),
                AccountFact::OrderFeeInputs(inputs) => (
                    vec![ledger_key(origin, account, asset)],
                    Brought::Link(&inputs.posting_id),
                ),
                AccountFact::PostingCause { posting_id, .. }
                | AccountFact::ExecutionPosting { posting_id, .. } => (
                    vec![ledger_key(origin, account, asset)],
                    Brought::Link(posting_id),
                ),
                AccountFact::SeparateCommission {
                    trade_id,
                    posting_id,
                } => (
                    vec![ledger_key(origin, account, asset)],
                    Brought::SeparateCommission {
                        trade: trade_id,
                        posting: posting_id,
                    },
                ),
                AccountFact::Occurrence { occurrence } => (
                    vec![ledger_key(origin, account, asset)],
                    Brought::Occurrence(occurrence.id),
                ),
                AccountFact::OccurrenceSource { occurrence_id, .. } => (
                    vec![ledger_key(origin, account, asset)],
                    Brought::Occurrence(*occurrence_id),
                ),
                AccountFact::PostingTerm { term, .. } => (
                    vec![ledger_key(origin, account, asset)],
                    Brought::PostingTerm(term.id),
                ),
                AccountFact::SettlementClaim(_) => (
                    vec![ledger_key(origin, account, asset)],
                    Brought::SettlementClaim,
                ),
                AccountFact::HeldOrder { .. } => (
                    self.accounts
                        .keys()
                        .filter(|(o, a, _)| o == origin && a == account)
                        .cloned()
                        .collect(),
                    Brought::Submissions,
                ),
                AccountFact::Recourse { .. }
                | AccountFact::PhysicalFill { .. }
                | AccountFact::WalletLeg { .. }
                | AccountFact::AttestationSource { .. }
                | AccountFact::OrderAddress { .. }
                | AccountFact::OrderCancellation { .. }
                | AccountFact::OrderPostingClosure { .. } => {
                    (vec![ledger_key(origin, account, asset)], Brought::Rest)
                }
            },
            Event::OrderState {
                origin,
                account,
                asset,
                order_id,
                ..
            } => (
                vec![ledger_key(origin, account, asset)],
                Brought::Order(order_id),
            ),
            Event::OrderSubmitted {
                origin, account, ..
            } => (
                self.accounts
                    .keys()
                    .filter(|(o, a, _)| o == origin && a == account)
                    .cloned()
                    .collect(),
                Brought::Submissions,
            ),
            Event::Fill {
                origin,
                account,
                asset,
                trade_id,
                order_id,
                ..
            } => (
                vec![ledger_key(origin, account, asset)],
                Brought::Fill {
                    trade: trade_id,
                    order: order_id,
                },
            ),
            Event::AccountSourceServed {
                origin, account, ..
            }
            | Event::AccountTerms {
                origin, account, ..
            }
            | Event::AccountLifecycle {
                origin, account, ..
            } => {
                let matching: Vec<AccountKey> = self
                    .accounts
                    .iter()
                    .filter(|((o, a, _), ledger)| {
                        o == origin && a == account && !ledger.law.after.is_empty()
                    })
                    .map(|(k, _)| k.clone())
                    .collect();
                if matching.is_empty() {
                    return;
                }
                (matching, Brought::Terms)
            }
            Event::VenueTermDeclared(rec) => {
                let matching: Vec<AccountKey> = self
                    .accounts
                    .iter()
                    .filter(|((o, _, _), ledger)| {
                        *o == rec.origin && !ledger.law.after.is_empty()
                    })
                    .map(|(k, _)| k.clone())
                    .collect();
                if matching.is_empty() {
                    return;
                }
                (matching, Brought::Terms)
            }
            Event::SourceServed { .. } => {
                let matching: Vec<AccountKey> = self
                    .accounts
                    .iter()
                    .filter(|(_, ledger)| !ledger.law.after.is_empty())
                    .map(|(k, _)| k.clone())
                    .collect();
                if matching.is_empty() {
                    return;
                }
                (matching, Brought::Terms)
            }
            Event::ListingDeclared { listing, .. }
            | Event::AgreementTerms { agreement: listing, .. } => {
                let key = scoped_key(listing.id());
                let code = matches!(event, Event::ListingDeclared { .. }).then(|| listing.id().code());
                let readers = self.cash_readers.get_or_init(|| law::Readers::at(self));
                let matching = readers.matching(&key, code);
                for (origin, account, _) in &matching {
                    self.funding_index.account_changed(origin, account);
                }
                debug_assert_eq!(matching, self.accounts.iter().filter(|(_, ledger)| {
                    !ledger.law.after.is_empty() && (ledger.law.by_agreement.contains_key(&key)
                        || code.is_some_and(|c| ledger.law.by_code.contains_key(c)))
                }).map(|(account, _)| account.clone()).collect::<Vec<_>>());
                (matching, Brought::Agreement { key, code })
            }
            Event::PositionAttested {
                origin, account, ..
            }
            | Event::PositionEvidence {
                origin, account, ..
            } => (
                self.accounts
                    .keys()
                    .filter(|(o, a, _)| o == origin && a == account)
                    .cloned()
                    .collect(),
                Brought::Rest,
            ),
            Event::ClockReading { .. } | Event::WordStated { .. } => {
                (self.accounts.keys().cloned().collect(), Brought::Rest)
            }
            // No record of an account's cash or posting terms.
            Event::BookSnapshot { .. }
            | Event::BookUpdates { .. }
            | Event::TradePrint { .. }
            | Event::RfqSignal { .. }
            | Event::Determination { .. }
            | Event::SettlementFinalized { .. }
            | Event::StreamTick { .. }
            | Event::OfficialRelease { .. }
            | Event::LifecycleSignal { .. }
            | Event::SourceUnavailable { .. }
            | Event::Maintenance { .. }
            | Event::OrderDispatched { .. }
            | Event::ForecastIssued { .. } => return,
        };
        for key in keys {
            let Some(mut law) = self
                .accounts
                .get_mut(&key)
                .map(|ledger| std::mem::take(&mut ledger.law))
            else {
                continue;
            };
            let Some(ledger) = self.accounts.get(&key) else {
                continue;
            };
            let (custody, clock) = self.law_basis(&ledger.origin);
            let conflicts_unchanged = law.has_conflicts == !ledger.conflicts.is_empty();
            let stepped = !law.stale
                && conflicts_unchanged
                && law.custody == custody
                && {
                    let base = if !reconciled.is_empty() {
                        let ok = reconciled
                            .iter()
                            .filter(|(_, is_new)| *is_new)
                            .all(|(id, _)| law.posting_received(self, ledger, id, clock))
                            && reconciled
                                .iter()
                                .all(|(id, _)| law.posting_linked(self, ledger, id, clock));
                        if ok {
                            law.refresh_unapplied_claims(ledger, clock);
                            if let Brought::Fill { trade, order } = &brought {
                                law.refresh_trade(self, ledger, trade);
                                law.refresh_order(self, ledger, order);
                            }
                        }
                        ok
                    } else {
                        match &brought {
                            Brought::Statement => law.statement_received(ledger, cut, clock),
                            Brought::Posting(id) => law.posting_received(self, ledger, id, clock),
                            Brought::Link(id) => law.posting_linked(self, ledger, id, clock),
                            Brought::SeparateCommission { trade, posting } => {
                                let ok = law.posting_linked(self, ledger, posting, clock);
                                if ok {
                                    law.refresh_trade(self, ledger, trade);
                                }
                                ok
                            }
                            Brought::Occurrence(occ) => {
                                law.seen = law::Seen::of(ledger);
                                law.refresh_occurrence(self, ledger, *occ);
                                true
                            }
                            Brought::PostingTerm(term_id) => {
                                law.seen = law::Seen::of(ledger);
                                law.refresh_term(self, ledger, *term_id);
                                true
                            }
                            Brought::SettlementClaim => {
                                law.seen = law::Seen::of(ledger);
                                law.refresh_unapplied_claims(ledger, clock);
                                true
                            }
                            Brought::Fill { trade, order } => {
                                law.seen = law::Seen::of(ledger);
                                law.refresh_trade(self, ledger, trade);
                                law.refresh_order(self, ledger, order);
                                true
                            }
                            Brought::Order(order) => law.order_stated(self, ledger, order),
                            Brought::Submissions => law.submissions_changed(self, ledger),
                            Brought::Agreement { key, code } => {
                                law.refresh_agreement(self, ledger, key, *code);
                                true
                            }
                            Brought::Terms => {
                                law.refresh_all_terms(self, ledger);
                                true
                            }
                            Brought::Rest => true,
                        }
                    };
                    base
                }
                && law.current(ledger, custody, clock);
            if !stepped {
                let derived = law.derived.checked_add(1);
                law.replace(CashLaw::derive(self, ledger));
                if let Some(derived) = derived {
                    law.derived = derived;
                }
            }
            debug_assert!(
                law.same(&CashLaw::derive(self, ledger)),
                "the law's stepped state is not the law over the ledger"
            );
            if let Some(index) = self.cash_readers.get_mut() {
                index.update(&key, &mut law);
            } else {
                law.changed.clear();
            }
            if let Some(ledger) = self.accounts.get_mut(&key) {
                ledger.law = law;
            }
        }
    }

    /// The account's opening (ACCEPTANCE B2): the first statement of total cash received at or
    /// after custody began relative to which every posting received so far is placed
    /// ([`place`]). A posting nothing places moves the opening to a later statement; it is never
    /// taken as part of the account's change.
    pub fn opening(&self, ledger: &AccountLedger) -> Option<u64> {
        self.cash_law(ledger).opening
    }

    /// The account's cash from its opening ([`CashLaw`]).
    pub fn check_opening_cash(&self, ledger: &AccountLedger) -> Verdict<Q> {
        let (_, clock) = self.law_basis(&ledger.origin);
        match self.cash_law(ledger).verdict(ledger, clock) {
            Ok(checked) => Verdict::Established { checked },
            Err(stopped) => stopped.0,
        }
    }

    /// The postings after the account's opening, in posting-id order.
    pub fn cash_after<'a>(&self, ledger: &'a AccountLedger) -> Vec<(&'a String, &'a PostingRecord)> {
        self.cash_law(ledger).after(ledger)
    }

    /// Place postings on this unit against the statement whose available
    /// figure we are spending. A delayed history page may contain bookings
    /// already reflected in a different unit's shared collateral.
    fn unreflected(
        &self,
        ledger: &AccountLedger,
        reporting: &AccountLedger,
        cut: u64,
    ) -> Vec<Q> {
        let law = self.cash_law(ledger);
        let own = &law.own;
        let (_, clock) = self.law_basis(&ledger.origin);
        // A single reply can state several wallets with distinct last-update
        // instants. Place each booking against its wallet's own row when
        // present. A separate buying-power reply only states the pool.
        let attestation = ledger.cash_attestations.get(&cut)
            .or_else(|| reporting.cash_attestations.get(&cut));
        let received_wall_ns = match (attestation, reporting.available_stamp) {
            (Some(attested), _) => attested.received_wall_ns,
            (None, Some(stamp)) if reporting.available_cut == Some(cut) => stamp.wall_ns,
            (None, Some(_) | None) => {
                return law.received_after(ledger, cut).into_iter()
                    .map(|(_, posting)| posting.amount.clone()).collect();
            }
        };
        let stated = Stated {
            cut,
            received_wall_ns,
            as_of: attestation.and_then(|a| a.as_of.as_ref()),
        };
        let bounds = ClockBounds::of(&stated, clock);
        // With no venue instant, place already knows that receipts up to
        // the statement are within it. Only the later receipts need a test.
        let read = match stated.as_of {
            Some(_) => ledger.postings.iter().collect(),
            None => law.received_after(ledger, cut),
        };
        read.into_iter()
            .filter(|(id, posting)| {
                place_bounded(&ledger.placeable(id, posting, own), &stated, &bounds).0
                    != Placement::Within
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
        for ledger in ledgers {
            found = true;
            if let Err(stopped) = self.conserved_ledger(ledger) {
                return stopped.0;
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

    /// The first step of the conservation law that does not hold for `(origin, account)`'s pool
    /// in `asset`, with the figures it compared; none where the pool is established. The law's
    /// own walk, read for where it stops ([`Self::check_pool_conservation`] reads its verdict).
    pub fn pool_cause(&self, origin: &str, account: &str, asset: &Asset) -> Option<PoolCause> {
        let Some(ledger) = self.account(origin, account, asset) else {
            return Some(PoolCause::NoStatement);
        };
        if let Err(stopped) = self.conserved_ledger(ledger) {
            return Some(stopped.1);
        }
        (!conservation_admits(&self.check_account_positions(origin, account)))
            .then_some(PoolCause::Positions)
    }

    /// The conservation law's walk over one account's cash, from its opening to its last
    /// posting (ACCEPTANCE B2): where it does not hold, the verdict it ends on and the step.
    fn conserved_ledger(&self, ledger: &AccountLedger) -> Result<(), Box<(Verdict<Q>, PoolCause)>> {
        if let Err(reason) = self.delivery_receipts(ledger) {
            return Err(Box::new((
                Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                },
                PoolCause::PhysicalDelivery(reason),
            )));
        }
        let law = self.cash_law(ledger);
        let (_, clock) = self.law_basis(&ledger.origin);
        law.verdict(ledger, clock)?;
        let Some(opening) = law.opening else {
            return Err(Box::new((
                Verdict::Rejected {
                    reason: RejectReason::IncompleteHistory,
                },
                PoolCause::NoCustody,
            )));
        };
        if !ledger
            .attestation_sources
            .get(&opening)
            .is_some_and(|source| self.has_retained_source(source))
        {
            return Err(Box::new((
                Verdict::Rejected {
                    reason: RejectReason::AttestationMissing,
                },
                PoolCause::OpeningSourceMissing { opening },
            )));
        }
        // What the law checks is the account's change since its opening: every posting after
        // it, each by the term that governs it, and every post-opening settlement claim applied.
        // Read in O(1) from the stepped state kept on `CashLaw` (`terms_verdict`).
        law.terms_verdict(self, ledger)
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
            return self.desk_order_fee(ledger, id, amount);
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

    /// Whether `sub_account` is linked to `base_account` on `origin` by a declared
    /// `AccountFact::Recourse` edge (for example, a venue clearing sleeve whose obligations draw
    /// on the credential's primary account).
    pub fn has_recourse_link(&self, origin: &str, base_account: &str, sub_account: &str) -> bool {
        self.accounts.values().any(|ledger| {
            ledger.origin == origin
                && ((ledger.account == base_account
                    && ledger
                        .recourse
                        .iter()
                        .any(|(o, a, _)| o == origin && a == sub_account))
                    || (ledger.account == sub_account
                        && ledger
                            .recourse
                            .iter()
                            .any(|(o, a, _)| o == origin && a == base_account)))
        })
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
        let Some(bal) = self.account_term_scalar(origin, account, &scope, b"shard_balance") else {
            return true;
        };
        // Venue shard balances (e.g. Kalshi `balance_breakdown`) are gross of resting orders, so
        // every folded open reserve on this shard (or with an unresolvable shard, fail closed)
        // must be deducted alongside the candidate + pending overlay `needed`.
        let held = self.shard_held(origin, account, &ex_q);
        !matches!(bal.compare(&held.add(needed)), Cmp::Less)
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
        let key = (origin.to_owned(), account.to_owned(), client_order_id.to_owned());
        let mut matches = self.order_id_to_client.ids(&key);
        let id = matches.next()?;
        matches.next().is_none().then(|| id.to_owned())
    }

    /// Look up the desk/custody `client_order_id` bound to `(origin, account, order_id)` (including
    /// `held:<order_id>` for adopted open orders with no echoed client ID).
    pub fn client_order_id_for(
        &self,
        origin: &str,
        account: &str,
        order_id: &str,
    ) -> Option<&str> {
        self.order_id_to_client
            .get(&(origin.to_owned(), account.to_owned(), order_id.to_owned()))
            .map(String::as_str)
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
        let mut addresses = self.addresses_for(origin, account, target)
            .filter_map(|(api_client, address)| (api_client == client).then_some(address));
        let result = addresses.next()?;
        addresses.next().is_none().then_some(result)
    }

    /// All current clients with exactly one safe cancellation address for
    /// this order. The connected API client remains a dispatch-time input.
    pub fn cancellation_addresses(
        &self, origin: &str, account: &str, target: &str,
    ) -> BTreeMap<String, String> {
        let mut clients = BTreeMap::new();
        for (client, address) in self.addresses_for(origin, account, target) {
            clients.entry(client).and_modify(|unique| *unique = None).or_insert(Some(address));
        }
        clients.into_iter().filter_map(|(client, unique)| {
            Some((client.to_owned(), unique?.to_owned()))
        }).collect()
    }

    fn addresses_for<'a, 'b: 'a>(
        &'b self, origin: &'a str, account: &'a str, target: &'a str,
    ) -> impl Iterator<Item = (&'b str, &'b str)> + 'a {
        let start = (origin.to_owned(), account.to_owned(), String::new(), String::new());
        self.order_addresses.range(start..)
            .take_while(move |((o, a, _, _), _)| o == origin && a == account)
            .filter_map(move |((o, a, client, address), ids)| {
                if ids.len() != 1 {
                    return None;
                }
                let id = ids.first()?;
                let reference = self.order_id_to_client.get(&(o.clone(), a.clone(), id.clone()));
                (id == target || reference.is_some_and(|v| v == target))
                    .then_some((client.as_str(), address.as_str()))
            })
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

    /// Authoritative terminal outcome of a parent IOC order on custody, shared
    /// identically by live contingent dispatch and cold `order_audit` replay.
    /// Returns `None` while the parent is still in flight or unconfirmed.
    pub fn confirmed_parent_outcome(
        &self,
        origin: &str,
        account: Option<&str>,
        client_order_id: &str,
    ) -> Option<crate::ParentFillOutcome> {
        let mut uncertain = false;
        let mut rejected = false;
        let mut accepted = false;
        for ((o, a, cid), dispatches) in &self.liquidity_dispatches {
            if o != origin || cid != client_order_id {
                continue;
            }
            if account.is_some_and(|want| want != a) {
                continue;
            }
            for (_, outcome) in dispatches {
                match outcome {
                    DispatchOutcome::WireUncertain => uncertain = true,
                    DispatchOutcome::PreSendRefused | DispatchOutcome::VenueRejected => {
                        rejected = true;
                    }
                    DispatchOutcome::Accepted => accepted = true,
                }
            }
        }
        for ((o, a, _), ledger) in &self.accounts {
            if o != origin || account.is_some_and(|want| want != a) {
                continue;
            }
            for order in ledger.orders.values() {
                if order.client_order_id != client_order_id {
                    continue;
                }
                if !order.terminal {
                    return None;
                }
                let mut sum_fills = Q::zero();
                for fill in ledger.fills.values() {
                    if fill.order_id == order.order_id && fill.qty.is_positive() {
                        sum_fills = sum_fills.add(&fill.qty);
                    }
                }
                let confirmed = match &order.filled {
                    Some(stated) if matches!(stated.compare(&sum_fills), Cmp::Greater) => {
                        stated.clone()
                    }
                    Some(_) | None => sum_fills,
                };
                return Some(crate::ParentFillOutcome::Terminal { filled: confirmed });
            }
        }
        if uncertain {
            return Some(crate::ParentFillOutcome::Uncertain);
        }
        if rejected && !accepted {
            return Some(crate::ParentFillOutcome::Rejected);
        }
        None
    }

    pub fn open_rfqs(&self) -> &BTreeMap<(String, String), RfqRecord> {
        &self.rfqs
    }

    /// The participant's quote survives closure of the public invitation.
    /// Its execution enters the ordinary order ledger under a separate ID.
    pub fn quote(&self, origin: &str, rfq: &str, quote: &str) -> Option<&RfqRecord> {
        self.quotes.get(&(origin.to_owned(), rfq.to_owned(), quote.to_owned()))
    }

    #[allow(clippy::too_many_arguments)]
    fn rfq(
        &mut self,
        origin: &str,
        listing: &Agreement,
        rfq_id: &str,
        action: RfqAction,
        side: Option<exact::schema::Side>,
        qty: Option<&Q>,
        price: Option<&Q>,
        details: Option<&RfqDetails>,
        cut: u64,
        stamp: Stamp,
    ) {
        let key = (origin.to_owned(), rfq_id.to_owned());
        // A participant row carries only the accepted size in qty. Offered
        // sizes are per side in details, including on QuoteCreated.
        let qty = match action {
            RfqAction::QuoteCreated | RfqAction::QuoteDeleted => None,
            RfqAction::Created | RfqAction::Deleted | RfqAction::QuoteAccepted
            | RfqAction::QuoteExecuted | RfqAction::QuoteConfirmed => qty,
        };
        let mut row = RfqRecord {
            origin: origin.to_owned(),
            listing: listing.clone(),
            rfq_id: rfq_id.to_owned(),
            action,
            side,
            qty: qty.cloned(),
            price: price.cloned(),
            details: match details {
                Some(stated) => stated.clone(),
                None => RfqDetails::default(),
            },
            last_seen_cut: cut,
            last_seen_wall_ns: stamp.wall_ns,
            cut,
            stamp,
        };
        match action {
            RfqAction::Created => {
                if !self.is_retired(listing) {
                    if let Some(old) = self.rfqs.get_mut(&key).filter(|r| r.listing == *listing) {
                        row.inherit_terms(old);
                        if row.same_terms(old) {
                            old.last_seen_cut = cut;
                            old.last_seen_wall_ns = old.last_seen_wall_ns.max(stamp.wall_ns);
                            if self.rfq_deadlines.ready {
                                self.rfq_deadlines.entries.insert((rfq_expiry_ns(old), key));
                            }
                            return;
                        }
                    }
                    let exp = rfq_expiry_ns(&row);
                    let now = match self.last_stamp {
                        Some(last) => i128::from(last.wall_ns),
                        None => i128::from(stamp.wall_ns),
                    };
                    if exp <= now {
                        return;
                    }
                    self.bindings.tender(&key);
                    if self.rfq_deadlines.ready {
                        self.rfq_deadlines.entries.insert((exp, key.clone()));
                    }
                    self.rfqs.insert(key, row);
                }
                return;
            }
            RfqAction::Deleted => {
                self.bindings.tender(&key);
                self.rfqs.remove(&key);
                return;
            }
            RfqAction::QuoteAccepted | RfqAction::QuoteConfirmed | RfqAction::QuoteExecuted => {
                self.bindings.tender(&key);
                if let Some(invitation) = self.rfqs.remove(&key) {
                    row.inherit_terms(&invitation);
                }
            }
            RfqAction::QuoteCreated | RfqAction::QuoteDeleted => {}
        }
        let Some(id) = &row.details.quote_id else {
            // An aggregate RFQ status is not a participant's ticket.
            return;
        };
        let quote_key = (key.0, key.1, id.clone());
        if let Some(old) = self.quotes.get_mut(&quote_key) {
            if old.action == RfqAction::QuoteDeleted && action == RfqAction::QuoteExecuted
                || action != RfqAction::QuoteDeleted && row.incompatible_exercise(old)
            {
                self.dispute_ticket(quote_key, cut);
                return;
            }
            if old.action == RfqAction::QuoteExecuted {
                // A late acceptance can supply the missing side and quantities.
                // Preserve the execution timestamp and the maker's native order.
                let mut completed = old.clone();
                completed.inherit_terms(&row);
                completed.last_seen_cut = cut;
                row = completed;
            } else if old.action == RfqAction::QuoteDeleted
                || old.action == RfqAction::QuoteConfirmed && action == RfqAction::QuoteAccepted
                || old.action != RfqAction::QuoteCreated && action == RfqAction::QuoteCreated
            {
                return;
            }
            row.inherit_terms(old);
            if row.same_terms(old) {
                old.last_seen_cut = cut;
                return;
            }
        }
        let terminal = matches!(row.action, RfqAction::QuoteExecuted | RfqAction::QuoteDeleted);
        self.ticket_changed(&quote_key);
        self.quotes.insert(quote_key.clone(), row);
        if terminal {
            self.apply_exercise(&quote_key, cut);
        }
    }

    pub fn open_reserves(&self) -> &BTreeMap<ReserveKey, Reserve> {
        &self.open_reserves
    }

    /// Settlement/funding asset of an order that has already left `open_reserves` via terminal
    /// fill (`committed_filled_loss`) or terminal zero-fill release (`released_zero_fill_reserves`).
    pub fn closed_order_asset(
        &self,
        origin: &str,
        account: &str,
        client_order_id: &str,
    ) -> Option<&Asset> {
        let key = (
            origin.to_owned(),
            account.to_owned(),
            client_order_id.to_owned(),
        );
        self.committed_filled_loss
            .get(&key)
            .or_else(|| self.released_zero_fill_reserves.get(&key))
            .map(|(asset, _)| asset)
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
        self.check_funded_with_pending(origin, account, asset, candidate_debit, std::iter::empty())
    }

    /// Apply the same collateral constraint on both sides of the WAL watermark.
    /// Other coordinates in the clearing group cannot be subtracted in this
    /// unit without a declared conversion and collateral allocation.
    pub fn check_funded_with_pending<'a>(
        &'a self,
        origin: &str,
        account: &str,
        asset: &Asset,
        candidate_debit: &Q,
        pending: impl Iterator<Item = (&'a str, &'a str, &'a Asset, &'a Q)>,
    ) -> Funded {
        let basis = match self.funding_basis(origin, account, asset) {
            Ok(basis) => basis,
            Err(reason) => return Funded::Invalid { reason },
        };
        let mut reserves = std::borrow::Cow::Borrowed(basis.reserves.as_slice());
        for (venue, owner, unit, debit) in pending {
            if debit.is_zero() {
                continue;
            }
            if (venue, owner) == (origin, account) && unit == asset {
                reserves.to_mut().push(Opt::Some { value: debit.clone() });
            } else if basis.shares(venue, owner) {
                return Funded::Invalid { reason: FundingInvalid::ReserveMissing };
            }
        }
        funded(&basis.attested, &reserves, &Opt::Some { value: candidate_debit.clone() })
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
            Some(cid) => {
                if cid != target_id && self.open_reserves.contains_key(&(
                    origin.to_owned(), account.to_owned(), target_id.to_owned(),
                )) {
                    return None;
                }
                cid.as_str()
            }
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
        let existing_enc = self.encumbrance(origin, account, &asset_key);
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
        resolved.scalar(param_code).cloned()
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

    fn note_private_terms(&mut self, origin: &str, account: &str, cut: u64) {
        self.bindings.account_changed(origin, account);
        if let Some(index) = self.term_changes.get_mut() {
            let last = index.entry((origin.to_owned(), account.to_owned())).or_default();
            *last = (*last).max(cut);
        }
    }

    /// Rebuild once on first use after restore. Menu cuts and prepared grants
    /// follow the same private term revisions, including scope withdrawals.
    pub fn account_terms_changed_since(&self, origin: &str, account: &str, cut: u64) -> bool {
        let changes = self.term_changes.get_or_init(|| {
            let mut changes = BTreeMap::new();
            for ((venue, owner, _), entry) in &self.account_terms {
                let last = changes.entry((venue.clone(), owner.clone())).or_insert(0_u64);
                for record in &entry.records {
                    *last = (*last).max(match record {
                        Mag::Small { value } => *value,
                        Mag::Wide { .. } => u64::MAX,
                    });
                }
            }
            for ((venue, owner, _), history) in &self.account_lifecycles {
                let last = changes.entry((venue.clone(), owner.clone())).or_default();
                for record in history {
                    *last = (*last).max(record.cut);
                }
            }
            changes
        });
        changes.get(&(origin.to_owned(), account.to_owned())).is_some_and(|last| *last >= cut)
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
        for rec in self.structural_venue_terms_for(origin) {
            if !is_term_active_at(rec, at) {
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
        for rec in self.structural_venue_terms_for(origin) {
            if !is_term_active_at(rec, at) {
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
        let mut active = self.structural_venue_terms_for(origin).filter_map(|rec| {
            if is_term_active_at(rec, at) {
                if let VenueTermRule::CashHistoryStreams(spec) = &rec.rule {
                    return Some(spec);
                }
            }
            None
        });
        let spec = active.next()?;
        active.next().is_none().then_some(spec)
    }





    /// Retire all ephemeral session-scoped market state (full L2 socket books, top-of-book quotes,
    /// and open RFQs) when a new capture process begins (`Record::Began`), because every transport
    /// socket from the prior process is dead until fresh post-restart snapshots arrive. Permanent
    /// world and account state (listings, governing documents, venue terms, accounts, postings,
    /// positions, reserves, determinations, and settlements) is strictly preserved.
    /// A run began or stopped: what the ledger held of the session goes. The market's half is
    /// [`crate::market::Market::retire_all`]; [`crate::Folded`] applies both.
    pub(crate) fn retire_session(&mut self, cut: u64) {
        self.retire_coverage();
        self.depth_events.funding(cut);
        self.bindings = Default::default();
        self.funding_index.clear();
        self.rfqs.clear();
        self.rfq_deadlines.entries.clear();
        self.rfq_deadlines.ready = true;
        // The previous ledger step can precede a run of market-only receipts.
        self.session_start = cut;
        self.decision_receipt = None;
        self.account_terms
            .retain(|(_, _, (scope, _)), _| scope != b"capital_environment");
        self.order_addresses.clear();
        self.keeper_reports = keeper::Reports::default();
    }

    /// A socket closed or overflowed: the keeper reports it carried end at this cut. The books it
    /// carried are the market's ([`crate::market::Market::retire_stream_books`]).
    pub(crate) fn retire_stream_keeper(&mut self, origin: &str, stream_id: u64, cut: u64) {
        self.depth_events.funding(cut);
        self.bindings = Default::default();
        self.funding_index.clear();
        self.keeper_reports.retire(origin, stream_id, cut);
    }

    /// What the fold knows of `origin` when it applies one of its market events.
    /// [`Self::origin_state`] of every origin whose state is not an unnamed origin's.
    pub fn origin_states(&self) -> BTreeMap<String, crate::market::OriginState> {
        self.origin_epoch
            .keys()
            .chain(self.maintenance_active.keys())
            .map(|origin| (origin.clone(), self.origin_state(origin)))
            .collect()
    }

    pub fn origin_state(&self, origin: &str) -> crate::market::OriginState {
        crate::market::OriginState {
            epoch: self.epoch_of(origin),
            in_maintenance: self.is_in_maintenance(origin),
        }
    }

    /// Return the active declarative [`CapitalEnvironmentSpec`] published for `origin` at `at`
    /// along with its governing [`VenueTermRecord`].
    pub fn capital_environment_term(
        &self,
        origin: &str,
        at: &UtcInstant,
    ) -> Option<(&VenueTermRecord, &CapitalEnvironmentSpec)> {
        let mut active = self.structural_venue_terms_for(origin).filter_map(|rec| {
            if is_term_active_at(rec, at) {
                if let VenueTermRule::CapitalEnvironment(spec) = &rec.rule {
                    return Some((rec, spec));
                }
            }
            None
        });
        let only = active.next()?;
        active.next().is_none().then_some(only)
    }

    /// Return the active declarative [`FeedManifestSpec`] published for `origin` at `at`.
    pub fn feed_manifest(&self, origin: &str, at: &UtcInstant) -> Option<&FeedManifestSpec> {
        for rec in self.structural_venue_terms_for(origin) {
            if !is_term_active_at(rec, at) {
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
        self.shared_book_mirror_binding_inner(origin, listing, None, at)
    }

    /// Same as [`Self::shared_book_mirror_binding`], reusing an already-resolved [`Listing`] so
    /// hot callers never re-resolve parent lineage twice.
    pub fn shared_book_mirror_binding_with_listing(
        &self,
        origin: &str,
        listing: &Listing,
        at: &UtcInstant,
    ) -> Result<
        Option<crate::liquidity::SharedBookMirrorBinding>,
        crate::liquidity::MirrorResolutionError,
    > {
        self.shared_book_mirror_binding_inner(origin, &listing.agreement, Some(listing), at)
    }

    fn shared_book_mirror_binding_inner(
        &self,
        origin: &str,
        listing: &Agreement,
        pre_resolved: Option<&Listing>,
        at: &UtcInstant,
    ) -> Result<
        Option<crate::liquidity::SharedBookMirrorBinding>,
        crate::liquidity::MirrorResolutionError,
    > {
        use crate::liquidity::{MirrorResolutionError, SharedBookMirrorBinding};
        let Ok(code) = std::str::from_utf8(listing.id().code()) else {
            return Ok(None);
        };
        // Fast path: skip `resolved_listing` + `build_term_context` completely when `origin` has
        // no active `SharedBookMirror` term matching `code`'s suffix (true for Kalshi, PMUS,
        // Coinbase, and every non-mirror ticker on IBKR).
        let has_candidate = self.structural_venue_terms_for(origin).any(|record| {
            is_term_active_at(record, at)
                && matches!(
                    &record.rule,
                    VenueTermRule::SharedBookMirror(rule)
                        if mirror_code(code, &rule.mirror_suffix, &rule.canonical_suffix).is_some()
                )
        });
        if !has_candidate {
            return Ok(None);
        }
        let owned_listing = match pre_resolved {
            Some(_) => None,
            None => self
                .listings
                .get(&scoped_key(listing.id()))
                .map(|raw| self.resolved_listing(raw)),
        };
        let resolved_listing = match pre_resolved {
            Some(l) => Some(l),
            None => owned_listing.as_ref(),
        };
        let ctx = build_term_context(code, resolved_listing, &[]);
        let mut score: Option<usize> = None;
        let mut matches: Vec<(&VenueTermRecord, String)> = Vec::new();
        for record in self.structural_venue_terms_for(origin) {
            if !is_term_active_at(record, at) {
                continue;
            }
            let VenueTermRule::SharedBookMirror(rule) = &record.rule else {
                continue;
            };
            let Some(canonical) = mirror_code(code, &rule.mirror_suffix, &rule.canonical_suffix) else {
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
        for rec in self.structural_venue_terms_for(origin) {
            if !is_term_active_at(rec, at) {
                continue;
            }
            if let VenueTermRule::OrderEndpoints(cfg) = &rec.rule {
                for rule in &cfg.endpoints {
                    if rule.method == method && endpoint_rule_matches(rule, target, cfg.transport) {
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
        for rec in self.structural_venue_terms_for(origin) {
            if !is_term_active_at(rec, at) {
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

    fn resolve_rate(
        &self,
        origin: &str,
        account: &str,
        listing: &Agreement,
        source: &RateSource,
        find_scalar: impl Fn(&[u8]) -> Option<Q>,
    ) -> Result<Q, &'static str> {
        let parameter = |name: &str| find_scalar(name.as_bytes()).ok_or("missing_listing_terms");
        let private = |scope: &[u8], key: &[u8]| {
            if account.is_empty() {
                return Err("missing_account_fee_tier");
            }
            let scope = Agreement::of(Scoped::of(b"account", scope));
            self.account_term_scalar(origin, account, &scope, key).ok_or("missing_account_fee_tier")
        };
        match source {
            RateSource::Const(q) => Ok(q.clone()),
            RateSource::ListingParam(name) => parameter(name),
            RateSource::ListingParamScaled { param, factor } => Ok(parameter(param)?.mul(factor)),
            RateSource::AccountParam(name) => private(b"terms", name.as_bytes()),
            RateSource::AccountListingParam { scope, param } => {
                let mut key = param.as_bytes().to_vec();
                key.push(b'.');
                key.extend_from_slice(listing.id().code());
                private(scope.as_bytes(), &key)
            }
        }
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
            return Err("missing_venue_terms: no contract spec applies to the listing");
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

        for rec in self.structural_venue_terms_for(origin) {
            if !is_term_active_at(rec, at) {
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
                | VenueTermRule::CapitalEnvironment(_)
                | VenueTermRule::TransferEndpoint(_)
                | VenueTermRule::ConversionEndpoint(_)
                | VenueTermRule::RestingReward(_) => {}
            }
        }

        if fold_tied || bal_tied || lf_tied || pt_tied {
            return Err("ambiguous_venue_terms");
        }

        let Some((_, f_id, fold_spec)) = order_fold else {
            return Err("missing_venue_terms: no order fee fold applies to the listing");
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
                    .ok_or("missing_venue_terms: no balance precision applies and the contract states no quote increment")?;
                find_scalar(field.as_bytes())
                    .and_then(to_pos_q)
                    .ok_or("invalid_listing_quote_increment")?
            }
        };
        // A post-only wire never pays the taker formula or its rebate.
        let mut fee_term_roles = BTreeMap::new();
        let taker_formula = taker_formula.filter(|_| !taker_tied).map(|(_, id, formula)| {
            fee_term_roles.insert(id.clone(), TermRole::Taker);
            term_ids_used.push(id);
            formula
        });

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
        // A binary is funded and paid by its complement at its full payout, so its orders never
        // wait on its program: the measured award a term may declare for it is the reader's and
        // the forecaster's, bound where they compile it. Every other award funds the order here.
        let measured = if c_spec.is_binary {
            None
        } else {
            if c_spec.measured.is_some() || c_spec.exchange.is_some() {
                self.check_contract_listing(listing)?;
            }
            c_spec.award(listing)?
        };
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

        let resolve_rate = |src: &RateSource| {
            self.resolve_rate(origin, account, &listing.agreement, src, find_scalar)
        };

        let active_rebate = match taker_rebate.filter(|_| !rebate_tied) {
            Some((_, r_id, spec)) => {
                fee_term_roles.insert(r_id.clone(), TermRole::Taker);
                term_ids_used.push(r_id);
                Some(spec)
            }
            None => None,
        };
        let taker = if taker_tied || rebate_tied {
            Err("ambiguous_venue_terms")
        } else if let Some(formula) = taker_formula {
            instantiate_fee_schedule(
                &formula,
                &fold_spec,
                &balance_grid,
                active_rebate.as_ref(),
                &resolve_rate,
            )
        } else {
            Err("missing_venue_terms: no taker fee formula applies to the listing")
        };
        let (taker_fee, taker_rate, taker_trade_rounding, flat_ticket_fee) = match taker {
            Ok(fee) => (Ok(fee.schedule), fee.rate, fee.trade_rounding, fee.order_slack),
            Err(reason) => (Err(reason), Q::zero(), None, Q::zero()),
        };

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
        let existing_enc = self.encumbrance(origin, account, &asset_key);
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
/// it is the fee of is recorded, under that order, stating the same fee. A venue that reports a
/// fill's fee apart from the fill (IBKR's CommissionAndFeesReport, linked by `SeparateCommission`)
/// states it once, in that posting, and the fill's own fee field states nothing of it. A fill not
/// yet recorded leaves it pending; two statements that disagree are a conflict.
fn stated_order_fee(ledger: &AccountLedger, inputs: &OrderFeeInputs, amount: &Q) -> Verdict<Q> {
    let Some(fill) = ledger.fills.get(&inputs.record_id) else {
        return Verdict::Rejected {
            reason: RejectReason::IncompleteHistory,
        };
    };
    let reported_apart = ledger
        .separate_commissions
        .get(&inputs.record_id)
        .is_some_and(|posting| *posting == inputs.posting_id);
    if fill.order_id != inputs.order_id || (!reported_apart && fill.fee.neg() != *amount) {
        return Verdict::Rejected {
            reason: RejectReason::AccountConflict,
        };
    }
    Verdict::Established {
        checked: amount.clone(),
    }
}

#[cfg(test)]
mod tests {
    use exact::schema::{BookExtent, BookLevel};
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
            let mut view = crate::Folded::default();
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
                // Checked here, and kept by its digest: the bytes come back through the blob read.
                assert!(document.is_stored(), "a checked body the blob store holds is kept by its digest");
                let from_store = |_: &[u8; 32]| -> Result<Vec<u8>, String> { Ok(bytes.to_vec()) };
                assert_eq!(document.bytes(Some(&from_store)).expect("read through the blob store").as_ref(), bytes.as_slice());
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

    // These existing reserve controls do not supply term evidence. Keep their exact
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
    fn a_word_names_acting_origins_and_reserves_survive_wire_uncertainty_and_terminal_fills() {
        let mut view = crate::Folded::default();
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
        let mut view = crate::Folded::default();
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
        // Late preliminary cannot overwrite final, though the listing has retired by then.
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
                listing: m.clone(),
                probabilities: vec![Q::one()],
            },
        );
        assert!(view.forecasts().is_empty());
        // The settled listing retired at the first receipt after the one that ended it, and its
        // determination stayed.
        assert!(view.is_retired(&m) && view.listing(&m).is_none());
        assert!(view.payout_fix(&m).is_some_and(|fix| fix.value == Q::one() && !fix.preliminary));
    }

    #[test]
    fn the_latest_word_names_the_acting_origins_and_cancel_relief_survives_a_shortfall() {
        let mut view = crate::Folded::default();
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
    fn native_working_order_dominates_transport_refusals_in_either_order() {
        for refusal in [DispatchOutcome::PreSendRefused, DispatchOutcome::VenueRejected] {
            for refused_first in [false, true] {
                let mut fold = crate::Folded::default();
                let key = ("venue".to_owned(), "account".to_owned(), "client".to_owned());
                let submitted = Event::OrderSubmitted {
                    origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
                    asset: usd(), worst_debit: Q::one(), worst_loss: Q::one(),
                    listing: Some(mkt("open")), order_intent: Some(OrderIntent::BuyLong),
                    body_sha256: None, body_bytes: 0, governing_term_sources: Vec::new(),
                };
                let working = Event::OrderState {
                    origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
                    asset: usd(), listing: mkt("open"), order_id: "native".into(),
                    side: Side::Buy, intent: OrderIntent::BuyLong, limit: Q::one(), qty: Q::one(),
                    filled: Some(Q::zero()), terminal: false, status: "working".into(),
                };
                let rejected = Event::OrderDispatched {
                    origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
                    outcome: refusal,
                };
                fold.apply(1, stamp(1), &submitted);
                let (first, second) = if refused_first {
                    (&rejected, &working)
                } else {
                    (&working, &rejected)
                };
                fold.apply(2, stamp(2), first);
                fold.apply(3, stamp(3), second);
                fold.apply(4, stamp(4), &rejected);
                assert!(fold.open_reserves()[&key].worst_debit == Q::one());
            }
        }
    }

    #[test]
    fn admission_checks_every_price_extreme_and_only_distinct_executions() {
        use crate::encoding::{decode_all, Encoded};
        for intent in [OrderIntent::BuyLong, OrderIntent::SellLong] {
            let mut fold = crate::Folded::default();
            let key = ("venue".to_owned(), "account".to_owned(), "client".to_owned());
            let listing = mkt("open");
            let side = intent.yes_side();
            fold.apply(1, stamp(1), &Event::OrderSubmitted {
                origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
                asset: usd(), worst_debit: Q::from_u64(6), worst_loss: Q::from_u64(6),
                listing: Some(listing.clone()), order_intent: Some(intent),
                body_sha256: Some(crate::source::sha256_digest(b"order")), body_bytes: 5,
                governing_term_sources: Vec::new(),
            });
            fold.record_order_limit(key.clone(), 1, Q::from_u64(3), Q::from_u64(2)).unwrap();
            fold.apply(2, stamp(2), &Event::OrderState {
                origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
                asset: usd(), listing: listing.clone(), order_id: "native".into(), side, intent,
                limit: Q::from_u64(2), qty: Q::from_u64(3), filled: Some(Q::one()),
                terminal: false, status: "working".into(),
            });
            let execution = |id: &str, price, qty| Event::Fill {
                origin: key.0.clone(), account: key.1.clone(), asset: usd(),
                listing: listing.clone(), order_id: "native".into(), trade_id: id.into(),
                side, intent, price: Q::from_u64(price), qty: Q::from_u64(qty), fee: Q::zero(),
            };
            let good = if side == Side::Buy { 1 } else { 3 };
            let bad = if side == Side::Buy { 3 } else { 1 };
            fold.apply(3, stamp(3), &execution("z", good, 1));
            fold.apply(4, stamp(4), &execution("z", good, 1));
            fold.apply(5, stamp(5), &execution("a", 2, 1));
            assert!(fold.check_account_fills(&key.0, &key.1).is_ok());
            let mut bytes = Vec::new();
            fold.encode(&mut bytes);
            for (price, qty, expected) in [
                (2, 1, Ok(())),
                (bad, 1, Err("fill outside its order".to_owned())),
                (good, 2, Err("fills exceed submitted quantity".to_owned())),
            ] {
                let mut resumed: crate::Folded = decode_all(&bytes).unwrap();
                assert_eq!(resumed.check_account_fills(&key.0, &key.1), Ok(()));
                resumed.apply(6, stamp(6), &execution("next", price, qty));
                assert_eq!(resumed.check_account_fills(&key.0, &key.1), expected);
            }
        }
    }

    #[test]
    fn native_order_totals_and_ambiguous_names_survive_restore() {
        use crate::encoding::{decode_all, Encoded};
        let mut fold = crate::Folded::default();
        let order = |id: &str| Event::OrderState {
            origin: "venue".into(), account: "account".into(), client_order_id: "same".into(),
            asset: usd(), listing: mkt("open"), order_id: id.into(),
            side: Side::Buy, intent: OrderIntent::BuyLong, limit: Q::one(), qty: Q::from_u64(3),
            filled: Some(Q::from_u64(3)), terminal: true, status: "filled".into(),
        };
        let fill = |id: &str, trade: &str, qty| Event::Fill {
            origin: "venue".into(), account: "account".into(), asset: usd(),
            listing: mkt("open"), order_id: id.into(), trade_id: trade.into(),
            side: Side::Buy, intent: OrderIntent::BuyLong, price: Q::one(),
            qty: Q::from_u64(qty), fee: Q::zero(),
        };
        fold.apply(1, stamp(1), &order("a"));
        fold.apply(2, stamp(2), &fill("a", "second", 2));
        assert_eq!(fold.exchange_order_id_for("venue", "account", "same").as_deref(), Some("a"));
        fold.apply(3, stamp(3), &order("b"));
        fold.apply(4, stamp(4), &fill("b", "other", 3));
        fold.apply(5, stamp(5), &fill("a", "second", 2));
        let mut bytes = Vec::new();
        fold.encode(&mut bytes);
        let mut resumed: crate::Folded = decode_all(&bytes).unwrap();
        for state in [&mut fold, &mut resumed] {
            assert!(state.exchange_order_id_for("venue", "account", "same").is_none());
            let verdict = state.account("venue", "account", &usd()).unwrap().check_order_cumulative("a");
            assert!(matches!(verdict, Some(Cumulative::Differs { summed, fills: 1, .. }) if summed == Q::from_u64(2)));
            state.apply(6, stamp(6), &fill("a", "first", 1));
            let ledger = state.account("venue", "account", &usd()).unwrap();
            for id in ["a", "b"] {
                let quantities: Vec<_> = ledger.order_fills(id).map(|f| f.qty.clone()).collect();
                let dense = cumulative(&Opt::Some { value: Q::from_u64(3) }, true, &quantities);
                assert!(ledger.check_order_cumulative(id) == Some(dense));
            }
        }
    }

    #[test]
    fn kalshi_terminal_before_fills_keeps_the_reserve() {
        let mut view = crate::Folded::default();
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
                listing: Some(mkt("KX-LATE")),
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        let key = ("kalshi".to_owned(), "a".to_owned(), "cid-late-fill".to_owned());
        let target = (key.0.clone(), key.1.clone(), Some(scoped_key(mkt("KX-LATE").id())));
        assert!(view.view.close_index()[&target].contains(&key));
        let mut cursor = ReserveCursor::default();
        let live = || std::iter::once((&key, 10));
        assert!(cursor.closed(&view.view, live()).is_empty());
        let mut fork = view.clone();
        fork.view.remove_reserve(&key);
        let untouched = || live().inspect(|_| panic!("unchanged custody rescanned the cache"));
        assert!(cursor.closed(&view.view, untouched()).is_empty());
        // Corrected evidence can reinstate a reservation before the next
        // admission. The final state decides and the watch must be renewed.
        let saved = view.view.remove_reserve(&key).expect("submitted reserve");
        assert!(!view.view.close_index().contains_key(&target));
        view.view.put_reserve(key.clone(), saved);
        assert!(view.view.close_index()[&target].contains(&key));
        assert!(!fork.view.close_index().contains_key(&target));
        assert!(cursor.closed(&view.view, untouched()).is_empty());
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
        assert_eq!(cursor.closed(&view.view, untouched()), vec![key.clone()]);
        assert!(cursor.closed(&view.view, untouched()).is_empty());
        assert_eq!(cursor.closed(&fork.view, live()), vec![key.clone()]);
        assert_eq!(cursor.closed(&view.view, live()), vec![key.clone()]);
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
        let reserve = view.open_reserves().get(&key).expect("reserve still held");
        assert!(reserve.worst_debit == Q::from_u64(10));
        assert!(reserve.terminal_filled_cut.is_some());
        assert!(view.view.close_index()[&target].contains(&key));
    }

    #[test]
    fn a_prepared_tender_follows_economic_revisions_and_withdrawal() {
        let mut state = crate::Folded::default();
        let tender = |id: &str, action, size| Event::RfqSignal {
            origin: "venue".into(),
            listing: mkt("combo"),
            rfq_id: id.into(),
            action,
            side: None,
            qty: Some(Q::from_u64(size)),
            price: None,
            details: None,
        };
        let bind = |v: &View| {
            let inputs = v.bind_custody(
                "venue", "account", &[mkt("combo"), mkt("component")], Some("offer"),
            );
            CustodyBinding::subscribe(std::iter::once(&inputs))
        };
        state.apply(1, stamp(1), &tender("offer", RfqAction::Created, 2));
        let active = bind(&state.view);
        state.view.prune_custody_bindings();
        state.apply(2, stamp(2), &tender("other", RfqAction::Created, 1));
        state.apply(3, stamp(3), &tender("offer", RfqAction::Created, 2));
        assert!(active.current());
        let snapshot = state.clone();
        state.apply(4, stamp(4), &tender("offer", RfqAction::Created, 3));
        assert!(!active.current());
        assert!(snapshot.view.open_rfqs().len() == 2);
        let changed = bind(&state.view);
        state.apply(5, stamp(5), &Event::SettlementFinalized { listing: mkt("component") });
        assert!(!changed.current());
        let latest = bind(&state.view);
        state.apply(6, stamp(6), &tender("offer", RfqAction::Deleted, 3));
        assert!(!latest.current());
    }

    #[test]
    fn a_folded_invitation_withdraws_competing_funding_but_preserves_dispatch() {
        use crate::encoding::{decode_all, Encoded};
        use std::sync::{Arc, atomic::{AtomicBool, Ordering}};
        let message = include_str!("../../../rows/evidence/fixtures/kalshi/comm_rfq_created.json");
        let field = |name: &str| {
            message.split_once(&format!("\"{name}\": \"")).unwrap().1.split_once('"').unwrap().0
        };
        let origin = field("origin");
        let id = field("id");
        let listing = mkt(field("market_ticker"));
        let size = exact::decimal::read(field("contracts_fp").as_bytes(), exact::decimal::Exponents::None).unwrap();
        let mut fold = crate::Folded::default();
        for account in ["sender", "competitor", "independent"] {
            fold.apply(1, stamp(1), &Event::BalanceAttested {
                origin: origin.into(), account: account.into(), asset: usd(),
                total_cash: Some(size.clone()), available: Some(size.clone()), hold: Some(Q::zero()),
                net_liquidation: None, as_of: None, includes: None, params: Vec::new(),
            });
        }
        fold.apply(2, stamp(2), &Event::RfqSignal {
            origin: origin.into(), listing: listing.clone(), rfq_id: id.into(),
            action: RfqAction::Created, side: None, qty: Some(size.clone()), price: None, details: None,
        });
        let bind = |account, tender| {
            let input = fold.bind_custody(origin, account, std::slice::from_ref(&listing), Some(tender));
            CustodyBinding::subscribe(std::iter::once(&input))
        };
        let sender = bind("sender", id);
        let competitor = bind("competitor", id);
        let other_feed = bind("independent", "different");
        fold.prune_custody_bindings();
        let other = fold.funding_revision(origin, "independent").unwrap();
        let dirty = Arc::new(AtomicBool::new(false));
        let proof = |v: &View, committed| {
            let mut bytes = Vec::new();
            v.encode(&mut bytes);
            let cold: View = decode_all(&bytes).unwrap();
            assert_eq!(v.solicitation_committed(origin, id), committed);
            assert_eq!(cold.solicitation_committed(origin, id), committed);
            assert!(sender.current() && competitor.current() && other_feed.current() && other.current());
            let revision = v.funding_revision(origin, "competitor").unwrap();
            revision.on_invalidate(&dirty);
            revision
        };
        let available = proof(&fold, false);
        let key = (origin.to_owned(), "sender".to_owned(), "quote".to_owned());
        fold.apply(3, stamp(3), &Event::OrderSubmitted {
            origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
            asset: usd(), worst_debit: size.clone(), worst_loss: size.clone(),
            listing: Some(listing), order_intent: None, body_bytes: 0,
            body_sha256: None, governing_term_sources: Vec::new(),
        });
        assert!(available.current());
        fold.record_submission_rights(key.clone(), crate::liquidity::RecordedLiquidityReservation {
            cut: 3, uses: Vec::new(), solicitation: Some(id.into()),
        }, vec![QuoteExercise {
            bid: ratio(3, 10), side: Side::Buy, quantity: size, limit: ratio(3, 10), lot: PosQ::one(),
        }]).unwrap();
        assert!(!available.current() && dirty.swap(false, Ordering::AcqRel));
        let mut prior = proof(&fold, true);
        for (cut, outcome, committed) in [
            (4, DispatchOutcome::PreSendRefused, false),
            (5, DispatchOutcome::WireUncertain, true),
            (6, DispatchOutcome::Accepted, true),
        ] {
            fold.apply(cut, stamp(cut), &Event::OrderDispatched {
                origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(), outcome,
            });
            assert_eq!(prior.current(), cut == 6);
            assert_eq!(dirty.swap(false, Ordering::AcqRel), cut != 6);
            prior = proof(&fold, committed);
        }
    }

    #[test]
    fn quote_execution_requires_both_native_receipts_and_the_submitted_side_bound() {
        for (reply_first, side, size, valid) in [
            (true, Side::Buy, 2, true),
            (false, Side::Sell, 3, true),
            (true, Side::Sell, 4, false),
            (false, Side::Buy, 3, false),
        ] {
            let mut fold = crate::Folded::default();
            let key = ("kalshi".to_owned(), "account".to_owned(), "ours".to_owned());
            let stamp = Stamp { wall_ns: 4, monotonic_ns: 4 };
            let source = |bytes: &[u8]| SourceVersion {
                source: Source::of(Scoped::of(b"receipt", bytes)),
                digest: crate::source::sha256_digest(bytes),
            };
            let request = source(b"quote");
            fold.apply(1, stamp, &Event::OrderSubmitted {
                origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
                asset: usd(), worst_debit: Q::from_u64(3), worst_loss: Q::from_u64(3),
                listing: Some(mkt("combo")), order_intent: None, body_bytes: 5,
                body_sha256: Some(request.digest.clone()), governing_term_sources: Vec::new(),
            });
            let right = |side, size, bid, limit| QuoteExercise {
                bid,
                side, quantity: Q::from_u64(size), limit, lot: exact::num::PosQ::one(),
            };
            assert!(!fold.solicitation_committed(&key.0, "invitation"));
            fold.view.record_submission_rights(key.clone(), crate::liquidity::RecordedLiquidityReservation {
                cut: 1, uses: Vec::new(), solicitation: Some("invitation".into()),
            }, vec![right(Side::Buy, 2, ratio(3, 10), ratio(3, 10)), right(Side::Sell, 3, ratio(4, 10), ratio(6, 10))]).unwrap();
            assert!(fold.solicitation_committed(&key.0, "invitation"));
            assert!(!fold.solicitation_committed("other venue", "invitation"));
            let mut retry = fold.clone();
            for (cut, outcome, held) in [
                (2, DispatchOutcome::PreSendRefused, false),
                (3, DispatchOutcome::WireUncertain, true),
            ] {
                retry.apply(cut, stamp, &Event::OrderDispatched {
                    origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(), outcome,
                });
                assert_eq!(retry.solicitation_committed(&key.0, "invitation"), held);
                let mut bytes = Vec::new();
                crate::encoding::Encoded::encode(&retry.view, &mut bytes);
                let cold: View = crate::encoding::decode_all(&bytes).expect("restore invitation");
                assert_eq!(cold.solicitation_committed(&key.0, "invitation"), held);
            }
            fold.apply(2, stamp, &Event::OrderDispatched {
                origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
                outcome: DispatchOutcome::Accepted,
            });
            let bind = |v: &mut View, cut| v.bind_entry(
                key.clone(), "ticket", request.clone(), source(b"ack"), cut,
            ).unwrap();
            if reply_first { bind(&mut fold.view, 3); }
            let mut accepted = fold.view.clone();
            let details = RfqDetails {
                quote_id: Some("ticket".into()), yes_bid: Some(ratio(3, 10)), no_bid: Some(ratio(4, 10)),
                yes_qty: Some(Q::from_u64(2)), no_qty: Some(Q::from_u64(3)),
                confirmation_deadline: Some(utc_from_wall_ns(10)),
                ..RfqDetails::default()
            };
            let check = |v: &View, account, now| v.accepted_quote(
                &key.0, account, "invitation", "ticket", &utc_from_wall_ns(now),
            ).map(|(row, right)| (row.qty.clone(), right.side));
            accepted.rfq(&key.0, &mkt("combo"), "invitation", RfqAction::QuoteCreated,
                None, Some(&Q::from_u64(2)), None, Some(&details), 4, stamp);
            accepted.rfq(&key.0, &mkt("combo"), "invitation", RfqAction::QuoteAccepted,
                Some(side), None, None, Some(&details), 5, stamp);
            assert!(check(&accepted, &key.1, 9).is_none());
            let taken = if valid { Q::one() } else { Q::from_u64(size) };
            accepted.rfq(&key.0, &mkt("combo"), "invitation", RfqAction::QuoteAccepted,
                Some(side), Some(&taken), None, Some(&details), 6, stamp);
            if !reply_first {
                assert!(check(&accepted, &key.1, 9).is_none());
                bind(&mut accepted, 7);
            }
            assert!(check(&accepted, &key.1, 9) == valid.then_some((Some(taken), side)));
            assert!(check(&accepted, "other", 9).is_none());
            assert!(check(&accepted, &key.1, 10).is_none());
            let mut deleted = fold.view.clone();
            deleted.rfq(&key.0, &mkt("combo"), "invitation", RfqAction::QuoteDeleted,
                None, None, None, Some(&RfqDetails {
                    quote_id: Some("ticket".into()),
                    ..RfqDetails::default()
                }), 4, stamp);
            if !reply_first { bind(&mut deleted, 5); }
            let contact = deleted.quote_contacts().next().unwrap();
            assert_eq!(contact.exercises.len(), 2);
            assert!(contact.fill.is_none());
            // The deletion closes the opportunity but cannot invent a keeper balance.
            assert!(deleted.capital_release(&key).is_none());
            assert!(deleted.open_reserves().contains_key(&key));
            deleted.rfq(&key.0, &mkt("combo"), "invitation", RfqAction::QuoteExecuted,
                Some(side), None, None, Some(&RfqDetails {
                    quote_id: Some("ticket".into()), order_id: Some("late".into()),
                    ..RfqDetails::default()
                }), 6, stamp);
            assert!(deleted.quote_contacts().next().is_none());
            assert!(deleted.open_reserves().contains_key(&key));
            fold.apply(4, stamp, &Event::RfqSignal {
                origin: key.0.clone(), listing: mkt("combo"), rfq_id: "invitation".into(),
                action: RfqAction::QuoteExecuted, side: reply_first.then_some(side), price: None,
                qty: reply_first.then(|| Q::from_u64(size)),
                details: Some(Box::new(RfqDetails {
                    quote_id: Some("ticket".into()), order_id: Some("maker".into()),
                    requester_order_id: Some("requester".into()),
                    yes_bid: Some(ratio(3, 10)), no_bid: Some(ratio(4, 10)),
                    yes_qty: Some(Q::from_u64(size)), no_qty: Some(Q::from_u64(size)),
                    ..RfqDetails::default()
                })),
            });
            if !reply_first {
                assert!(fold.view.client_order_id_for(&key.0, &key.1, "maker").is_none());
                bind(&mut fold.view, 5);
                assert!(fold.view.client_order_id_for(&key.0, &key.1, "maker").is_none());
                fold.apply(6, stamp, &Event::RfqSignal {
                    origin: key.0.clone(), listing: mkt("combo"), rfq_id: "invitation".into(),
                    action: RfqAction::QuoteAccepted, side: Some(side), price: None, qty: Some(Q::from_u64(size)),
                    details: Some(Box::new(RfqDetails {
                        quote_id: Some("ticket".into()),
                        ..RfqDetails::default()
                    })),
                });
                let ticket = fold.view.quote(&key.0, "invitation", "ticket").unwrap();
                assert_eq!(ticket.action, RfqAction::QuoteExecuted);
                assert_eq!(ticket.cut, 4);
            }
            let client = |id| fold.view.client_order_id_for(&key.0, &key.1, id);
            assert!(client("requester").is_none() && client("ticket").is_none());
            assert_eq!(client("maker"), valid.then_some("ours"));
            let live = &fold.view.open_reserves()[&key];
            assert!(live.worst_debit == Q::from_u64(3));
            assert!(live.order_intent.map(OrderIntent::yes_side) == valid.then_some(side));
            if valid {
                assert_eq!(fold.view.quote_client(&key.0, &key.1, "invitation", "ticket"), Some("ours"));
                fold.apply(7, stamp, &Event::RfqSignal {
                    origin: key.0.clone(), listing: mkt("combo"), rfq_id: "invitation".into(),
                    action: RfqAction::QuoteExecuted, side: Some(side), price: None, qty: None,
                    details: Some(Box::new(RfqDetails {
                        quote_id: Some("ticket".into()), order_id: Some("another".into()),
                        ..RfqDetails::default()
                    })),
                });
                assert!(fold.view.quote_client(&key.0, &key.1, "invitation", "ticket").is_none());
                assert!(fold.view.client_order_id_for(&key.0, &key.1, "another").is_none());
            }
        }
    }

    #[test]
    fn count_only_acknowledgement_does_not_overwrite_submitted_terms_or_cover_a_larger_order() {
        let mut state = crate::Folded::default();
        let stamp = Stamp { wall_ns: 1, monotonic_ns: 1 };
        let key = ("kalshi".to_owned(), "a".to_owned(), "short".to_owned());
        let limit = ratio(37, 100);
        state.apply(1, stamp, &Event::OrderSubmitted {
            origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
            asset: usd(), worst_debit: Q::from_u64(2), worst_loss: Q::from_u64(2),
            order_intent: Some(OrderIntent::BuyShort), listing: Some(mkt("KX-PART")),
            body_sha256: Some(crate::source::sha256_digest(b"request")), body_bytes: 7,
            governing_term_sources: Vec::new(),
        });
        state.view.record_order_limit(key.clone(), 1, Q::from_u64(2), limit.clone()).expect("limit");
        state.apply(2, stamp, &Event::OrderDispatched {
            origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
            outcome: DispatchOutcome::Accepted,
        });
        let ack = |count| Event::OrderState {
            origin: key.0.clone(), account: key.1.clone(), client_order_id: key.2.clone(),
            asset: usd(), listing: mkt(""), order_id: "ex-1".to_owned(),
            side: Side::Buy, intent: OrderIntent::BuyLong, limit: ratio(45, 100),
            qty: Q::from_u64(count), filled: Some(Q::one()), terminal: false,
            status: "resting".to_owned(),
        };
        assert_eq!(state.view.unreserved_orders().count(), 0);
        state.apply(3, stamp, &ack(2));
        let ledger = state.view.account(&key.0, &key.1, &usd()).expect("ledger");
        let order = &ledger.orders["ex-1"];
        assert!(order.listing == mkt("KX-PART") && order.intent == OrderIntent::BuyShort);
        assert!(order.side == Side::Sell && order.limit == limit);
        assert!(state.view.orders_without_reserve(ledger).next().is_none());
        assert_eq!(state.view.unreserved_orders().count(), 0);
        state.apply(4, stamp, &ack(5));
        let ledger = state.view.account(&key.0, &key.1, &usd()).expect("ledger");
        assert_eq!(state.view.orders_without_reserve(ledger).count(), 1);
        let mut bytes = Vec::new();
        crate::encoding::Encoded::encode(&state.view, &mut bytes);
        let restored: View = crate::encoding::decode_all(&bytes).expect("restore amended order");
        for view in [&state.view, &restored] {
            let ids: Vec<_> = view.unreserved_orders().map(|(_, row)| row.order_id.as_str()).collect();
            assert_eq!(ids, ["ex-1"]);
        }
        let mut closed = ack(5);
        if let Event::OrderState { terminal, .. } = &mut closed {
            *terminal = true;
        }
        state.apply(5, stamp, &closed);
        assert_eq!(state.view.unreserved_orders().count(), 0);
    }

    #[test]
    fn non_terminal_partial_fill_never_releases_buying_power_reserve_on_balance_read() {
        let mut view = crate::Folded::default();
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
        let mut view = crate::Folded::default();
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
        assert!(view.market.book("kalshi", &m).is_some());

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
        assert_eq!(view.market.stream_ticks_of(&cfb_qty).len(), 1);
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
        assert!(view.market.book("kalshi", &m).is_some());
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
        let mut view = crate::Folded::default();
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
        assert_eq!(view.market.socket_count(), 5);
        assert!(view.market.book("kalshi", &target).is_some());
        assert!(view.market.top("kalshi", &target).is_some());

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
        assert!(view.market.book("kalshi", &target).is_some());
        assert!(view.market.top("kalshi", &target).is_some());
        assert_eq!(view.market.socket_count(), 5);
        // Each feed that carried the listing stops carrying it: every stream endpoint (`0`,
        // `42`, `u64::MAX`) and the top quote go, the sibling and the other origin stay.
        for sid in [0u64, 42u64, u64::MAX] {
            view.market.retire_subscription("kalshi", sid, &target, BookExtent::Full, 0);
        }
        view.market.retire_subscription("kalshi", 7, &target, BookExtent::Top, 0);
        assert!(view.market.book("kalshi", &target).is_none());
        assert!(view.market.top("kalshi", &target).is_none());
        assert_eq!(view.market.socket_count(), 2);
        assert!(view.market.book("kalshi", &sibling).is_some());
        assert!(view.market.book("polymarket-us", &target).is_some());
        assert!(view.market.top("polymarket-us", &target).is_some());
    }

    #[test]
    fn account_listing_rates_follow_only_the_named_private_market() {
        // Authenticated fee_tiers, 2026-12-15 07:51:54Z.
        let origin = "kalshi-margin";
        let btc = Agreement::of(Scoped::of(b"kalshi-margin market", b"KXBTCPERP"));
        let eth = Agreement::of(Scoped::of(b"kalshi-margin market", b"KXETHPERP"));
        let mut fold = crate::Folded::default();
        let rate = RateSource::AccountListingParam {
            scope: "fee_tiers".into(), param: "maker_rate".into(),
        };
        let statement = |params| Event::AccountTerms {
            origin: origin.into(), account: "primary".into(), scope: Agreement::of(Scoped::of(b"account", b"fee_tiers")),
            replace_scope: true, params,
        };
        let tier = statement(vec![Param {
            quantity: Quantity::of(Scoped::of(b"term", b"maker_rate.KXBTCPERP")),
            value: ParamValue::Scalar { value: ratio(2, 10000) },
        }]);
        fold.apply(1, stamp(1), &tier);
        let binding = fold.view.bind_custody(origin, "primary", std::slice::from_ref(&btc), None);
        let grant = CustodyBinding::subscribe(std::iter::once(&binding));
        assert!(fold.view.account_terms_changed_since(origin, "primary", 1));
        fold.apply(2, stamp(2), &tier);
        assert!(grant.current());
        assert!(!fold.view.account_terms_changed_since(origin, "primary", 2));
        assert!(fold.view.resolve_rate(origin, "primary", &btc, &rate, |_| None) == Ok(ratio(2, 10000)));
        assert!(fold.view.resolve_rate(origin, "other", &btc, &rate, |_| None).is_err());
        assert!(fold.view.resolve_rate(origin, "primary", &eth, &rate, |_| None).is_err());
        assert!(fold.view.resolve_rate(origin, "primary", &btc,
            &RateSource::AccountParam("maker_rate".into()), |_| None).is_err());
        fold.apply(3, stamp(3), &statement(Vec::new()));
        assert!(!grant.current());
        assert!(fold.view.account_terms_changed_since(origin, "primary", 3));
        assert!(!fold.view.account_terms_changed_since(origin, "other", 3));
        assert!(!fold.view.account_terms_changed_since(origin, "primary", 4));
        assert!(fold.view.resolve_rate(origin, "primary", &btc, &rate, |_| None).is_err());
    }

    #[test]
    fn account_terms_and_account_lifecycle_never_leak_into_public_agreements_or_listings() {
        let mut view = crate::Folded::default();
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
        assert!(!view.account_terms_changed_since("kalshi", "acct-a", 4));
        let binding = view.bind_custody("kalshi", "acct-a", &[], None);
        let grant = CustodyBinding::subscribe(std::iter::once(&binding));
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

        assert!(!grant.current());
        let mut bytes = Vec::new();
        crate::encoding::Encoded::encode(&view.view, &mut bytes);
        let restored: View = crate::encoding::decode_all(&bytes).expect("restore private terms");
        for ledger in [&view.view, &restored] {
            assert!(ledger.account_terms_changed_since("kalshi", "acct-a", 4));
            assert!(!ledger.account_terms_changed_since("kalshi", "acct-a", 5));
            assert!(!ledger.account_terms_changed_since("kalshi", "acct-b", 0));
        }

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

        // Folded open reserves on shard 2 deduct from shard 2's gross balance; a reserve on shard 0
        // does not reduce shard 2; a reserve with no listing fails closed on every shard.
        let shard0_listing = mkt("KXEV-SHARD-0");
        view.apply(
            20,
            stamp(20),
            &Event::ListingDeclared {
                listing: shard0_listing.clone(),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"rulebook")),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"exchange_index")),
                    value: ParamValue::Scalar { value: Q::zero() },
                }],
                legs: Vec::new(),
            },
        );
        view.apply(
            21,
            stamp(21),
            &Event::OrderSubmitted {
                client_order_id: "s2-rest".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct-a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(6),
                worst_loss: Q::from_u64(6),
                order_intent: Some(OrderIntent::BuyLong),
                listing: Some(market_ag.clone()),
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        assert!(view.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(4)));
        assert!(!view.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(5)));

        view.apply(
            22,
            stamp(22),
            &Event::OrderSubmitted {
                client_order_id: "s0-rest".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct-a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(8),
                worst_loss: Q::from_u64(8),
                order_intent: Some(OrderIntent::BuyLong),
                listing: Some(shard0_listing),
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        assert!(view.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(4)));

        view.apply(
            23,
            stamp(23),
            &Event::OrderSubmitted {
                client_order_id: "unknown-shard".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct-a".to_owned(),
                asset: usd(),
                worst_debit: Q::from_u64(2),
                worst_loss: Q::from_u64(2),
                order_intent: Some(OrderIntent::BuyLong),
                listing: None,
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        assert!(view.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(2)));
        assert!(!view.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(3)));
        for (cut, outcome, available) in [
            (24, DispatchOutcome::PreSendRefused, 4),
            (25, DispatchOutcome::WireUncertain, 2),
        ] {
            view.apply(cut, stamp(cut), &Event::OrderDispatched {
                origin: "kalshi".into(), account: "acct-a".into(),
                client_order_id: "unknown-shard".into(), outcome,
            });
            let cold = {
                use crate::encoding::{decode_all, Encoded};
                let mut bytes = Vec::new();
                view.view.encode(&mut bytes);
                decode_all::<View>(&bytes).expect("restore shard exposure")
            };
            for ledger in [&view.view, &cold] {
                assert!(ledger.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(available)));
                assert!(!ledger.check_shard_funded("kalshi", "acct-a", "KXEV-PRIV-1", &Q::from_u64(available + 1)));
            }
        }
    }

    #[test]
    fn settlement_claim_separates_buy_short_from_sell_long_and_rejects_standalone_fabrication() {
        let mut view = crate::Folded::default();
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
        let mut view = crate::Folded::default();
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
    fn stored_account_evidence_verifies_digest_without_retaining_raw_bytes_and_rfqs_evict_at_expiry() {
        let mut view = crate::Folded::default();
        let src = Source::of(Scoped::of(b"history-response", b"coinbase/acct/rest/accounts/001"));
        let payload = vec![b'x'; 4096];
        let doc = crate::source::RetainedSourceDocument::from_bytes(src.clone(), payload.clone());
        let ver = doc.version().clone();
        view.apply(1, stamp(10), &doc.into_stored_account_event("coinbase", "acct"));
        let retained = view.retained_account_evidence(&ver).expect("verified stored account evidence");
        assert!(retained.is_stored());
        assert!(view.has_retained_source(&ver));
        let encoded_bytes = view
            .view
            .encoded_sizes()
            .into_iter()
            .find(|(name, _)| *name == "account_evidence_lineages")
            .expect("size")
            .1;
        assert!(encoded_bytes < 512, "stored account evidence must not keep raw 4KiB body: {encoded_bytes}");

        // Adversarial control: mismatched digest on stored AccountSourceServed must not become retained evidence.
        let forged_src = Source::of(Scoped::of(b"history-response", b"coinbase/acct/rest/accounts/forged"));
        let forged_digest = crate::source::sha256_digest(b"different");
        let forged_ver = SourceVersion { source: forged_src.clone(), digest: forged_digest.clone() };
        view.apply(
            2,
            stamp(20),
            &Event::AccountSourceServed {
                origin: "coinbase".to_owned(),
                account: "acct".to_owned(),
                source: forged_src,
                digest: forged_digest,
                body: Some(payload),
                body_len: Some(4096),
                body_stored: true,
            },
        );
        assert!(!view.has_retained_source(&forged_ver));

        // Open RFQs evict deterministically at explicit deadline and after the open horizon,
        // refresh their horizon on same-terms restatement without moving `stamp`, and rebuild
        // their expiry index cleanly across checkpoint round-trip.
        let explicit_deadline = crate::terms::utc_from_wall_ns(1_000_000_000);
        let mk_rfq = |id: &str, deadline: Option<exact::instant::UtcInstant>| Event::RfqSignal {
            origin: "kalshi".to_owned(),
            listing: Agreement::of(Scoped::of(b"kalshi market", b"KX-TEST")),
            rfq_id: id.to_owned(),
            action: RfqAction::Created,
            side: None,
            qty: Some(Q::from_u64(5)),
            price: None,
            details: deadline.map(|d| Box::new(RfqDetails { execution_deadline: Some(d), ..RfqDetails::default() })),
        };
        let t0: u64 = 100_000_000;
        view.apply(3, stamp(t0), &mk_rfq("with-deadline", Some(explicit_deadline)));
        view.apply(4, stamp(t0), &mk_rfq("horizon-only", None));
        assert_eq!(view.open_rfqs().len(), 2);

        // Restate horizon-only at t0 + 200s: keeps original `stamp` while extending expiry to t0 + 500s.
        let t_restate = t0 + 200_000_000_000;
        view.apply(5, stamp(t_restate), &mk_rfq("horizon-only", None));
        // Explicit deadline (1s) has passed by t_restate; horizon-only survives with original stamp.
        assert!(!view.open_rfqs().contains_key(&("kalshi".to_owned(), "with-deadline".to_owned())));
        let kept = view.open_rfqs().get(&("kalshi".to_owned(), "horizon-only".to_owned())).expect("restated");
        assert_eq!(kept.stamp, stamp(t0));
        assert_eq!(kept.last_seen_wall_ns, t_restate);

        // Round-trip through checkpoint encoding and confirm lazy expiry index still evicts at t_restate + 300s.
        let mut encoded = Vec::new();
        crate::encoding::Encoded::encode(&view.view, &mut encoded);
        let mut restored: crate::View = crate::encoding::decode_all(&encoded).expect("decode view");
        restored.advance(6, stamp(t_restate + 299_000_000_000));
        assert_eq!(restored.open_rfqs().len(), 1);
        restored.advance(7, stamp(t_restate + 300_000_000_000));
        assert!(restored.open_rfqs().is_empty());
    }

    #[test]
    fn scheduled_trading_close_distinguishes_declared_conflicting_absent_and_window_end() {
        let mut view = crate::Folded::default();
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
        let mut view = crate::Folded::default();
        let mut seq = 0u64;
        let mut apply = |view: &mut crate::Folded, event: Event| {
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

        // A fee reaches its agreement and an alias by native code, once
        // even when both coincide. Rebuild from the encoded law on restore.
        let mut indexed = crate::Folded::default();
        let declare = |listing| Event::ListingDeclared {
            listing,
            constituting_source: Source::of(Scoped::of(b"kalshi", b"catalog")),
            params: Vec::new(),
            legs: Vec::new(),
        };
        indexed.apply(1, stamp(1), &declare(listing.clone()));
        indexed.apply(2, stamp(2), &Event::WordStated { acting: vec!["kalshi".into()] });
        indexed.apply(3, stamp(3), &Event::BalanceAttested {
            origin: "kalshi".into(), account: "a".into(), asset: usd(),
            total_cash: Some(Q::from_u64(10)), available: Some(Q::from_u64(10)),
            hold: Some(Q::zero()), net_liquidation: None,
            as_of: Some(crate::terms::utc_from_wall_ns(1_796_999_999_000_000_000)),
            includes: None, params: Vec::new(),
        });
        indexed.apply(4, stamp(4), &fill("a", "o1", "t1", fee.clone()));
        let mut booked = posting("a", "t1", fee.neg());
        if let Event::CashPosting { effective_at, .. } = &mut booked {
            *effective_at = Some(crate::terms::utc_from_wall_ns(1_797_000_000_000_000_000));
        }
        indexed.apply(5, stamp(5), &booked);
        indexed.apply(6, stamp(6), &inputs("a", "o1", "t1"));
        let mut bytes = Vec::new();
        crate::encoding::Encoded::encode(&indexed, &mut bytes);
        let restored: crate::Folded = crate::encoding::decode_all(&bytes).expect("restore fee");
        for mut fold in [indexed, restored] {
            let pool = ("kalshi".to_owned(), "a".to_owned(), scoped_key(usd().id()));
            let _ = fold.check_funded("kalshi", "a", &usd(), &Q::zero());
            assert!(fold.view.has_basis(&pool));
            fold.apply(7, stamp(7), &declare(mkt("unrelated")));
            assert!(fold.view.has_basis(&pool));
            fold.apply(7, stamp(7), &declare(listing.clone()));
            assert!(!fold.view.has_basis(&pool));
            let readers = fold.view.cash_readers.get().expect("catalog readers");
            let key = scoped_key(listing.id());
            let other = scoped_key(mkt("unrelated").id());
            assert_eq!(readers.matching(&key, Some(&key.1)).len(), 1);
            assert_eq!(readers.matching(&key, None).len(), 1);
            assert_eq!(readers.matching(&other, Some(&key.1)).len(), 1);
            assert!(readers.matching(&other, None).is_empty());
            // An unplaced booking removes the opening and its posting dependencies.
            fold.apply(8, stamp(8), &posting("a", "unplaced", fee.neg()));
            fold.apply(9, stamp(9), &declare(listing.clone()));
            let readers = fold.view.cash_readers.get().expect("catalog readers");
            assert!(readers.matching(&key, Some(&key.1)).is_empty());
        }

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
        let mut view = crate::Folded::default();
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

    #[test]
    fn structural_predicates_match_the_complete_context_and_restatements() {
        use crate::terms::{TermCondition, TermScope};
        let scope = |name: &str, value: &str| TermScope {
            role: None,
            when: vec![TermCondition { term: name.into(), values: vec![value.into()] }],
        };
        let mut view = crate::Folded::default();
        let spec = ContractSpecRule {
            is_binary: true,
            full_payout: Some(Q::one()),
            settlement_currency: Some(usd()),
            trading_close: vec![(scope("condition", "true"), "closes".into())],
            answer_side: vec![(scope("answer", "buy"), "yes".into()), (scope("absent", "false"), "no".into())],
            contract_size: None,
            short_unbounded: false,
            admits_sell: true,
            measured: None,
            exchange: None,
        };
        let mut term = VenueTermRecord {
            id: "contract".into(), origin: "kalshi".into(),
            effective_from: None, effective_until: None, provenance: Vec::new(), why: String::new(),
            scope: scope("listing_code", "native"),
            rule: VenueTermRule::ContractSpec(spec.clone()),
        };
        let symbol = |name: &str, value: &str| Param {
            quantity: Quantity::of(Scoped::of(b"term", name.as_bytes())),
            value: ParamValue::Quantity { quantity: Quantity::of(Scoped::of(b"symbol", value.as_bytes())) },
        };
        let listing = Listing {
            agreement: Agreement::of(Scoped::of(b"kalshi market", b"alias")),
            constituting_source: Source::of(Scoped::of(b"source", b"rules")),
            params: vec![
                symbol("listing_code", "native"), symbol("answer", "sell"),
                symbol("unrelated", "yes"), symbol("answer", "buy"),
                Param { quantity: Quantity::of(Scoped::of(b"term", b"condition")), value: ParamValue::Flag { value: true } },
            ],
            legs: Vec::new(), records: Vec::new(), obligations: Vec::new(),
        };
        let full = build_term_context("alias", Some(&listing), &[]);
        for (seq, name) in [(1, "listing_code"), (2, "unrelated")] {
            term.scope = scope(name, &full[name]);
            view.apply(seq, stamp(seq), &Event::VenueTermDeclared(term.clone()));
            let projected = view.structural_context(&listing);
            assert_eq!(projected.len(), 3);
            for check in std::iter::once(&term.scope)
                .chain(spec.answer_side.iter().chain(&spec.trading_close).map(|(condition, _)| condition))
            {
                assert_eq!(scope_specificity(check, None, &full), scope_specificity(check, None, &projected));
            }
            assert!(view.public_spec(&listing).expect("unambiguous contract").is_some());
        }
    }

    #[test]
    fn structural_venue_terms_index_excludes_resting_rewards_and_tracks_restatements() {
        use crate::terms::{RateQuotaSpec, RestingRewardSpec, TermScope};

        let mut view = crate::Folded::default();
        let reward_rule = || {
            VenueTermRule::RestingReward(Box::new(RestingRewardSpec {
                program_registry: "program".to_owned(),
                applies: ("kind".to_owned(), "lip".to_owned()),
                market: "market".to_owned(),
                asset: "USD".to_owned(),
                reward: ("reward".to_owned(), PosQ::one()),
                start: "start".to_owned(),
                end: "end".to_owned(),
                period_kind: None,
                period_ends: Vec::new(),
                period_starts: Vec::new(),
                event_start: None,
                target_size: "target".to_owned(),
                discount_factor: ("discount".to_owned(), PosQ::one()),
                max_spread: None,
                max_reward_per_account: None,
                snapshot_seconds: PosQ::one(),
                anchor_share_of_target: None,
                both_sides: true,
                side_share: None,
                minimum_payout: PosQ::one(),
                credited_within_business_days: None,
            }))
        };
        let quota_rule = VenueTermRule::RateQuota(RateQuotaSpec {
            permits_per_sec: 25,
            burst: 25,
            cancel_reserve: 5,
        });
        let make_term = |origin: &str, id: &str, rule: VenueTermRule| VenueTermRecord {
            id: id.to_owned(),
            origin: origin.to_owned(),
            effective_from: None,
            effective_until: None,
            provenance: Vec::new(),
            why: String::new(),
            scope: TermScope {
                role: None,
                when: Vec::new(),
            },
            rule,
        };

        // Insert 1 structural term and 500 RestingReward terms on the same origin.
        view.apply(
            1,
            stamp(1),
            &Event::VenueTermDeclared(make_term("kalshi", "quota", quota_rule.clone())),
        );
        for i in 0..500u64 {
            view.apply(
                2 + i,
                stamp(2 + i),
                &Event::VenueTermDeclared(make_term(
                    "kalshi",
                    &format!("lip-{i}"),
                    reward_rule(),
                )),
            );
        }
        assert_eq!(view.venue_terms().len(), 501);
        assert_eq!(view.structural_venue_terms_for("kalshi").count(), 1);
        assert_eq!(view.all_structural_venue_terms().count(), 1);
        let at = utc_from_wall_ns(10);
        assert!(view.rate_quota("kalshi", &at).is_some());

        // Restating a structural term ID as a RestingReward removes it from the structural index,
        // and restating it back restores it cleanly.
        view.apply(
            600,
            stamp(600),
            &Event::VenueTermDeclared(make_term("kalshi", "quota", reward_rule())),
        );
        assert_eq!(view.structural_venue_terms_for("kalshi").count(), 0);
        assert!(view.rate_quota("kalshi", &at).is_none());

        view.apply(
            601,
            stamp(601),
            &Event::VenueTermDeclared(make_term("kalshi", "quota", quota_rule)),
        );
        assert_eq!(view.structural_venue_terms_for("kalshi").count(), 1);
        assert!(view.rate_quota("kalshi", &at).is_some());
    }

    #[test]
    fn ws_and_rest_order_fee_inputs_refine_effective_at_precision_without_conflict_and_reject_divergence(
    ) {
        use exact::instant::Precision;
        use exact::name::Clock;

        let clock = Clock::of(Scoped::of(b"clock", b"kalshi"));
        let secs = Precision::of(PosMag::from_u64(1_000_000_000).expect("nonzero"));
        let micros = Precision::of(PosMag::from_u64(1_000).expect("nonzero"));
        let sec_ts = UtcInstant::on(
            clock.clone(),
            Int::Of {
                sign: Sign::Pos,
                mag: PosMag::from_u64(1_797_280_000_000_000_000).expect("nonzero"),
            },
            secs.clone(),
        );
        let micro_inside = UtcInstant::on(
            clock.clone(),
            Int::Of {
                sign: Sign::Pos,
                mag: PosMag::from_u64(1_797_280_000_412_839_000).expect("nonzero"),
            },
            micros.clone(),
        );
        let micro_outside = UtcInstant::on(
            clock,
            Int::Of {
                sign: Sign::Pos,
                mag: PosMag::from_u64(1_797_280_001_000_001_000).expect("nonzero"),
            },
            micros,
        );

        let listing = Agreement::of(Scoped::of(b"kalshi", b"KXTEST-SBES"));
        let make_inputs = |effective_at: Option<UtcInstant>, price: Q| {
            Event::AccountEvidence {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                fact: AccountFact::OrderFeeInputs(Box::new(OrderFeeInputs {
                    occurrence_id: 77,
                    record_id: "fill-1".to_owned(),
                    posting_id: "fill_f:fill-1".to_owned(),
                    order_id: "ord-1".to_owned(),
                    listing: listing.clone(),
                    role: Some(crate::TermRole::Maker),
                    context: Vec::new(),
                    quantity: Q::from_u64(166),
                    yes_price: price.clone(),
                    outlay_price: price,
                    cumulative_quantity: None,
                    cumulative_fee: None,
                    effective_at,
                })),
            }
        };

        // Positive 1 (WS whole-second then REST microsecond inside the same second): refines cleanly.
        let mut ws_first = crate::Folded::default();
        ws_first.apply(1, stamp(1), &make_inputs(Some(sec_ts.clone()), ratio(18, 1000)));
        ws_first.apply(2, stamp(2), &make_inputs(Some(micro_inside.clone()), ratio(18, 1000)));
        let ledger = ws_first.account("kalshi", "acct", &usd()).expect("ledger");
        assert!(ledger.conflicts.is_empty(), "compatible refinement must not conflict");
        assert!(
            ledger.order_fee_inputs["fill_f:fill-1"].effective_at
                == Some(micro_inside.clone())
        );

        // Positive 2 (REST microsecond then WS whole-second): keeps the finer timestamp cleanly.
        let mut rest_first = crate::Folded::default();
        rest_first.apply(1, stamp(1), &make_inputs(Some(micro_inside.clone()), ratio(18, 1000)));
        rest_first.apply(2, stamp(2), &make_inputs(Some(sec_ts.clone()), ratio(18, 1000)));
        let ledger = rest_first.account("kalshi", "acct", &usd()).expect("ledger");
        assert!(ledger.conflicts.is_empty(), "reverse arrival order must not conflict");
        assert!(
            ledger.order_fee_inputs["fill_f:fill-1"].effective_at
                == Some(micro_inside.clone())
        );

        // Adversarial 1: timestamp outside the coarser second MUST still conflict.
        let mut bad_time = crate::Folded::default();
        bad_time.apply(1, stamp(1), &make_inputs(Some(sec_ts), ratio(18, 1000)));
        bad_time.apply(2, stamp(2), &make_inputs(Some(micro_outside), ratio(18, 1000)));
        let ledger = bad_time.account("kalshi", "acct", &usd()).expect("ledger");
        assert!(!ledger.conflicts.is_empty(), "out-of-tick timestamp must conflict");

        // Adversarial 2: different economic field (price) MUST still conflict.
        let mut bad_price = crate::Folded::default();
        bad_price.apply(1, stamp(1), &make_inputs(Some(micro_inside.clone()), ratio(18, 1000)));
        bad_price.apply(2, stamp(2), &make_inputs(Some(micro_inside), ratio(19, 1000)));
        let ledger = bad_price.account("kalshi", "acct", &usd()).expect("ledger");
        assert!(!ledger.conflicts.is_empty(), "economic price divergence must conflict");
    }

    #[test]
    fn fee_accumulator_accepts_zero_maker_fee_schedule_and_refutes_nonzero_charge() {
        use crate::source::RetainedSourceDocument;
        use crate::terms::{
            ContractSpecRule, FeeFormulaSpec, OrderFeeFoldSpec, RateSource, TermCitation,
            TermScope,
        };
        use exact::certificate::Verdict;

        let mut view = crate::Folded::default();
        let doc = RetainedSourceDocument::from_bytes(
            Source::of(Scoped::of(b"doc", b"kalshi-fees")),
            b"maker zero fee accumulator".to_vec(),
        );
        let cite = TermCitation {
            version: doc.version().clone(),
            file: "sources/kalshi-fees.md".to_owned(),
            from: "maker".to_owned(),
            through: "accumulator".to_owned(),
            cells: None,
        };
        view.apply(1, stamp(1), &doc.into_event());

        let term = |id: &str, role: Option<TermRole>, rule: VenueTermRule| {
            Event::VenueTermDeclared(VenueTermRecord {
                id: id.to_owned(),
                origin: "kalshi".to_owned(),
                effective_from: None,
                effective_until: None,
                provenance: vec![cite.clone()],
                why: "test".to_owned(),
                scope: TermScope {
                    role,
                    when: Vec::new(),
                },
                rule,
            })
        };
        let cent = PosQ::unit_fraction(PosMag::from_u64(100).expect("nonzero"));
        let bp = PosQ::unit_fraction(PosMag::from_u64(10_000).expect("nonzero"));
        view.apply(2, stamp(2), &term("fold", None, VenueTermRule::OrderFeeFold(OrderFeeFoldSpec::FeeAccumulator)));
        view.apply(3, stamp(3), &term("bal", None, VenueTermRule::BalancePrecision { asset: "USD".to_owned(), quantum: bp.clone() }));
        view.apply(4, stamp(4), &term("lf", None, VenueTermRule::LeastFill { quantum: cent.clone() }));
        view.apply(5, stamp(5), &term("tick", None, VenueTermRule::PriceTick { quantum: PosQ::unit_fraction(PosMag::from_u64(1_000).expect("nonzero")) }));
        view.apply(
            6,
            stamp(6),
            &term(
                "spec",
                None,
                VenueTermRule::ContractSpec(ContractSpecRule {
                    is_binary: true,
                    full_payout: Some(Q::one()),
                    settlement_currency: Some(usd()),
                    trading_close: Vec::new(),
                    answer_side: Vec::new(),
                    contract_size: None,
                    short_unbounded: false,
                    admits_sell: true,
                    measured: None,
                    exchange: None,
                }),
            ),
        );
        view.apply(
            7,
            stamp(7),
            &term(
                "taker",
                Some(TermRole::Taker),
                VenueTermRule::FeeFormula(FeeFormulaSpec::Quadratic {
                    rate: RateSource::Const(ratio(7, 100)),
                    trade_rounding: Some((exact::amount::Rounding::Up, PosQ::unit_fraction(PosMag::from_u64(1_000_000).expect("nonzero")))),
                }),
            ),
        );
        view.apply(
            8,
            stamp(8),
            &term("maker", Some(TermRole::Maker), VenueTermRule::FeeFormula(FeeFormulaSpec::Zero)),
        );

        let listing = mkt("KXTRUMPADMINLEAVE-26DEC31-SBES");
        view.apply(
            9,
            stamp(9),
            &Event::ListingDeclared {
                listing: listing.clone(),
                constituting_source: Source::of(Scoped::of(b"kalshi", b"catalog")),
                params: Vec::new(),
                legs: Vec::new(),
            },
        );
        view.apply(
            10,
            stamp(10),
            &Event::OrderSubmitted {
                client_order_id: "lip-sbes".to_owned(),
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                worst_debit: ratio(332, 100),
                worst_loss: ratio(332, 100),
                order_intent: Some(OrderIntent::BuyLong),
                listing: Some(listing.clone()),
                body_sha256: None,
                body_bytes: 0,
                governing_term_sources: Vec::new(),
            },
        );
        view.apply(
            11,
            stamp(11),
            &Event::OrderState {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                listing: listing.clone(),
                order_id: "ord-sbes".to_owned(),
                client_order_id: "lip-sbes".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: ratio(18, 1000),
                qty: Q::from_u64(166),
                filled: Some(Q::from_u64(166)),
                terminal: true,
                status: "executed".to_owned(),
            },
        );
        view.apply(
            12,
            stamp(12),
            &Event::AccountEvidence {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                fact: AccountFact::OrderFeeInputs(Box::new(OrderFeeInputs {
                    occurrence_id: 99,
                    record_id: "fill-sbes".to_owned(),
                    posting_id: "fill_f:fill-sbes".to_owned(),
                    order_id: "ord-sbes".to_owned(),
                    listing: listing.clone(),
                    role: Some(TermRole::Maker),
                    context: Vec::new(),
                    quantity: Q::from_u64(166),
                    yes_price: ratio(18, 1000),
                    outlay_price: ratio(18, 1000),
                    cumulative_quantity: None,
                    cumulative_fee: None,
                    effective_at: Some(utc_from_wall_ns(12)),
                })),
            },
        );
        view.apply(
            13,
            stamp(13),
            &Event::CashPosting {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: usd(),
                posting_id: "fill_f:fill-sbes".to_owned(),
                amount: Q::zero(),
                kind: "fill_fee".to_owned(),
                effective_at: Some(utc_from_wall_ns(12)),
                order: None,
            },
        );

        let ledger = view.account("kalshi", "acct", &usd()).expect("ledger");
        assert!(
            matches!(
                view.check_recorded_posting(ledger, "fill_f:fill-sbes", &Q::zero()),
                Verdict::Established { .. }
            ),
            "$0 maker fill on FeeAccumulator must establish cleanly"
        );
        // Adversarial: charging $0.01 on a $0 maker fill MUST still be refuted!
        assert!(
            matches!(
                view.check_recorded_posting(ledger, "fill_f:fill-sbes", &ratio(1, 100).neg()),
                Verdict::Refuted { .. }
            ),
            "nonzero charge on $0 maker fill must be refuted"
        );
    }

    /// [`View::inherit`] as it was before its merges were indexed: every record and param tested
    /// against the whole list. The oracle the indexed merge must equal, output order included.
    fn inherit_by_scan(
        view: &View,
        native_key: Key,
        mut params: Vec<stored::StoredParam>,
        mut records: Vec<Mag>,
    ) -> (Vec<stored::StoredParam>, Vec<Mag>, Vec<ObligationKind>) {
        let mut obligations: Vec<ObligationKind> = Vec::new();
        let mut queue: VecDeque<stored::Name> = VecDeque::new();
        if let Some(entry) = view.agreements.get(&native_key) {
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
        let close_time = view.names.find(b"close time");
        let mut visited: Vec<Key> = vec![native_key];
        while let Some(parent) = queue.pop_front() {
            let pk = view.names.key(parent);
            if visited.iter().any(|k| k == &pk) {
                continue;
            }
            visited.push(pk.clone());
            if let Some(entry) = view.agreements.get(&pk) {
                for r in &entry.records {
                    push_unique_record(&mut records, r.clone());
                }
                for p in &entry.params {
                    if let stored::Value::Agreement(agreement) = &p.value {
                        queue.push_back(*agreement);
                    }
                    if !params.iter().any(|old| {
                        old.quantity == p.quantity && (Some(p.quantity.code) != close_time || old.value == p.value)
                    }) {
                        params.push(p.clone());
                    }
                }
            } else if let Some(parent_listing) = view.listings.get(&pk) {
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
                    agreement: Agreement::of(view.names.scoped(parent)),
                };
                if !obligations.contains(&ob) {
                    obligations.push(ob);
                }
            }
        }
        (params, records, obligations)
    }

    /// The indexed merge resolves every listing and every agreement exactly as the scanning merge
    /// did, order included, on a state that takes each of its branches: a series restated with
    /// changed terms (records to merge), an event below it overriding a term and stating a close
    /// time of its own (a parent's term gives way, every distinct close time stays), terms
    /// restated unchanged on the agreement itself (equal params once), a listing whose parent is a
    /// listing, and a parent the view does not hold (one obligation however often it is named).
    #[test]
    fn inherit_indexed_resolves_every_listing_and_agreement_as_the_scan_did() {
        let mut folded = crate::Folded::default();
        let term = |code: &str| Quantity::of(Scoped::of(b"term", code.as_bytes()));
        let flag = |quantity: Quantity, value: bool| Param { quantity, value: ParamValue::Flag { value } };
        let parent = |code: &str, agreement: &Agreement| Param {
            quantity: term(code),
            value: ParamValue::Agreement { agreement: agreement.clone() },
        };
        let series = Agreement::of(Scoped::of(b"kalshi series", b"KXHIGHNY"));
        let event = Agreement::of(Scoped::of(b"kalshi event", b"KXHIGHNY-26DEC01"));
        let missing = Agreement::of(Scoped::of(b"kalshi event", b"KXHIGHNY-NEVER"));
        let mut cut = 0;
        let mut apply = |folded: &mut crate::Folded, event: Event| {
            cut += 1;
            folded.apply(cut, stamp(cut), &event);
        };
        // The series, restated with a changed term each time: a record each.
        for round in 0..6u64 {
            apply(
                &mut folded,
                Event::AgreementTerms {
                    agreement: series.clone(),
                    params: vec![
                        flag(term("rule"), false),
                        flag(term("close time"), round % 2 == 0),
                        flag(term(&format!("round {round}")), true),
                    ],
                },
            );
        }
        // The event: below the series, its own rule and its own close time, stated twice alike.
        for _ in 0..2 {
            apply(
                &mut folded,
                Event::AgreementTerms {
                    agreement: event.clone(),
                    params: vec![parent("series", &series), flag(term("rule"), true), flag(term("close time"), true)],
                },
            );
        }
        let source = Source::of(Scoped::of(b"kalshi source", b"rb"));
        let declare = |folded: &mut crate::Folded, apply: &mut dyn FnMut(&mut crate::Folded, Event), code: &str, params: Vec<Param>| {
            apply(
                folded,
                Event::ListingDeclared { listing: mkt(code), constituting_source: source.clone(), params, legs: vec![] },
            );
        };
        // Listings below the event, each restated with a changed term, one also naming a parent
        // the view does not hold, twice.
        for (index, code) in ["T70", "T72", "T74", "T76"].iter().enumerate() {
            for round in 0..3 {
                let mut params = vec![parent("event", &event), flag(term(&format!("strike {round}")), index % 2 == 0)];
                if index == 3 {
                    params.push(parent("other event", &missing));
                    params.push(parent("again", &missing));
                }
                declare(&mut folded, &mut apply, code, params);
            }
        }
        // A listing whose parent is a listing.
        declare(&mut folded, &mut apply, "T78", vec![
            parent("market", &mkt("T70")),
            parent("market", &mkt("T78")), // cycle to the native key
            parent("other", &mkt("T70")),
            parent("event", &Agreement::of(Scoped::of(b"kalshi event", mkt("T70").id().code()))),
            flag(term("rule"), false),
        ]);

        let view = &folded.view;
        let mut resolved = 0;
        for raw in view.listings.values() {
            let key = view.names.key(raw.agreement);
            let (params, records, obligations, _) = view.inherit(key.clone(), raw.params.clone(), raw.records.clone());
            let scanned = inherit_by_scan(view, key, raw.params.clone(), raw.records.clone());
            assert!((params, records, obligations) == scanned, "a listing resolved otherwise than by the scan");
            resolved += 1;
        }
        for key in view.agreements.keys() {
            let (params, records, obligations, _) = view.inherit(key.clone(), Vec::new(), Vec::new());
            let scanned = inherit_by_scan(view, key.clone(), Vec::new(), Vec::new());
            assert!((params, records, obligations) == scanned, "an agreement resolved otherwise than by the scan");
            resolved += 1;
        }
        assert_eq!(resolved, 7, "the listings and agreements resolved");

        // The state takes every branch, so the equality above is not vacuous.
        let (below_event, lineage) = view.listing_with_lineage(&mkt("T70")).expect("a listing below the event");
        assert_eq!(lineage, view.agreement_lineage_keys(&mkt("T70")));
        let (_, lineage) = view.listing_with_lineage(&mkt("T78")).expect("listing parent");
        assert_eq!(lineage, view.agreement_lineage_keys(&mkt("T78")));
        let rule = term("rule");
        let close = term("close time");
        let rules: Vec<&Param> = below_event.params.iter().filter(|p| p.quantity == rule).collect();
        assert_eq!(rules.len(), 1, "the series' rule gives way to the event's");
        assert!(rules[0].value == ParamValue::Flag { value: true }, "the event's rule is the nearer");
        let closes = below_event.params.iter().filter(|p| p.quantity == close).count();
        assert_eq!(closes, 2, "the event's close time and the series' other one are both kept");
        assert!(below_event.records.len() > 9, "the series' and event's records are merged: {}", below_event.records.len());
        let orphan = view.listing(&mkt("T76")).expect("a listing naming a parent the view lacks");
        let missing_parent = ObligationKind::ParentAgreementMissing { agreement: missing.clone() };
        assert_eq!(orphan.obligations.iter().filter(|ob| **ob == missing_parent).count(), 1, "one obligation for the missing parent");
        let below_listing = view.listing(&mkt("T78")).expect("a listing below a listing");
        assert!(
            below_listing.params.iter().any(|p| p.quantity == term("strike 0")),
            "a listing's parent listing's terms are inherited"
        );
        assert!(view.holds_listing(&mkt("T78")) && !view.holds_listing(&event), "holds_listing is listing() being Some");

        let compare = |view: &View| {
            let mut resolver = view.listing_resolver();
            for code in ["T70", "T72", "T74", "T76", "T78", "T80", "T82", "T78", "T74"] {
                let agreement = mkt(code);
                let batch = resolver.listing_with_lineage(&agreement);
                let Some(raw) = view.listings.get(&scoped_key(agreement.id())) else {
                    assert!(batch.is_none());
                    continue;
                };
                let (listing, lineage) = batch.expect("present listing");
                let (cold, order) = view.listing_with_lineage(&agreement).expect("cold listing");
                let (params, records, missing) = inherit_by_scan(
                    view, scoped_key(agreement.id()), raw.params.clone(), raw.records.clone(),
                );
                assert!(listing.params == params.iter().map(|p| view.names.param(p)).collect::<Vec<_>>());
                assert!(listing.records == records && listing.obligations == missing);
                assert!(listing.params == cold.params && listing.records == cold.records);
                assert!(listing.obligations == cold.obligations && listing.legs == cold.legs);
                assert!(listing.agreement == cold.agreement && listing.constituting_source == cold.constituting_source);
                assert_eq!(lineage, order);
            }
            let shared = resolver.walks.values().find(|walk| walk.key == scoped_key(event.id()))
                .and_then(|walk| walk.source.as_ref()).expect("shared event terms");
            assert!(shared.decoded.iter().any(|cell| cell.get().is_some()));
        };
        // Equal quantity sets and unequal close times must not mask each
        // other's distinct inherited closes. The second root later forms a cycle.
        for (code, close) in [("T80", true), ("T82", false)] {
            declare(&mut folded, &mut apply, code, vec![
                parent("event", &event), flag(term("close time"), close),
            ]);
        }
        compare(&folded.view);
        apply(&mut folded, Event::AgreementTerms {
            agreement: event.clone(),
            params: vec![flag(term("amendment"), true), parent("cycle", &mkt("T74"))],
        });
        compare(&folded.view);
        apply(&mut folded, Event::SettlementFinalized { listing: mkt("T70") });
        apply(&mut folded, Event::AgreementTerms {
            agreement: event.clone(), params: vec![flag(term("amendment"), false)],
        });
        assert!(folded.view.is_retired(&mkt("T70")));
        compare(&folded.view);
        let listing = folded.view.listing_resolver().listing_with_lineage(&mkt("T78")).expect("child").0;
        assert!(listing.obligations.contains(&ObligationKind::ParentAgreementMissing { agreement: mkt("T70") }));
    }

    #[test]
    fn custody_mode_drops_unpinned_catalog_and_books_while_keeping_pinned_lineage_and_reporting_unpinned_account_listings() {
        use exact::schema::{BookExtent, BookLevel};
        use crate::encoding::{decode_all, Encoded};
        use crate::Folded;

        let m_kept = Agreement::of(Scoped::of(b"kalshi market", b"KX-KEPT"));
        let ev_kept = Agreement::of(Scoped::of(b"kalshi event", b"EV-KEPT"));
        let ser_kept = Agreement::of(Scoped::of(b"kalshi series", b"SER-KEPT"));
        let m_noise = Agreement::of(Scoped::of(b"kalshi market", b"KX-NOISE"));
        let ev_noise = Agreement::of(Scoped::of(b"kalshi event", b"EV-NOISE"));
        let m_unpinned = Agreement::of(Scoped::of(b"kalshi market", b"KX-ADOPTED"));
        let src = Source::of(Scoped::of(b"source", b"kalshi_markets"));

        let mut folded = Folded::custody();
        assert!(folded.is_custody_only() && folded.market.is_apart());

        // Pin m_kept before declarations arrive; noise is NOT pinned.
        folded.pin_listing(&m_kept);

        // Unpinned noise declaration + book + forecast must be dropped in O(1) without interning
        // into `listings`, `agreements`, `declared`, or `market`.
        folded.apply(
            1,
            stamp(1),
            &Event::ListingDeclared {
                listing: m_noise.clone(),
                constituting_source: src.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"event")),
                    value: ParamValue::Agreement { agreement: ev_noise.clone() },
                }],
                legs: Vec::new(),
            },
        );
        folded.apply(
            2,
            stamp(2),
            &Event::AgreementTerms {
                agreement: ev_noise.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"title")),
                    value: ParamValue::Flag { value: true },
                }],
            },
        );
        folded.apply(
            3,
            stamp(3),
            &Event::BookSnapshot {
                origin: "kalshi".to_owned(),
                stream_id: 1,
                listing: m_kept.clone(),
                extent: BookExtent::Full,
                bids: vec![BookLevel { price: ratio(50, 100), qty: Q::from_u64(10) }],
                asks: Vec::new(),
                sequence: Some(1),
            },
        );
        assert!(folded.listing(&m_noise).is_none());
        assert!(folded.agreement_params(&ev_noise).is_none());
        assert!(folded.market.book("kalshi", &m_kept).is_none());
        assert_eq!(folded.listings().len(), 0);
        assert!(folded.declared.is_empty(), "unpinned declarations must not bloat self.declared");

        // Pinned listing declaration transitively pins ev_kept, whose terms transitively pin ser_kept.
        folded.apply(
            4,
            stamp(4),
            &Event::ListingDeclared {
                listing: m_kept.clone(),
                constituting_source: src.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"event")),
                    value: ParamValue::Agreement { agreement: ev_kept.clone() },
                }],
                legs: Vec::new(),
            },
        );
        assert!(folded.is_pinned(&ev_kept));
        folded.apply(
            5,
            stamp(5),
            &Event::AgreementTerms {
                agreement: ev_kept.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"series")),
                    value: ParamValue::Agreement { agreement: ser_kept.clone() },
                }],
            },
        );
        assert!(folded.is_pinned(&ser_kept));
        folded.apply(
            6,
            stamp(6),
            &Event::AgreementTerms {
                agreement: ser_kept.clone(),
                params: vec![Param {
                    quantity: Quantity::of(Scoped::of(b"term", b"category")),
                    value: ParamValue::Flag { value: true },
                }],
            },
        );
        let resolved = folded.listing(&m_kept).expect("pinned listing kept");
        assert!(
            resolved.params.iter().any(|p| p.quantity.id().code() == b"category"),
            "pinned listing inherits transitive parent series params"
        );
        assert_eq!(folded.listings().len(), 1);

        assert!(folded.unpinned_account_listings().is_empty());
        // An account position referencing an undeclared listing immediately surfaces in
        // `unpinned_account_listings()` (and never surfaces account-scope AccountTerms).
        folded.apply(
            7,
            stamp(7),
            &Event::AccountTerms {
                replace_scope: false,
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                scope: Agreement::of(Scoped::of(b"kalshi account", b"acct")),
                params: Vec::new(),
            },
        );
        folded.apply(
            8,
            stamp(8),
            &Event::PositionAttested {
                origin: "kalshi".to_owned(),
                account: "acct".to_owned(),
                asset: None,
                listing: m_unpinned.clone(),
                qty: Q::from_u64(2),
                basis: PositionBasis::default(),
                realized_pnl: None,
                unrealized_pnl: None,
            },
        );
        assert!(
            folded.unpinned_account_listings() == vec![("kalshi".to_owned(), m_unpinned.clone())],
            "expected m_unpinned in unpinned_account_listings"
        );
        // A declaration alone cannot replace the missing catalog snapshot.
        folded.apply(
            9,
            stamp(9),
            &Event::ListingDeclared {
                listing: m_unpinned.clone(),
                constituting_source: src,
                params: Vec::new(),
                legs: Vec::new(),
            },
        );
        assert!(folded.unpinned_account_listings() == vec![("kalshi".to_owned(), m_unpinned.clone())]);

        // An inventory and two independent orders can reference one listing.
        // Withdrawing one reference cannot remove the others.
        let inventory = |items| Event::PositionEvidence {
            origin: "kalshi".into(), account: "acct".into(),
            fact: PositionFact::Inventory { attestations: items },
        };
        folded.apply(10, stamp(10), &inventory(vec![(m_noise.clone(), 10)]));
        for (cut, id) in [(11, "a"), (12, "b")] {
            folded.apply(cut, stamp(cut), &Event::OrderSubmitted {
                origin: "kalshi".into(), account: "acct".into(),
                client_order_id: id.into(), asset: usd(), worst_debit: Q::one(),
                worst_loss: Q::one(), order_intent: None, listing: Some(m_noise.clone()),
                body_sha256: None, body_bytes: 0, governing_term_sources: Vec::new(),
            });
        }
        folded.apply(13, stamp(13), &inventory(Vec::new()));
        for (cut, id, expected) in [(14, "a", 2), (15, "b", 1)] {
            folded.apply(cut, stamp(cut), &Event::OrderDispatched {
                origin: "kalshi".into(), account: "acct".into(),
                client_order_id: id.into(), outcome: DispatchOutcome::PreSendRefused,
            });
            assert_eq!(folded.unpinned_account_listings().len(), expected);
            assert_eq!(folded.view.adoption.0.get(), Some(&folded.view.missing_references()));
        }

        // Checkpoint round-trip preserves `custody_only == true` automatically.
        let mut bytes = Vec::new();
        folded.view.encode(&mut bytes);
        let restored: View = decode_all(&bytes).expect("decode custody view");
        assert!(restored.is_custody_only());
        assert_eq!(restored.listings().len(), 2);
        assert!(restored.listing(&m_noise).is_none());
    }

    #[test]
    fn repeated_quantity_params_like_kalshi_price_ranges_elide_unchanged_restatements() {
        let mut folded = crate::Folded::default();
        let stamp = |cut: u64| Stamp {
            wall_ns: 1_797_500_000_000_000_000 + cut * 1_000_000,
            monotonic_ns: cut * 1_000_000,
        };
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"AMAZONFTC-29DEC31"));
        let src = Source::of(Scoped::of(b"kalshi source", b"kalshi_rulebook"));
        let param = |code: &[u8], num: u64, den: u64| Param {
            quantity: Quantity::of(Scoped::of(b"term", code)),
            value: ParamValue::Scalar {
                value: Q::from_u64_ratio(
                    exact::num::Sign::Pos,
                    num,
                    exact::num::PosMag::from_u64(den).expect("nonzero"),
                ),
            },
        };
        // Exact 3-band tapered_deci_cent price_ranges emitted by Kalshi rest/markets.
        let ev = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: src.clone(),
            params: vec![
                param(b"price range start", 0, 1),
                param(b"price range start", 1, 10),
                param(b"price range start", 9, 10),
                param(b"price range end", 1, 10),
                param(b"price range end", 9, 10),
                param(b"price range end", 1, 1),
                param(b"price range step", 1, 1000),
                param(b"price range step", 1, 100),
                param(b"price range step", 1, 1000),
            ],
            legs: Vec::new(),
        };
        folded.apply(0, stamp(0), &ev);
        // Apply once on cut 1 so initial `has_pending_retirement` completes, confirming View::apply
        // still appends zero duplicate records and dirties zero `DepthEvents.listings`.
        let before_cut = folded.cut_u64();
        let before_records = folded.view.listings[&scoped_key(listing.id())].records.len();
        folded.apply(before_cut, stamp(before_cut), &ev);
        assert_eq!(
            folded.view.listings[&scoped_key(listing.id())].records.len(),
            before_records,
            "restatement must not append duplicate records"
        );
        assert!(
            folded.view.menu_changes_since(before_cut).expect("changes").listings.is_empty(),
            "restatement must not dirty DepthEvents.listings"
        );
        // Steady state: `is_unchanged_declaration` elides the unchanged multi-price_ranges listing!
        let steady_cut = folded.cut_u64();
        assert!(
            folded.view.is_unchanged_declaration(steady_cut, &ev),
            "unchanged restatement of multi-price_ranges listing must be redundant"
        );

        // Adversarial control: changing the effective final value MUST NOT elide and MUST dirty DepthEvents.
        let revised = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: src,
            params: vec![
                param(b"price range start", 0, 1),
                param(b"price range start", 1, 10),
                param(b"price range start", 8, 10),
            ],
            legs: Vec::new(),
        };
        let rev_cut = folded.cut_u64();
        assert!(!folded.view.is_unchanged_declaration(rev_cut, &revised));
        folded.apply(rev_cut, stamp(rev_cut), &revised);
        assert!(
            folded
                .view
                .menu_changes_since(rev_cut)
                .expect("changes")
                .listings
                .contains(&scoped_key(listing.id()))
        );
    }

    #[test]
    fn bind_entry_promotes_provisional_held_and_unassigned_ws_orders_and_rejects_forgeries() {
        let origin = "polymarket-us";
        let account = "acct-pmus";
        let listing = Agreement::of(Scoped::of(b"polymarket-us market", b"asc-cfb-uconn"));
        let limit = ratio(555, 1000);
        let qty = Q::from_u64(10);
        let debit = ratio(45, 10);
        let st = |c: u64| Stamp {
            wall_ns: 1_797_600_000_000_000_000 + c * 1_000_000,
            monotonic_ns: c * 1_000_000,
        };
        let src = |name: &str, bytes: &[u8]| SourceVersion {
            source: Source::of(Scoped::of(b"polymarket-us source", name.as_bytes())),
            digest: crate::source::sha256_digest(bytes),
        };
        let attest_clean = |folded: &mut crate::Folded, cut: u64, cash: u64, src_name: &str| {
            let bal_src = src(src_name, src_name.as_bytes());
            folded.apply(
                cut,
                st(cut),
                &Event::AccountSourceServed {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    source: bal_src.source.clone(),
                    digest: bal_src.digest.clone(),
                    body: Some(src_name.as_bytes().to_vec()),
                    body_len: Some(u64::try_from(src_name.len()).expect("len")),
                    body_stored: false,
                },
            );
            folded.apply(
                cut,
                st(cut),
                &Event::AccountEvidence {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    fact: AccountFact::AttestationSource { source: bal_src },
                },
            );
            folded.apply(
                cut,
                st(cut),
                &Event::BalanceAttested {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    total_cash: Some(Q::from_u64(cash)),
                    available: Some(Q::from_u64(cash)),
                    hold: Some(Q::zero()),
                    net_liquidation: None,
                    as_of: None,
                    includes: None,
                    params: Vec::new(),
                },
            );
            folded.apply(
                cut,
                st(cut),
                &Event::PositionEvidence {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    fact: PositionFact::Inventory {
                        attestations: Vec::new(),
                    },
                },
            );
        };
        let submit_order = |folded: &mut crate::Folded,
                            cut_sub: u64,
                            cut_disp: u64,
                            cid: &str,
                            req: &SourceVersion|
         -> ReserveKey {
            let key = (origin.to_owned(), account.to_owned(), cid.to_owned());
            folded.apply(
                cut_sub,
                st(cut_sub),
                &Event::OrderSubmitted {
                    origin: key.0.clone(),
                    account: key.1.clone(),
                    client_order_id: key.2.clone(),
                    asset: usd(),
                    worst_debit: debit.clone(),
                    worst_loss: debit.clone(),
                    order_intent: Some(OrderIntent::BuyShort),
                    listing: Some(listing.clone()),
                    body_sha256: Some(req.digest.clone()),
                    body_bytes: 16,
                    governing_term_sources: Vec::new(),
                },
            );
            folded
                .view
                .record_order_limit(key.clone(), cut_sub, qty.clone(), limit.clone())
                .expect("record limit");
            folded.apply(
                cut_disp,
                st(cut_disp),
                &Event::OrderDispatched {
                    origin: key.0.clone(),
                    account: key.1.clone(),
                    client_order_id: key.2.clone(),
                    outcome: DispatchOutcome::Accepted,
                },
            );
            key
        };
        let ws_order = |folded: &mut crate::Folded,
                        cut: u64,
                        order_id: &str,
                        filled: Option<Q>,
                        terminal: bool,
                        status: &str| {
            folded.apply(
                cut,
                st(cut),
                &Event::OrderState {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    listing: listing.clone(),
                    order_id: order_id.to_owned(),
                    client_order_id: String::new(),
                    side: OrderIntent::BuyShort.yes_side(),
                    intent: OrderIntent::BuyShort,
                    limit: limit.clone(),
                    qty: qty.clone(),
                    filled,
                    terminal,
                    status: status.to_owned(),
                },
            );
        };
        let hold_ws = |folded: &mut crate::Folded,
                       cut: u64,
                       order_id: &str,
                       adopted_filled: Q,
                       held_qty: Q,
                       held_limit: Q,
                       held_intent: OrderIntent,
                       held_listing: Agreement| {
            folded.apply(
                cut,
                st(cut),
                &Event::AccountEvidence {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    fact: AccountFact::HeldOrder {
                        client_order_id: held_order_client_key(order_id, ""),
                        order_id: order_id.to_owned(),
                        order_intent: held_intent,
                        listing: held_listing,
                        qty: held_qty,
                        adopted_filled,
                        limit: held_limit,
                        worst_debit: debit.clone(),
                        worst_loss: debit.clone(),
                    },
                },
            );
        };
        let open_base = || {
            let mut folded = crate::Folded::default();
            folded.apply(
                1,
                st(1),
                &Event::WordStated {
                    acting: vec![origin.to_owned()],
                },
            );
            attest_clean(&mut folded, 1, 100, "opening");
            folded
        };

        // 1. Positive: passive resting WS ORDER_STATE_NEW + HeldOrder arrives before HTTP bind_entry,
        //    then guard-cancels and releases cleanly with zero double-reserve and zero contradiction.
        {
            let mut f = open_base();
            let req = src("req-1", b"req-1");
            let rep = src("rep-1", b"rep-1");
            let key = submit_order(&mut f, 2, 3, "cid-passive", &req);
            ws_order(&mut f, 4, "EDC-1", Some(Q::zero()), false, "ORDER_STATE_NEW");
            hold_ws(
                &mut f,
                4,
                "EDC-1",
                Q::zero(),
                qty.clone(),
                limit.clone(),
                OrderIntent::BuyShort,
                listing.clone(),
            );
            let held_key = (origin.to_owned(), account.to_owned(), "held:EDC-1".to_owned());
            assert!(f.view.held_order(&held_key));
            assert!(f.view.encumbrance(origin, account, &scoped_key(usd().id())) == debit.add(&debit));
            f.view
                .bind_entry(key.clone(), "EDC-1", req, rep, 5)
                .expect("promote passive held order");
            assert!(!f.view.held_order(&held_key));
            assert!(!f.view.open_reserves().contains_key(&held_key));
            assert!(f.view.open_reserves().contains_key(&key));
            assert!(f.view.encumbrance(origin, account, &scoped_key(usd().id())) == debit);
            assert_eq!(f.view.client_order_id_for(origin, account, "EDC-1"), Some("cid-passive"));
            assert_eq!(f.view.exchange_order_id_for(origin, account, "cid-passive").as_deref(), Some("EDC-1"));
            assert_eq!(f.view.unreserved_orders().count(), 0);
            let ledger = f.view.account(origin, account, &usd()).expect("ledger");
            assert_eq!(ledger.orders["EDC-1"].client_order_id, "cid-passive");
            assert!(f.view.check_own_fills().is_ok());

            let mut bytes = Vec::new();
            crate::encoding::Encoded::encode(&f.view, &mut bytes);
            let restored: View = crate::encoding::decode_all(&bytes).expect("round-trip promoted");
            assert_eq!(restored.client_order_id_for(origin, account, "EDC-1"), Some("cid-passive"));
            assert!(restored.check_own_fills().is_ok());

            ws_order(&mut f, 6, "EDC-1", Some(Q::zero()), true, "ORDER_STATE_CANCELED");
            attest_clean(&mut f, 7, 100, "after-cancel");
            assert!(f.view.open_reserves().is_empty());
            assert!(f.view.capital_release(&key).is_some());
            assert!(f.view.check_own_fills().is_ok());
        }

        // 2. Positive: passive order adopted, canceled AND provisionally released BEFORE HTTP bind_entry.
        {
            let mut f = open_base();
            let req = src("req-2", b"req-2");
            let rep = src("rep-2", b"rep-2");
            let key = submit_order(&mut f, 2, 3, "cid-canceled-early", &req);
            ws_order(&mut f, 4, "EDC-2", Some(Q::zero()), false, "ORDER_STATE_NEW");
            hold_ws(
                &mut f,
                4,
                "EDC-2",
                Q::zero(),
                qty.clone(),
                limit.clone(),
                OrderIntent::BuyShort,
                listing.clone(),
            );
            ws_order(&mut f, 5, "EDC-2", Some(Q::zero()), true, "ORDER_STATE_CANCELED");
            attest_clean(&mut f, 6, 100, "early-cancel-attest");
            let held_key = (origin.to_owned(), account.to_owned(), "held:EDC-2".to_owned());
            assert!(f.view.capital_release(&held_key).is_some());
            assert!(f.view.open_reserves().contains_key(&key));

            f.view
                .bind_entry(key.clone(), "EDC-2", req, rep, 7)
                .expect("promote already-released held order");
            assert!(f.view.capital_release(&held_key).is_none());
            assert!(f.view.capital_release(&key).is_some());
            assert!(f.view.open_reserves().is_empty());
            assert!(f.view.check_own_fills().is_ok());

            // A subsequent refresh must not resurrect held:EDC-2.
            attest_clean(&mut f, 8, 100, "post-promote-attest");
            assert!(f.view.open_reserves().is_empty());
            assert!(f.view.capital_release(&key).is_some());
            assert!(f.view.check_own_fills().is_ok());
        }

        // 3. Positive (external review #2): aggressive crossing order with PARTIAL FILL (0 < filled < qty)
        //    arriving on WS before HTTP bind_entry promotes cleanly and transfers fill state.
        {
            let mut f = open_base();
            let req = src("req-3", b"req-3");
            let rep = src("rep-3", b"rep-3");
            let key = submit_order(&mut f, 2, 3, "cid-partial", &req);
            ws_order(&mut f, 4, "EDC-3", Some(Q::from_u64(4)), false, "ORDER_STATE_PARTIALLY_FILLED");
            f.apply(
                4,
                st(4),
                &Event::Fill {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    listing: listing.clone(),
                    order_id: "EDC-3".to_owned(),
                    trade_id: "tr-3a".to_owned(),
                    side: OrderIntent::BuyShort.yes_side(),
                    intent: OrderIntent::BuyShort,
                    price: ratio(56, 100),
                    qty: Q::from_u64(4),
                    fee: Q::zero(),
                },
            );
            hold_ws(
                &mut f,
                4,
                "EDC-3",
                Q::from_u64(4),
                qty.clone(),
                limit.clone(),
                OrderIntent::BuyShort,
                listing.clone(),
            );
            f.view
                .bind_entry(key.clone(), "EDC-3", req, rep, 5)
                .expect("promote crossing partially-filled held order");
            let held_key = (origin.to_owned(), account.to_owned(), "held:EDC-3".to_owned());
            assert!(!f.view.held_order(&held_key));
            assert!(!f.view.open_reserves().contains_key(&held_key));
            assert!(f.view.open_reserves().contains_key(&key));
            assert!(f.view.open_reserves()[&key].terminal_filled_cut.is_none());
            assert_eq!(f.view.unreserved_orders().count(), 0);
            assert!(f.view.check_own_fills().is_ok());

            // Remaining 6 fill cleanly after promotion with zero client conflict.
            f.apply(
                6,
                st(6),
                &Event::Fill {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    listing: listing.clone(),
                    order_id: "EDC-3".to_owned(),
                    trade_id: "tr-3b".to_owned(),
                    side: OrderIntent::BuyShort.yes_side(),
                    intent: OrderIntent::BuyShort,
                    price: ratio(56, 100),
                    qty: Q::from_u64(6),
                    fee: Q::zero(),
                },
            );
            ws_order(&mut f, 6, "EDC-3", Some(qty.clone()), true, "ORDER_STATE_FILLED");
            assert_eq!(f.view.open_reserves()[&key].terminal_filled_cut, Some(6));
            let ledger = f.view.account(origin, account, &usd()).expect("ledger");
            assert!(ledger.conflicts.is_empty());
            assert!(f.view.check_own_fills().is_ok());
        }

        // 4. Positive (external review #2): aggressive crossing order with INSTANT FULL FILL
        //    (terminal = true, so HeldOrder never runs) arriving before HTTP bind_entry.
        {
            let mut f = open_base();
            let req = src("req-4", b"req-4");
            let rep = src("rep-4", b"rep-4");
            let key = submit_order(&mut f, 2, 3, "cid-full-instant", &req);
            ws_order(&mut f, 4, "EDC-4", Some(qty.clone()), true, "ORDER_STATE_FILLED");
            f.apply(
                4,
                st(4),
                &Event::Fill {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    listing: listing.clone(),
                    order_id: "EDC-4".to_owned(),
                    trade_id: "tr-4".to_owned(),
                    side: OrderIntent::BuyShort.yes_side(),
                    intent: OrderIntent::BuyShort,
                    price: ratio(56, 100),
                    qty: qty.clone(),
                    fee: Q::zero(),
                },
            );
            f.view
                .bind_entry(key.clone(), "EDC-4", req, rep, 5)
                .expect("backfill instant full-fill order");
            assert_eq!(f.view.client_order_id_for(origin, account, "EDC-4"), Some("cid-full-instant"));
            let ledger = f.view.account(origin, account, &usd()).expect("ledger");
            assert_eq!(ledger.orders["EDC-4"].client_order_id, "cid-full-instant");
            assert_eq!(f.view.open_reserves()[&key].terminal_filled_cut, Some(4));
            assert!(f.view.check_own_fills().is_ok());
        }

        // 5. Adversarial A: pre-existing manual order (held_cut <= submitted_cut) MUST NOT be stolen.
        {
            let mut f = open_base();
            ws_order(&mut f, 2, "MANUAL-1", Some(Q::zero()), false, "ORDER_STATE_NEW");
            hold_ws(
                &mut f,
                2,
                "MANUAL-1",
                Q::zero(),
                qty.clone(),
                limit.clone(),
                OrderIntent::BuyShort,
                listing.clone(),
            );
            let req = src("req-5a", b"req-5a");
            let rep = src("rep-5a", b"rep-5a");
            let key = submit_order(&mut f, 3, 4, "cid-steal-open", &req);
            assert!(f.view.bind_entry(key, "MANUAL-1", req, rep, 5).is_err());
            assert!(f.view.check_own_fills().is_err());
        }

        // 6. Adversarial B: pre-existing terminal manual order (order.cut <= submitted_cut) MUST fail closed.
        {
            let mut f = open_base();
            ws_order(&mut f, 2, "MANUAL-TERM", Some(qty.clone()), true, "ORDER_STATE_FILLED");
            let req = src("req-5b", b"req-5b");
            let rep = src("rep-5b", b"rep-5b");
            let key = submit_order(&mut f, 3, 4, "cid-steal-term", &req);
            assert!(f.view.bind_entry(key, "MANUAL-TERM", req, rep, 5).is_err());
            assert!(f.view.check_own_fills().is_err());
        }

        // 7. Adversarial C: post-submission held order with mismatched qty/limit/listing MUST fail closed.
        {
            let mut f = open_base();
            let req = src("req-5c", b"req-5c");
            let rep = src("rep-5c", b"rep-5c");
            let key = submit_order(&mut f, 2, 3, "cid-mismatch", &req);
            let wrong_qty = Q::from_u64(11);
            f.apply(
                4,
                st(4),
                &Event::OrderState {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    listing: listing.clone(),
                    order_id: "EDC-BAD".to_owned(),
                    client_order_id: String::new(),
                    side: OrderIntent::BuyShort.yes_side(),
                    intent: OrderIntent::BuyShort,
                    limit: limit.clone(),
                    qty: wrong_qty.clone(),
                    filled: Some(Q::zero()),
                    terminal: false,
                    status: "ORDER_STATE_NEW".to_owned(),
                },
            );
            hold_ws(
                &mut f,
                4,
                "EDC-BAD",
                Q::zero(),
                wrong_qty,
                limit.clone(),
                OrderIntent::BuyShort,
                listing.clone(),
            );
            assert!(f.view.bind_entry(key, "EDC-BAD", req, rep, 5).is_err());
            assert!(f.view.check_own_fills().is_err());
        }

        // 8. Adversarial D: real two-client collision MUST fail closed.
        {
            let mut f = open_base();
            let req_a = src("req-a", b"req-a");
            let rep_a = src("rep-a", b"rep-a");
            let req_b = src("req-b", b"req-b");
            let rep_b = src("rep-b", b"rep-b");
            let key_a = submit_order(&mut f, 2, 3, "cid-a", &req_a);
            let key_b = submit_order(&mut f, 4, 5, "cid-b", &req_b);
            f.view.bind_entry(key_a, "EDC-COLL", req_a, rep_a, 6).expect("bind first");
            assert!(f.view.bind_entry(key_b, "EDC-COLL", req_b, rep_b, 7).is_err());
            assert!(f.view.check_own_fills().is_err());
        }

        // 9. Adversarial E: crossing fill outside limit price (Sell YES filled below YES limit) MUST fail closed.
        {
            let mut f = open_base();
            let req = src("req-5e", b"req-5e");
            let rep = src("rep-5e", b"rep-5e");
            let key = submit_order(&mut f, 2, 3, "cid-bad-fill", &req);
            ws_order(&mut f, 4, "EDC-BADFILL", Some(Q::from_u64(4)), false, "ORDER_STATE_PARTIALLY_FILLED");
            f.apply(
                4,
                st(4),
                &Event::Fill {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    asset: usd(),
                    listing: listing.clone(),
                    order_id: "EDC-BADFILL".to_owned(),
                    trade_id: "tr-bad".to_owned(),
                    side: OrderIntent::BuyShort.yes_side(),
                    intent: OrderIntent::BuyShort,
                    price: ratio(50, 100), // below 0.555 YES limit for BuyShort (Side::Sell)
                    qty: Q::from_u64(4),
                    fee: Q::zero(),
                },
            );
            hold_ws(
                &mut f,
                4,
                "EDC-BADFILL",
                Q::from_u64(4),
                qty,
                limit,
                OrderIntent::BuyShort,
                listing,
            );
            assert!(f.view.bind_entry(key, "EDC-BADFILL", req, rep, 5).is_err());
            assert!(f.view.check_own_fills().is_err());
        }

        // 10. Multi-venue positive: IBKR count-only OrderStatus (empty listing, empty client_order_id,
        //     avgFillPrice != limit) arriving BEFORE OpenOrder and BEFORE bind_entry backfills cleanly.
        {
            let mut f = crate::Folded::default();
            let ib_origin = "ibkr";
            let ib_acct = "U12345";
            let ib_listing = Agreement::of(Scoped::of(b"ibkr contract", b"CONID-999"));
            let ib_limit = ratio(62, 100);
            let ib_qty = Q::from_u64(5);
            let ib_req = src("ib-req", b"ib-req");
            let ib_rep = src("ib-rep", b"ib-rep");
            let ib_key = (ib_origin.to_owned(), ib_acct.to_owned(), "ib-cid-1".to_owned());
            f.apply(1, st(1), &Event::WordStated { acting: vec![ib_origin.to_owned()] });
            f.apply(
                2,
                st(2),
                &Event::OrderSubmitted {
                    origin: ib_key.0.clone(),
                    account: ib_key.1.clone(),
                    client_order_id: ib_key.2.clone(),
                    asset: usd(),
                    worst_debit: Q::from_u64(3),
                    worst_loss: Q::from_u64(3),
                    order_intent: Some(OrderIntent::SellLong),
                    listing: Some(ib_listing.clone()),
                    body_sha256: Some(ib_req.digest.clone()),
                    body_bytes: 12,
                    governing_term_sources: Vec::new(),
                },
            );
            f.view
                .record_order_limit(ib_key.clone(), 2, ib_qty.clone(), ib_limit.clone())
                .expect("ibkr limit");
            f.apply(
                3,
                st(3),
                &Event::OrderDispatched {
                    origin: ib_key.0.clone(),
                    account: ib_key.1.clone(),
                    client_order_id: ib_key.2.clone(),
                    outcome: DispatchOutcome::Accepted,
                },
            );
            // IBKR TWS OrderStatus arrives before OpenOrder and before bind_entry: empty listing,
            // empty client_order_id, placeholder Side::Buy / BuyLong, avgFillPrice = 0.65.
            f.apply(
                4,
                st(4),
                &Event::OrderState {
                    origin: ib_origin.to_owned(),
                    account: ib_acct.to_owned(),
                    asset: usd(),
                    listing: Agreement::of(Scoped::of(b"ibkr contract", b"")),
                    order_id: "perm-77".to_owned(),
                    client_order_id: String::new(),
                    side: Side::Buy,
                    intent: OrderIntent::BuyLong,
                    limit: ratio(65, 100),
                    qty: ib_qty.clone(),
                    filled: Some(Q::from_u64(2)),
                    terminal: false,
                    status: "Submitted".to_owned(),
                },
            );
            f.view
                .bind_entry(ib_key.clone(), "perm-77", ib_req, ib_rep, 5)
                .expect("backfill IBKR count-only OrderStatus");
            let ledger = f.view.account(ib_origin, ib_acct, &usd()).expect("ib ledger");
            let ord = &ledger.orders["perm-77"];
            assert_eq!(ord.client_order_id, "ib-cid-1");
            assert!(ord.listing == ib_listing);
            assert_eq!(ord.intent, OrderIntent::SellLong);
            assert!(ord.side == Side::Sell);
            assert!(ord.limit == ib_limit);
            assert_eq!(f.view.unreserved_orders().count(), 0);
            assert!(f.view.check_own_fills().is_ok());
            // Subsequent full OpenOrder / Fill arrives cleanly with zero conflict.
            f.apply(
                6,
                st(6),
                &Event::Fill {
                    origin: ib_origin.to_owned(),
                    account: ib_acct.to_owned(),
                    asset: usd(),
                    listing: ib_listing.clone(),
                    order_id: "perm-77".to_owned(),
                    trade_id: "ib-exec-1".to_owned(),
                    side: Side::Sell,
                    intent: OrderIntent::SellLong,
                    price: ratio(65, 100),
                    qty: ib_qty.clone(),
                    fee: Q::zero(),
                },
            );
            f.apply(
                6,
                st(6),
                &Event::OrderState {
                    origin: ib_origin.to_owned(),
                    account: ib_acct.to_owned(),
                    asset: usd(),
                    listing: ib_listing,
                    order_id: "perm-77".to_owned(),
                    client_order_id: "ib-cid-1".to_owned(),
                    side: Side::Sell,
                    intent: OrderIntent::SellLong,
                    limit: ib_limit,
                    qty: ib_qty,
                    filled: Some(Q::from_u64(5)),
                    terminal: true,
                    status: "Filled".to_owned(),
                },
            );
            assert_eq!(f.view.open_reserves()[&ib_key].terminal_filled_cut, Some(6));
            let ledger = f.view.account(ib_origin, ib_acct, &usd()).expect("ib ledger");
            assert!(ledger.conflicts.is_empty());
            assert!(f.view.check_own_fills().is_ok());
        }

        // 11. Multi-venue positive: Kalshi and Coinbase CDE (`acct:fcm`) WS-before-HTTP without
        //     echoed client_order_id both promote cleanly via the exact same general mechanism.
        for (v_origin, v_acct, v_reg, v_code, v_oid) in [
            ("kalshi", "kalshi-acct", b"kalshi market".as_slice(), b"KX-MULTI".as_slice(), "k-ord-1"),
            ("coinbase", "cb-acct:fcm", b"coinbase product".as_slice(), b"BIT-29DEC26-CDE".as_slice(), "cb-ord-1"),
        ] {
            let mut f = crate::Folded::default();
            let v_listing = Agreement::of(Scoped::of(v_reg, v_code));
            let v_limit = ratio(42, 100);
            let v_qty = Q::from_u64(4);
            let v_req = src(v_oid, v_oid.as_bytes());
            let v_rep = src("v-rep", b"v-rep");
            let v_key = (v_origin.to_owned(), v_acct.to_owned(), format!("cid-{v_oid}"));
            f.apply(1, st(1), &Event::WordStated { acting: vec![v_origin.to_owned()] });
            f.apply(
                2,
                st(2),
                &Event::OrderSubmitted {
                    origin: v_key.0.clone(),
                    account: v_key.1.clone(),
                    client_order_id: v_key.2.clone(),
                    asset: usd(),
                    worst_debit: Q::from_u64(2),
                    worst_loss: Q::from_u64(2),
                    order_intent: Some(OrderIntent::BuyLong),
                    listing: Some(v_listing.clone()),
                    body_sha256: Some(v_req.digest.clone()),
                    body_bytes: 10,
                    governing_term_sources: Vec::new(),
                },
            );
            f.view
                .record_order_limit(v_key.clone(), 2, v_qty.clone(), v_limit.clone())
                .expect("venue limit");
            f.apply(
                3,
                st(3),
                &Event::OrderDispatched {
                    origin: v_key.0.clone(),
                    account: v_key.1.clone(),
                    client_order_id: v_key.2.clone(),
                    outcome: DispatchOutcome::Accepted,
                },
            );
            f.apply(
                4,
                st(4),
                &Event::OrderState {
                    origin: v_origin.to_owned(),
                    account: v_acct.to_owned(),
                    asset: usd(),
                    listing: v_listing.clone(),
                    order_id: v_oid.to_owned(),
                    client_order_id: String::new(),
                    side: Side::Buy,
                    intent: OrderIntent::BuyLong,
                    limit: v_limit.clone(),
                    qty: v_qty.clone(),
                    filled: Some(Q::one()),
                    terminal: false,
                    status: "resting".to_owned(),
                },
            );
            f.apply(
                4,
                st(4),
                &Event::Fill {
                    origin: v_origin.to_owned(),
                    account: v_acct.to_owned(),
                    asset: usd(),
                    listing: v_listing.clone(),
                    order_id: v_oid.to_owned(),
                    trade_id: format!("tr-{v_oid}"),
                    side: Side::Buy,
                    intent: OrderIntent::BuyLong,
                    price: ratio(40, 100),
                    qty: Q::one(),
                    fee: Q::zero(),
                },
            );
            f.apply(
                4,
                st(4),
                &Event::AccountEvidence {
                    origin: v_origin.to_owned(),
                    account: v_acct.to_owned(),
                    asset: usd(),
                    fact: AccountFact::HeldOrder {
                        client_order_id: held_order_client_key(v_oid, ""),
                        order_id: v_oid.to_owned(),
                        order_intent: OrderIntent::BuyLong,
                        listing: v_listing,
                        qty: v_qty,
                        adopted_filled: Q::one(),
                        limit: v_limit,
                        worst_debit: Q::from_u64(2),
                        worst_loss: Q::from_u64(2),
                    },
                },
            );
            f.view
                .bind_entry(v_key.clone(), v_oid, v_req, v_rep, 5)
                .expect("promote multi-venue WS-before-HTTP order");
            assert_eq!(f.view.client_order_id_for(v_origin, v_acct, v_oid), Some(v_key.2.as_str()));
            assert_eq!(f.view.unreserved_orders().count(), 0);
            assert!(f.view.check_own_fills().is_ok());
        }
    }

    #[test]
    fn count_only_order_ack_with_omitted_limit_or_ticker_binds_wal_terms_and_rejects_mismatches() {
        let origin = "kalshi";
        let account = "kalshi-acct";
        let usd = || Asset::of(Scoped::of(b"asset", b"USD"));
        let st = |n: u64| Stamp { wall_ns: n, monotonic_ns: n };
        let ratio = |num: u64, den: u64| {
            Q::Of {
                sign: Sign::Pos,
                size: PosQ::of(
                    PosMag::from_u64(num).expect("num"),
                    PosMag::from_u64(den).expect("den"),
                ),
            }
        };
        let kxka = Agreement::of(Scoped::of(b"kalshi market", b"KXKA"));
        let other = Agreement::of(Scoped::of(b"kalshi market", b"OTHER"));
        let limit = ratio(45, 100);
        let qty = Q::from_u64(5);

        let setup = |cid: &str, intent: OrderIntent, accepted: bool| {
            let mut f = crate::Folded::default();
            let key = (origin.to_owned(), account.to_owned(), cid.to_owned());
            f.apply(1, st(1), &Event::WordStated { acting: vec![origin.to_owned()] });
            f.apply(
                2,
                st(2),
                &Event::OrderSubmitted {
                    origin: origin.to_owned(),
                    account: account.to_owned(),
                    client_order_id: cid.to_owned(),
                    asset: usd(),
                    worst_debit: Q::from_u64(3),
                    worst_loss: Q::from_u64(3),
                    order_intent: Some(intent),
                    listing: Some(kxka.clone()),
                    body_sha256: Some(Digest::from_bytes(&[0xab; 32]).expect("32-byte digest")),
                    body_bytes: 10,
                    governing_term_sources: Vec::new(),
                },
            );
            f.view
                .record_order_limit(key.clone(), 2, qty.clone(), limit.clone())
                .expect("record limit");
            if accepted {
                f.apply(
                    3,
                    st(3),
                    &Event::OrderDispatched {
                        origin: origin.to_owned(),
                        account: account.to_owned(),
                        client_order_id: cid.to_owned(),
                        outcome: DispatchOutcome::Accepted,
                    },
                );
            }
            f
        };

        // Positive 1: Kalshi V2 resting ack with ticker present + limit 0 (no average_fill_price)
        // on a BuyShort order resolves WAL listing, BuyShort intent, and 0.45 limit -> 0 unreserved.
        let mut f1 = setup("cid-with-ticker", OrderIntent::BuyShort, true);
        f1.apply(
            4,
            st(4),
            &Event::OrderState {
                origin: origin.to_owned(),
                account: account.to_owned(),
                asset: usd(),
                listing: kxka.clone(),
                order_id: "ex-1".to_owned(),
                client_order_id: "cid-with-ticker".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: Q::zero(),
                qty: qty.clone(),
                filled: Some(Q::zero()),
                terminal: false,
                status: "resting".to_owned(),
            },
        );
        let ord1 = &f1.view.account(origin, account, &usd()).expect("ledger").orders["ex-1"];
        assert!(ord1.listing == kxka && ord1.limit == limit && ord1.intent == OrderIntent::BuyShort);
        assert_eq!(f1.view.unreserved_orders().count(), 0);

        // Positive 2: Kalshi V2 resting ack with empty ticker + limit 0 binds identically.
        let mut f2 = setup("cid-empty-ticker", OrderIntent::SellLong, true);
        f2.apply(
            4,
            st(4),
            &Event::OrderState {
                origin: origin.to_owned(),
                account: account.to_owned(),
                asset: usd(),
                listing: Agreement::of(Scoped::of(b"kalshi market", b"")),
                order_id: "ex-2".to_owned(),
                client_order_id: "cid-empty-ticker".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: Q::zero(),
                qty: qty.clone(),
                filled: Some(Q::zero()),
                terminal: false,
                status: "resting".to_owned(),
            },
        );
        let ord2 = &f2.view.account(origin, account, &usd()).expect("ledger").orders["ex-2"];
        assert!(ord2.listing == kxka && ord2.limit == limit && ord2.intent == OrderIntent::SellLong);
        assert_eq!(f2.view.unreserved_orders().count(), 0);

        // Adversarial 1: conflicting ticker (`OTHER` != `KXKA`) MUST NOT inherit WAL terms and
        // MUST surface as an unreserved order (fail closed!).
        let mut f_bad_ticker = setup("cid-bad-ticker", OrderIntent::BuyLong, true);
        f_bad_ticker.apply(
            4,
            st(4),
            &Event::OrderState {
                origin: origin.to_owned(),
                account: account.to_owned(),
                asset: usd(),
                listing: other,
                order_id: "ex-bad-1".to_owned(),
                client_order_id: "cid-bad-ticker".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: Q::zero(),
                qty: qty.clone(),
                filled: Some(Q::zero()),
                terminal: false,
                status: "resting".to_owned(),
            },
        );
        assert_eq!(f_bad_ticker.view.unreserved_orders().count(), 1);

        // Adversarial 2: pre-Accepted count-only ack MUST fail closed (unreserved order).
        let mut f_unaccepted = setup("cid-unaccepted", OrderIntent::BuyLong, false);
        f_unaccepted.apply(
            4,
            st(4),
            &Event::OrderState {
                origin: origin.to_owned(),
                account: account.to_owned(),
                asset: usd(),
                listing: kxka,
                order_id: "ex-bad-2".to_owned(),
                client_order_id: "cid-unaccepted".to_owned(),
                side: Side::Buy,
                intent: OrderIntent::BuyLong,
                limit: Q::zero(),
                qty,
                filled: Some(Q::zero()),
                terminal: false,
                status: "resting".to_owned(),
            },
        );
        assert_eq!(f_unaccepted.view.unreserved_orders().count(), 1);
    }

    #[test]
    fn repeated_unchanged_lifecycle_signal_preserves_custody_binding_while_status_change_invalidates() {
        let mut f = crate::Folded::default();
        let origin = "polymarket-us";
        let account = "acct-1";
        let listing = Agreement::of(Scoped::of(b"polymarket-us market", b"mkt-1"));
        let at = |n: u64| Stamp { monotonic_ns: n, wall_ns: n };
        let clock = exact::name::Clock::of(Scoped::of(b"clock", b"polymarket-us"));
        let nanos = exact::instant::Precision::of(PosMag::from_u64(1).expect("nonzero"));
        let utc = |ns: u64| {
            UtcInstant::on(
                clock.clone(),
                exact::num::Int::Of {
                    sign: Sign::Pos,
                    mag: PosMag::from_u64(ns).expect("nonzero"),
                },
                nanos.clone(),
            )
        };
        f.apply(
            1,
            at(1),
            &Event::LifecycleSignal {
                origin: origin.to_owned(),
                target: listing.clone(),
                kind: LifecycleKind::Activated,
                detail: "MARKET_STATE_OPEN".to_owned(),
                effective_at: Some(utc(1_700_000_000_000_000_000)),
            },
        );
        let binding = f.view.bind_custody(origin, account, std::slice::from_ref(&listing), None);
        let validity = CustodyBinding::subscribe(std::iter::once(&binding));
        assert!(validity.current());
        // A repeated Activated signal with only a fresh `effective_at` (e.g. PMUS ws/markets
        // `transactTime` on every book tick) must NOT invalidate the listing's custody binding.
        f.apply(
            2,
            at(2),
            &Event::LifecycleSignal {
                origin: origin.to_owned(),
                target: listing.clone(),
                kind: LifecycleKind::Activated,
                detail: "MARKET_STATE_OPEN".to_owned(),
                effective_at: Some(utc(1_700_000_005_000_000_000)),
            },
        );
        assert!(
            validity.current(),
            "unchanged lifecycle state with fresh timestamp must keep custody binding valid"
        );
        // An actual lifecycle transition (Activated -> Halted) MUST invalidate immediately.
        f.apply(
            3,
            at(3),
            &Event::LifecycleSignal {
                origin: origin.to_owned(),
                target: listing,
                kind: LifecycleKind::Halted,
                detail: "MARKET_STATE_HALTED".to_owned(),
                effective_at: Some(utc(1_700_000_006_000_000_000)),
            },
        );
        assert!(
            !validity.current(),
            "lifecycle state change must invalidate custody binding immediately"
        );
    }

    #[test]
    fn semantic_guard_digest_ignores_subset_and_reordered_restatements_but_refuses_rule_edits() {
        use crate::encoding::Encoded as _;
        use exact::schema::{Param, ParamValue};
        use exact::text::Text;
        let listing = Agreement::of(Scoped::of(b"kalshi market", b"MK-SEM-1"));
        let source = Source::of(Scoped::of(b"kalshi source", b"kalshi_rulebook"));
        let param = |k: &[u8], v: &[u8]| Param {
            quantity: Quantity::of(Scoped::of(b"parameter", k)),
            value: ParamValue::Inline {
                source: source.clone(),
                text: Text::from_bytes(v),
            },
        };
        let full = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: source.clone(),
            params: vec![
                param(b"rules_primary", b"yes if x >= 100"),
                param(b"title", b"Market 100"),
            ],
            legs: Vec::new(),
        };
        let subset = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: source.clone(),
            params: vec![param(b"title", b"Market 100")],
            legs: Vec::new(),
        };
        let reordered = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: source.clone(),
            params: vec![
                param(b"title", b"Market 100"),
                param(b"rules_primary", b"yes if x >= 100"),
            ],
            legs: Vec::new(),
        };
        let mutated = Event::ListingDeclared {
            listing: listing.clone(),
            constituting_source: source.clone(),
            params: vec![param(b"rules_primary", b"yes if x >= 105")],
            legs: Vec::new(),
        };
        let (decl_key, full_sem) = full.semantic_guard_digest().expect("full semantic digest");
        assert_eq!(
            reordered.semantic_guard_digest().expect("reordered digest").1,
            full_sem,
            "param reordering must yield identical semantic_guard_digest"
        );

        let stamp = |cut: u64| Stamp { wall_ns: cut * 1000, monotonic_ns: cut * 1000 };
        let mut applied_all = View::default();
        let mut elided = View::default();
        applied_all.apply_ledger(1, stamp(1), &full);
        elided.apply_ledger(1, stamp(1), &full);
        // Settle the one-shot initial `compact_names` threshold sweep on a fresh View.
        let settle_clock = Event::ClockReading {
            authority: exact::name::Party::of(Scoped::of(b"clock", b"ntp")),
            server_utc: crate::terms::utc_from_wall_ns(2_000),
            offset_ns: Some(0),
            uncertainty_ns: Some(100),
        };
        applied_all.apply_ledger(2, stamp(2), &settle_clock);
        elided.apply_ledger(2, stamp(2), &settle_clock);
        assert_eq!(applied_all.semantic_declared(&decl_key), Some(full_sem));

        // Partial subset and reordered restatements are both detected as unchanged declarations,
        // leave `semantic_declared` intact, and preserve bit-exact `View::encode()` parity.
        assert!(applied_all.is_unchanged_declaration(3, &subset));
        assert!(applied_all.is_unchanged_declaration(4, &reordered));
        applied_all.apply_ledger(3, stamp(3), &subset);
        applied_all.apply_ledger(4, stamp(4), &reordered);
        elided.advance_clock(4, stamp(4));
        assert_eq!(applied_all.semantic_declared(&decl_key), Some(full_sem));
        let guard = crate::SemanticGuard {
            declarations: vec![(decl_key.clone(), full_sem)],
            open_listings: vec![scoped_key(listing.id())],
            sources: Vec::new(),
            valid_until_ns: Some(100_000),
            sem_gens: Vec::new(),
        };
        assert_eq!(applied_all.check_semantic_guard(&guard, 5_000), Ok(()));
        let (mut b1, mut b2) = (Vec::new(), Vec::new());
        applied_all.encode(&mut b1);
        elided.encode(&mut b2);
        assert_eq!(b1, b2, "eliding subset/reordered restatements must match apply_ledger byte-for-byte");

        // Checkpoint decode leaves `derived semantic_declared` empty, yet `semantic_declared` and
        // `check_semantic_guard` derive the exact same digest on demand with zero schema change.
        let restored: View = crate::encoding::decode_all(&b1).expect("decode View checkpoint");
        assert_eq!(restored.semantic_declared(&decl_key), Some(full_sem));
        assert_eq!(restored.check_semantic_guard(&guard, 5_000), Ok(()));

        // Adversarial: real governing rule edit MUST fail `is_unchanged_declaration` and fail
        // `check_semantic_guard` closed with `semantic_guard_declaration_changed`.
        assert!(!applied_all.is_unchanged_declaration(5, &mutated));
        applied_all.apply_ledger(5, stamp(5), &mutated);
        assert_eq!(
            applied_all.check_semantic_guard(&guard, 5_000),
            Err("semantic_guard_declaration_changed")
        );

        // Disjoint partial AgreementTerms (`rest/incentives` instrument_state + `ws/markets`
        // quote_currency) must converge to the exact same merged `semantic_declared` digest
        // regardless of arrival order, and subsequent partial ticks must leave it invariant.
        let ag_a = Event::AgreementTerms {
            agreement: listing.clone(),
            params: vec![param(b"instrument_state", b"OPEN")],
        };
        let ag_b = Event::AgreementTerms {
            agreement: listing.clone(),
            params: vec![param(b"quote_currency", b"USD")],
        };
        let ag_both = Event::AgreementTerms {
            agreement: listing.clone(),
            params: vec![
                param(b"instrument_state", b"OPEN"),
                param(b"quote_currency", b"USD"),
            ],
        };
        let (ag_key, expected_merged) = ag_both.semantic_guard_digest().expect("merged digest");
        let mut order_ab = View::default();
        order_ab.apply_ledger(1, stamp(1), &ag_a);
        order_ab.apply_ledger(2, stamp(2), &ag_b);
        order_ab.apply_ledger(3, stamp(3), &ag_b); // repeated ws/markets tick
        let mut order_ba = View::default();
        order_ba.apply_ledger(1, stamp(1), &ag_b);
        order_ba.apply_ledger(2, stamp(2), &ag_a);
        order_ba.apply_ledger(3, stamp(3), &ag_a); // repeated rest/incentives poll
        assert_eq!(order_ab.semantic_declared(&ag_key), Some(expected_merged));
        assert_eq!(order_ba.semantic_declared(&ag_key), Some(expected_merged));
        let mut ag_bytes = Vec::new();
        order_ab.encode(&mut ag_bytes);
        let restored_ag: View = crate::encoding::decode_all(&ag_bytes).expect("decode agreement View");
        assert_eq!(restored_ag.semantic_declared(&ag_key), Some(expected_merged));

        // StandingDeclaration mirrors View's exact merged digest bit-for-bit.
        let (sd_key, mut sd) = crate::StandingDeclaration::from_event(&ag_a).expect("sd");
        assert_eq!(sd_key, ag_key);
        assert!(sd.merge_event(&ag_b));
        assert!(!sd.merge_event(&ag_b));
        assert_eq!(sd.digest(), expected_merged);
    }
}

// ---- The byte form of this module's state (`view::encoding`), which the fold's snapshot is
// made of. Each statement is checked against its type: a field or variant added and not
// stated here stops the build at the statement that lacks it.
crate::encoding::record!(PositionRecord { origin, account, asset, listing, qty, basis, realized_pnl, unrealized_pnl, cut, stamp });
crate::encoding::record!(RfqRecord { origin, listing, rfq_id, action, side, qty, price, details, last_seen_cut, last_seen_wall_ns, cut, stamp });
crate::encoding::record!(AgreementEntry { params, records });
crate::encoding::record!(PayoutFix { listing, value, unit, basis, label, preliminary, disputed, stated_underlying, record, stamp });
crate::encoding::record!(StreamTickState { party, quantity, stream_label, value, unit, valid_at, stamp, cut });
crate::encoding::record!(ReleaseRevision { revision_seq, value, unit, published_at, valid_at, stamp, cut });
crate::encoding::record!(OfficialReleaseState { party, quantity, period, first_print, latest_value, unit, valid_at, revisions, stamp, cut });
crate::encoding::record!(LifecycleRecord { origin, target, kind, detail, effective_at, stamp, cut });
crate::encoding::record!(ClockTruth { authority, server_utc, offset_ns, uncertainty_ns, stamp, cut });
crate::encoding::record!(PostingRecord { posting_id, amount, kind, effective_at, cut, order });
crate::encoding::record!(CashAttested { total_cash, available, hold, as_of, includes, received_wall_ns });
crate::encoding::record!(FillRecord { trade_id, order_id, listing, side, intent, price, qty, fee, cut });
crate::encoding::record!(OrderRecord { order_id, client_order_id, listing, side, intent, limit, qty, filled, stated_filled_lower_bound, terminal, status, cut });
crate::encoding::record!(SettlementClaimRecord { occurrence_id, record_id, posting_id, listing, before_quantity, after_quantity, yes_payout, no_payout, resolution_side, effective_at, stated_cash_amount, received_cut, bound_yes_claim, bound_no_claim, applied_cash });
crate::encoding::record!(OrderCancellationRecord { order_id, client_order_id, canceled_quantity, effective_at, source, received_cut });
crate::encoding::record!(PositionLedger { listing, postings, received, attestation });
crate::encoding::record!(AccountPositions { positions, inventory, inventory_cut, snapshots, latest_posting_cut, last_quantity_change, execution_span, conflicts, posting_terms, occurrences, occurrence_sources, posting_inputs, evidence_cut, published_posting_terms, postings_held, attestations_held, law });
crate::encoding::record!(PostingEvidence { occurrence_id, term_id, order_id });
crate::encoding::record!(AccountLedger { origin, account, asset, postings, fills, orders, live_orders, order_cancellations, attested_total_cash, last_total_change, attested_available, attested_hold, attested_net_liquidation, attested_cut, attested_stamp, available_cut, available_stamp, hold_cut, hold_stamp, net_liquidation_cut, net_liquidation_stamp, attestation_sources, cash_attestations, conflicts, posting_terms, occurrences, occurrence_sources, posting_inputs, evidence_cut, published_posting_terms, settlement_claims, order_fee_inputs, execution_postings, separate_commissions, physical_fills, wallet_legs, recourse, law, claims });
crate::encoding::record!(CashLaw { seen, stale, has_conflicts, custody, clock, clock_read, orders, own, received, first, opening, after, through, explained, stopped, last, figure, never, checked, key_counts, duplicate_keys, key_failures, term_failures, by_order, by_trade, by_occurrence, by_term, by_agreement, by_code, unapplied_claims, derived; derived changed });
crate::encoding::record!(ClockBound { custody_wall_ns, bound_ns });
crate::encoding::record!(SourceRevision { version, version_tag, published_at, effective_at, observed_at, observed_cut, record, supersedes, content_type, body, body_len, body_stored });
crate::encoding::record!(NormativeConflict { source, competing, detected_cut });
crate::encoding::record!(SourceArchiveUnavailable { status_code, detail, observed_utc, observed_cut });
crate::encoding::record!(SourceLineage { source, revisions, active_index, conflicts, unavailable });
crate::encoding::record!(WordState { acting, started_cut, custody });
crate::encoding::record!(Reserve { client_order_id, origin, account, asset, worst_debit, original_debit, worst_loss, order_intent, listing, body_sha256, body_bytes, governing_term_sources, dispatch_status, terminal_filled_cut });
crate::encoding::record!(OrderPostingClosure { asset, posting_ids, remaining_debit });
crate::encoding::record!(ForecastRecord { cut, model_training_cut, listing, probabilities, stamp });
crate::encoding::record!(View { cut, session_start, declared, decision_receipt, last_stamp, names, listings, listing_codes, agreements, account_terms, keeper_reports, account_lifecycles, venue_terms, structural_venue_terms, venue_term_records, rfqs, quotes, liquidity_reservations, liquidity_reservation_conflicts, liquidity_dispatches, origin_epoch, maintenance_active, payout_fixes, official_releases, observations, lifecycle_signals, clock_truths, accounts, account_positions, source_lineages, account_evidence_lineages, word, open_reserves, order_posting_closures, recoveries, order_id_to_client, order_addresses, released_zero_fill_reserves, committed_filled_loss, forecasts, history_revisions, account_changes, retirement, pinned, open_sets, custody_only; derived cash_readers, term_changes, funding_index, depth_events, deliveries, bindings, adoption, reservation_index, reserve_notices, rfq_deadlines, structural_terms_cache, reward_specs_cache, semantic_declared });
crate::encoding::record!(OpenSet { members, completed, closed });
