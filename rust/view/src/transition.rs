//! What one receipt did to the world state, as data.
//!
//! The process that reads the wire decodes a frame once and folds it. Every call that fold made
//! into [`View`] is one [`Op`], in the order it was made, and the receipt's [`Transition`] is that
//! list. Applying the same transitions in the same order to an empty `View` gives the same
//! `View`: a follower in another process holds the world state without decoding anything.
//!
//! An op is a literal call, not a summary of one. Two events applied at one cut are two ops, a
//! call that failed is still an op (a follower makes the same call on the same state and gets
//! the same refusal), and a receipt that changed nothing but the clock is one `Advance`.

use std::sync::Arc;

use exact::amount::Rounding;
use exact::name::{Agreement, Party, Quantity};
use exact::num::{Cmp, PosQ, Sign, Q};
use exact::schema::{BookExtent, Side, SourceVersion};

use crate::custody::Pinned;
use crate::liquidity::RecordedLiquidityReservation;
use crate::release::Observation;
use crate::state::keeper::Delivery;
use crate::{Event, OrderIntent, ReserveKey, Stamp, View};

/// The economic decision an order's intent cites: the menu of acts it was chosen from (the
/// digest of the menu's encoding), which alternative of that menu this order is, and the state
/// it was decided on, by its cut and the bus chain's digest through that cut
/// (`intake::bus::Published::chain`, which a follower sees with every step). Capture admits the
/// order only at a cut at or after the decision's; the order audit holds `chain` to the tape's
/// own chain at `cut`.
#[derive(Clone, PartialEq, Eq)]
pub struct DecisionRef {
    pub menu: [u8; 32],
    pub alternative: u64,
    pub chain: [u8; 32],
    pub cut: u64,
}

/// What signal a [`QuoteGuard`] watches on the market lane: either a book cell (best bid/ask and
/// retirement/halt) or a published observation stream (`Event::StreamTick`).
#[derive(Clone, PartialEq, Eq)]
pub enum GuardSource {
    /// Market cell: triggers cancel if `best_bid < low`, `best_ask > high`, or the book retires/halts.
    Book { origin: String, listing: Agreement },
    /// Published stream (`Event::StreamTick` matching `(party, quantity)`): triggers cancel if
    /// `value < low` or `value > high`.
    Stream { party: Party, quantity: Quantity },
}

/// Fast-path cancel guard attached to a resting order at submission time. Evaluated on the market
/// lane without reading the ledger fold; breaching `[low, high]` fires a cancel straight to the
/// order boundary.
#[derive(Clone, PartialEq, Eq)]
pub struct QuoteGuard {
    pub source: GuardSource,
    /// Inclusive lower bound; `None` leaves the lower side unguarded.
    pub low: Option<Q>,
    /// Inclusive upper bound; `None` leaves the upper side unguarded.
    pub high: Option<Q>,
}

/// Wire-speed semantic validity region attached to an [`OrderRequest`] (`CONSTITUTION.md` §6.3):
/// verified pre-send in `capture::orders` and watched continuously on the catalog/market lane in
/// `intake::guards::GuardBook` while the order rests. Any breach aborts pre-send or cancels the
/// resting order immediately without waiting on downstream pricing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SemanticGuard {
    /// Canonical declaration keys (`declaration_key(b'L' | b'A', scoped)`) bound to their exact
    /// 32-byte declaration digests (`View::last_declared`) at valuation. Any declaration change on
    /// a watched listing or ancestor breaches immediately.
    pub declarations: Vec<(Vec<u8>, [u8; 32])>,
    /// Listing keys (`(registry, code)`) that must remain open and undetermined (no
    /// `Determination`, `SettlementFinalized`, retirement, or non-open `LifecycleSignal`).
    pub open_listings: Vec<crate::Key>,
    /// Bound governing-document sources (`(registry, code)`) with their expected SHA-256 content
    /// digests. A `SourceServed` with a different digest or `SourceUnavailable` breaches immediately.
    pub sources: Vec<(crate::Key, [u8; 32])>,
    /// Exclusive wall-clock validity ceiling in nanoseconds (`min(trading_close, next
    /// ContractSpec / TradingClose boundary)`). `None` leaves wall-clock ceiling unguarded.
    pub valid_until_ns: Option<u64>,
    /// Relational System One semantic generation expectations (`(key_hash, state_digest)`) checked
    /// lock-free against the catalog's SHM `SemGen` table for cross-claim $\Gamma$ refutations.
    pub sem_gens: Vec<(u64, u64)>,
}

impl SemanticGuard {
    pub fn is_empty(&self) -> bool {
        self.declarations.is_empty()
            && self.open_listings.is_empty()
            && self.sources.is_empty()
            && self.valid_until_ns.is_none()
            && self.sem_gens.is_empty()
    }
}

/// A market observation used to exercise a conditional order. Reads are in
/// guard order, followed by the target book for an immediate entry. The cut
/// is exclusive. A cell sequence identifies a complete publication within
/// one run and slot. Age and validity are evaluated on the monotonic clock.
#[derive(Clone, PartialEq, Eq)]
pub struct MarketRead {
    pub source: GuardSource,
    /// The declared stream label for series, absent for books.
    pub stream_label: Option<String>,
    pub run: u64,
    pub slot: u32,
    pub cell_sequence: u64,
    pub epoch: Option<u64>,
    pub stream_id: Option<u64>,
    pub generation: u64,
    pub version: [u8; 32],
    pub cut: u64,
    pub stamp: Stamp,
    pub valid_ns: Option<u64>,
    pub max_age_ns: u64,
}

impl MarketRead {
    /// Commit the ordered sources, epochs, versions and maximum ages.
    /// Sequence, cut and observation times arrive when the grant is exercised.
    pub fn commitment(reads: &[Self]) -> [u8; 32] {
        use crate::encoding::Encoded;
        use sha2::{Digest, Sha256};

        let mut fixed = reads.to_vec();
        for read in &mut fixed {
            read.cell_sequence = 0;
            read.cut = 0;
            read.stamp = Stamp { wall_ns: 0, monotonic_ns: 0 };
            read.valid_ns = None;
        }
        let mut bytes = Vec::new();
        fixed.encode(&mut bytes);
        Sha256::digest(bytes).into()
    }
}

/// Exercise a conditional grant with one read per guard, then the
/// target book for an immediate entry, in publication order.
#[derive(Clone, PartialEq, Eq)]
pub struct Exercise {
    pub request: OrderRequest,
    pub reads: Vec<MarketRead>,
}

/// Parent IOC order that must reach a confirmed terminal fill on custody before
/// this contingent child order fires. When the parent fills partially, the child
/// scales strictly downward onto `child_lot` via [`scale_contingent_quantity`].
#[derive(Clone, PartialEq, Eq)]
pub struct ContingentParent {
    pub client_order_id: String,
    pub origin: String,
    pub account: Option<String>,
    /// Parent's authorized total quantity (`> 0`).
    pub parent_quantity: Q,
    /// Child's least-fill grid for downward lot rounding on partial parent fills.
    pub child_lot: PosQ,
}

/// Terminal outcome of a parent IOC order observed on custody or transport.
#[derive(Clone, PartialEq, Eq)]
pub enum ParentFillOutcome {
    /// Parent reached terminal state with confirmed cumulative filled quantity `filled` (may be 0).
    Terminal { filled: Q },
    /// Parent was rejected before reaching the book (0 filled).
    Rejected,
    /// Parent dispatch ended in wire uncertainty — contingent children must fail closed.
    Uncertain,
}

fn format_mag_ascii(m: &exact::num::Mag) -> String {
    if m.is_zero() {
        return "0".to_owned();
    }
    // classified(wire_fact): base-10 decimal radix for exact rational formatting
    let ten = exact::num::PosMag::from_u64(10).expect("positive radix");
    let mut digits = Vec::new();
    let mut cur = m.clone();
    while !cur.is_zero() {
        let dr = cur.div_rem(&ten);
        let d = match dr.rem {
            exact::num::Mag::Small { value } => u8::try_from(value).expect("digit fits u8"),
            exact::num::Mag::Wide { .. } => unreachable!("mod 10 fits u64"),
        };
        digits.push(b'0' + d);
        cur = dr.quot;
    }
    digits.reverse();
    String::from_utf8(digits).expect("ascii digits")
}

/// Format an exact rational `Q` canonically as `"0"`, `"n"`, `"-n"`, `"n/d"`, or `"-n/d"`.
pub fn format_q_ratio(q: &Q) -> String {
    let Q::Of { sign, size } = q else {
        return "0".to_owned();
    };
    let mut out = format_mag_ascii(size.numer().as_mag());
    if *sign == Sign::Neg {
        out.insert(0, '-');
    }
    if !size.denom().is_one() {
        out.push('/');
        out.push_str(&format_mag_ascii(size.denom().as_mag()));
    }
    out
}

/// Parse a canonical rational string emitted by [`format_q_ratio`] (or plain decimal).
pub fn parse_q_ratio(raw: &str) -> Option<Q> {
    if let Some((n_str, d_str)) = raw.split_once('/') {
        let num = exact::decimal::read(n_str.as_bytes(), exact::decimal::Exponents::None)?;
        let den = exact::decimal::read(d_str.as_bytes(), exact::decimal::Exponents::None)?;
        let Q::Of { sign: Sign::Pos, size: den_pos } = den else {
            return None;
        };
        return Some(num.over(Sign::Pos, &den_pos));
    }
    exact::decimal::read(raw.as_bytes(), exact::decimal::Exponents::None)
}

/// Scale a contingent child's authorized quantity strictly downward to match its
/// parent's confirmed filled quantity (`floor_to_lot(authorized * min(filled, parent) / parent)`).
/// Returns `None` when any input is non-positive or the rounded result is zero.
pub fn scale_contingent_quantity(
    authorized_qty: &Q,
    parent_qty: &Q,
    parent_filled: &Q,
    child_lot: &PosQ,
) -> Option<Q> {
    if !authorized_qty.is_positive() || !parent_qty.is_positive() || !parent_filled.is_positive() {
        return None;
    }
    let Q::Of { sign: Sign::Pos, size: parent_pos } = parent_qty else {
        return None;
    };
    let capped = parent_filled.min(parent_qty);
    let scaled_exact = authorized_qty.mul(&capped).over(Sign::Pos, parent_pos);
    let lots = Rounding::Down.apply(&PosQ::one(), &scaled_exact.over(Sign::Pos, child_lot));
    let scaled = lots.mul(&child_lot.to_q());
    if scaled.is_positive() && scaled.compare(authorized_qty) != Cmp::Greater {
        Some(scaled)
    } else {
        None
    }
}

/// An order as its decider asks for it on capture's submission socket: what to do at a venue,
/// by when, and the decision it comes from. It names no venue path and carries no venue body:
/// capture writes the venue's wire from the venue's own declared terms, and reserves the worst
/// debit those terms give it. [`Op::OrderEntered`] publishes the same fields back when the
/// order's intent is on the tape, joined by `client_order_id`.
#[derive(Clone, PartialEq, Eq)]
pub struct OrderRequest {
    pub client_order_id: String,
    pub origin: String,
    /// The account to act in, where the origin has more than one this desk acts in.
    pub account: Option<String>,
    pub act: Act,
    pub deadline_monotonic_ns: u64,
    /// Absent for an order no economic decision produced.
    pub decision: Option<DecisionRef>,
    /// Fast-path cancel guards checked on the market lane for resting quotes; empty for unguarded
    /// orders, takes, and cancels.
    pub guards: Vec<QuoteGuard>,
    /// When present, this order is held in `capture::orders` until the named parent IOC confirms
    /// filled on custody, then scaled strictly to the parent's confirmed fill before dispatch.
    pub contingent: Option<ContingentParent>,
    /// Wire-speed semantic validity region checked pre-send in `capture::orders` and continuously
    /// while resting in `intake::guards::GuardBook`; `None` for cancels and unguarded requests.
    pub semantic: Option<SemanticGuard>,
}

impl OrderRequest {
    /// A grant can require a listing before the condition is exercised.
    /// Preparing its evidence neither reserves cash nor consumes the grant.
    pub fn pin_target(&self) -> Option<(String, crate::Key)> {
        match &self.act {
            Act::Enter { listing, .. } | Act::RfqQuote { listing, .. } => {
                Some((self.origin.clone(), crate::scoped_key(listing.id())))
            }
            Act::Cancel { .. } => None,
        }
    }
}

/// What an [`OrderRequest`] asks the venue to do.
#[derive(Clone, PartialEq, Eq)]
pub enum Act {
    /// Enter a limit order: `quantity` of `listing` at `limit` or better.
    Enter {
        listing: Agreement,
        intent: OrderIntent,
        quantity: Q,
        limit: Q,
        /// What does not fill at once is cancelled.
        immediate: bool,
        /// The order may only rest: the venue refuses it if it would take.
        post_only: bool,
    },
    /// Cancel an order this desk entered, named by the id it was entered under.
    Cancel { client_order_id: String },
    /// Respond to the cited request. Native size, spending limit, fee
    /// treatment and leg selection come from its recorded invitation.
    RfqQuote {
        rfq_id: String,
        rfq_cut: u64,
        observed: Stamp,
        listing: Agreement,
        yes_bid: Q,
        no_bid: Q,
        rest_remainder: bool,
    },
}

/// One call the fold made into [`View`] while taking a receipt.
// `Apply` is both the largest variant and by far the most frequent (every book change is one),
// so it stays inline: boxing it would add an allocation to each of them.
#[allow(clippy::large_enum_variant)]
#[derive(Clone, PartialEq, Eq)]
pub enum Op {
    /// `View::advance`: the receipt moved the cut and clock and nothing else.
    Advance,
    /// `View::apply_delivery`. A governing body that the fold read from the blob store is carried
    /// here as its compact header (digest and length); whoever applies it reads the same blob.
    Apply {
        event: Event,
        sequenced: bool,
        sending_wall_ns: Option<u64>,
    },
    /// `View::retire_subscription`.
    RetireSubscription {
        origin: String,
        stream_id: u64,
        listing: Agreement,
        extent: BookExtent,
    },
    /// `View::retire_stream_books`.
    RetireStreamBooks { origin: String, stream_id: u64 },
    /// `View::retire_all_session_books`.
    RetireSessionBooks,
    /// `View::designate_account` at this receipt's cut.
    DesignateAccount { origin: String, account: String },
    /// `View::record_observation`.
    Observation(Arc<Observation>),
    /// `View::record_decision_receipt` at this receipt's cut.
    DecisionReceipt { valuation: u64 },
    /// `View::record_order_limit` at this receipt's cut, with everything the one decode of the
    /// order's wire body stated: an order of this desk as it was written to the write-ahead
    /// log, before any reply. `listing` is absent when the wire names a listing the view has
    /// not seen declared; `decision` is absent for an order no economic decision produced.
    OrderEntered {
        key: ReserveKey,
        listing: Option<Agreement>,
        side: Side,
        intent: OrderIntent,
        immediate: bool,
        post_only: bool,
        limit: Q,
        quantity: Q,
        decision: Option<DecisionRef>,
    },
    /// `View::record_liquidity_reservation`.
    LiquidityReservation {
        key: ReserveKey,
        reservation: RecordedLiquidityReservation,
        exercises: Vec<crate::state::QuoteExercise>,
    },
    /// `View::bind_entry` at this receipt's cut.
    BindEntry {
        key: ReserveKey,
        id: String,
        request: SourceVersion,
        reply: SourceVersion,
    },
    /// `View::retire_keeper_stream`.
    RetireKeeperStream { origin: String, stream: u64 },
    /// `View::record_keeper_delivery`.
    KeeperDelivery(Delivery),
    /// Custody completed every required account walk. This step commits the
    /// exclusive prefix and exact scoped keys before capture records their projection.
    HistoryCoverage { origin: String, through: u64, pins: [u8; 32] },
    /// Apply a custody certificate before retiring catalog listings it covers.
    CatalogRetention { proof: Box<crate::custody::CatalogRetention> },
    /// `View::record_history_revision`: a completed walk or whole statement of an account's
    /// history, by its stream (origin, account, channel) and identity, with the sources it was
    /// taken from.
    HistoryRevision {
        stream: (String, String, String),
        id: String,
        sources: Vec<SourceVersion>,
    },
    /// `View::pin_listing`: pin `agreement` (a listing or its parent agreement) so Plane 1
    /// Custody keeps its declaration, terms, lifecycle, determination, and settlement across both
    /// live folds and step replicas. `held` is what custody now holds of the listing a pin record
    /// names, on that listing's own op; the ops pinning its parent agreements hold none.
    PinListing {
        agreement: Agreement,
        held: Option<Pinned>,
    },
    /// `View::state_open_set`: a page of a walk whose endpoint states the venue's whole set of open
    /// listings (`states_whole_set`) states `stated` as members of that endpoint's set (`origin`,
    /// `channel`, `path`) at its cut. The walk's last page, marked complete, carries `completes`,
    /// the cut of the walk's first request: the set then holds no member last stated before it
    /// that the page does not list.
    OpenSet {
        origin: String,
        channel: String,
        path: String,
        stated: Vec<Agreement>,
        completes: Option<u64>,
    },
}

impl Op {
    /// The event this op applied, when it is an event application.
    pub fn event(&self) -> Option<&Event> {
        match self {
            Op::Apply { event, .. } => Some(event),
            Op::Advance
            | Op::RetireSubscription { .. }
            | Op::RetireStreamBooks { .. }
            | Op::RetireSessionBooks
            | Op::DesignateAccount { .. }
            | Op::Observation(_)
            | Op::DecisionReceipt { .. }
            | Op::OrderEntered { .. }
            | Op::LiquidityReservation { .. }
            | Op::BindEntry { .. }
            | Op::RetireKeeperStream { .. }
            | Op::KeeperDelivery(_)
            | Op::HistoryRevision { .. }
            | Op::HistoryCoverage { .. }
            | Op::CatalogRetention { .. }
            | Op::PinListing { .. }
            | Op::OpenSet { .. } => None,
        }
    }

    /// Whether the op writes only market state: a book, a top-of-book quote or the print count.
    /// Everything else writes ledger state (reference and custody). The two are disjoint, which
    /// is what lets a reader take the latest books from shared cells and its ledger from the
    /// ordered transitions.
    pub fn is_market(&self) -> bool {
        match self {
            Op::Apply { event, .. } => matches!(
                event,
                Event::BookSnapshot { .. } | Event::BookUpdates { .. } | Event::TradePrint { .. }
            ),
            Op::RetireSubscription { .. } => true,
            // Stream and session resets also retire ledger evidence.
            Op::RetireStreamBooks { .. }
            | Op::RetireSessionBooks
            | Op::Advance
            | Op::DesignateAccount { .. }
            | Op::Observation(_)
            | Op::DecisionReceipt { .. }
            | Op::OrderEntered { .. }
            | Op::LiquidityReservation { .. }
            | Op::BindEntry { .. }
            | Op::RetireKeeperStream { .. }
            | Op::KeeperDelivery(_)
            | Op::HistoryRevision { .. }
            | Op::HistoryCoverage { .. }
            | Op::CatalogRetention { .. }
            | Op::PinListing { .. }
            | Op::OpenSet { .. } => false,
        }
    }
}

/// Everything one receipt did to the world state.
#[derive(Clone, PartialEq, Eq)]
pub struct Transition {
    /// The receipt's sequence number: the cut every op was applied at.
    pub cut: u64,
    /// The receipt's arrival stamp.
    pub stamp: Stamp,
    pub ops: Vec<Op>,
}

impl Transition {
    /// The events this receipt applied, in the order they were applied.
    pub fn events(&self) -> impl Iterator<Item = &Event> {
        self.ops.iter().filter_map(Op::event)
    }
}

impl View {
    /// Make the call `op` records, at `cut` and `stamp`. A refusal by the call itself is part of
    /// the recorded history (the fold that produced the op got the same one), so it is not an
    /// error here.
    pub(crate) fn apply_op(&mut self, cut: u64, stamp: Stamp, op: &Op) {
        if let Op::OrderEntered { key, .. } | Op::BindEntry { key, .. }
            | Op::LiquidityReservation { key, .. } = op
        {
            self.depth_events.account(cut, &key.0, &key.1);
        }
        if let Op::KeeperDelivery(delivery) = op {
            self.depth_events.account(cut, &delivery.origin, &delivery.account);
        }
        if let Op::RetireKeeperStream { .. } = op {
            self.depth_events.funding(cut);
        }
        match op {
            Op::Advance => self.advance(cut, stamp),
            Op::Apply { event, .. } => self.apply_ledger(cut, stamp, event),
            Op::RetireSubscription { .. } => {}
            Op::RetireStreamBooks { origin, stream_id } => self.retire_stream_keeper(origin, *stream_id, cut),
            Op::RetireSessionBooks => self.retire_session(cut),
            Op::DesignateAccount { origin, account } => {
                self.designate_account(origin, account, cut)
            }
            Op::Observation(row) => {
                let _ = self.record_observation(Arc::clone(row));
            }
            Op::DecisionReceipt { valuation } => self.record_decision_receipt(cut, *valuation),
            Op::OrderEntered {
                key,
                listing,
                quantity,
                limit,
                ..
            } => {
                if let Some(listing) = listing {
                    self.pin_listing(listing);
                }
                let _ = self.record_order_limit(key.clone(), cut, quantity.clone(), limit.clone());
            }
            Op::LiquidityReservation { key, reservation, exercises } => {
                let _ = self.record_submission_rights(key.clone(), reservation.clone(), exercises.clone());
            }
            Op::BindEntry {
                key,
                id,
                request,
                reply,
            } => {
                let _ = self.bind_entry(key.clone(), id, request.clone(), reply.clone(), cut);
            }
            Op::RetireKeeperStream { origin, stream } => self.retire_keeper_stream(origin, *stream),
            Op::KeeperDelivery(delivery) => self.record_keeper_delivery(delivery.clone()),
            Op::HistoryRevision { stream, id, sources } => {
                self.record_history_revision(stream.clone(), id.clone(), sources.clone())
            }
            Op::HistoryCoverage { origin, through, pins } => {
                self.record_coverage(cut, origin, *through, *pins);
            }
            Op::CatalogRetention { proof } => {
                self.advance(cut, stamp);
                self.apply_retention(cut, proof);
            }
            Op::PinListing { agreement, held } => {
                self.advance(cut, stamp);
                self.pin_listing(agreement);
                if let Some(held) = held {
                    self.hold_pin(held);
                }
            }
            Op::OpenSet {
                origin,
                channel,
                path,
                stated,
                completes,
            } => {
                self.advance(cut, stamp);
                self.state_open_set(origin, channel, path, stated, *completes, cut);
            }
        }
    }

}
