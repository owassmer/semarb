//! Orders a venue's rules would have accepted on an observed book, and what
//! the tape shows became of each: how much of it the book standing at each
//! delay, or a later trade, would have filled, what that execution posts in
//! cash under the venue's terms, what closing it into the displayed depth
//! would return, and how its listing settled. The desk's own orders are rows
//! of the same types, labelled by the venue's fills.
//!
//! At each change of a book (full L2 depth or top-of-book quote where no full
//! book is subscribed), each side and mode issues its best limit (`one_in = 1`,
//! `inclusion_prob = 1`), and one limit behind the best drawn with a stated
//! exact rational chance (`inclusion_prob = 1 / one_in`), so every limit on
//! the ladder is issued with a known probability and none is left out by its
//! depth. An immediate order of any other limit or size on that cut is not
//! lost by this: its fill at a delay is a function of the book standing at
//! that delay, which the delay's mark carries whole.
//!
//! An observed trade through a resting price is not our fill. A gap is not a
//! negative observation. Time is the local monotonic receipt clock; the delay
//! to a venue is the measured route, never a publisher timestamp.
pub mod bound;
pub mod cash;
mod checkpoint;
pub mod latency;
mod table;
#[cfg(test)]
pub(crate) mod tests;

pub use table::{Cell, Table};

use cash::Venue;
use exact::{
    name::Agreement,
    num::{Cmp, Mag, PosMag, PosQ, Sign, Q},
    schema::{BookExtent, BookLevel, Side},
};
use intake::{admission::LimitMode, order_wire::format_ratio};
use latency::Routes;
use reading::outcome::{Award, Compiler};
use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    ops::Bound,
    sync::Arc,
};
use tape::clock::Stamp;
use view::{
    scoped_key, DispatchOutcome, Event, Folded, Key, LifecycleKind, Op, ResolvedVenueTerms,
    SocketBook, TermRole, Top, Transition, View,
};

/// One digest over the concatenated fields.
#[derive(Clone, Default)]
pub(crate) struct Sha256(sha2::Sha256);
impl Sha256 {
    pub(crate) fn new() -> Self {
        Self::default()
    }
    pub(crate) fn update(&mut self, bytes: impl AsRef<[u8]>) {
        sha2::Digest::update(&mut self.0, bytes)
    }
    pub(crate) fn finalize(self) -> [u8; 32] {
        sha2::Digest::finalize(self.0).into()
    }
}

pub type ActionId = [u8; 32];
pub type LabelId = [u8; 32];
#[derive(Clone)]
pub enum Source {
    Counterfactual,
    /// Counterfactual leg belonging to a live executable single- or multi-leg (`K >= 1`) joint
    /// candidate at `cut`, carrying a deterministic per-leg `scope_tag` so its `ActionId` never
    /// collides with single-leg counterfactual trials issued on the same book and cut.
    CounterfactualJoint {
        scope_tag: u64,
    },
    /// An order the desk wrote to its write-ahead log, named by the client
    /// order id it was written under, with the decision it cites where a
    /// decision produced it. A first-contact order cites none.
    Own {
        decision: Option<view::DecisionRef>,
        client: String,
    },
}
#[derive(Clone)]
pub struct Action {
    pub cut: u64,
    pub at: Stamp,
    pub origin: String,
    pub listing: Key,
    pub side: Side,
    pub mode: LimitMode,
    pub limit: Q,
    pub quantity: Q,
    pub book_seq: u64,
    pub arrival_ns: Option<u64>,
    pub source: Source,
    // Smaller sizes are nested thresholds on this same observation, not trials.
    pub lot: PosQ,
    pub first_lots: Q,
    pub last_lots: Q,
    /// Every delay this action is labelled at, ascending: the registered
    /// horizons and, where the route to its origin has been measured, the
    /// arrival delay. Known at issue, before any outcome.
    pub horizons: Arc<[u64]>,
    /// The chance this limit was issued with: one in this many (`1` for the
    /// best limit of its side and for the desk's own order; `doublings * places`
    /// for the dyadic-octave interior draw).
    pub one_in: u64,
    /// Exact rational inclusion probability `1 / one_in` in `(0, 1]`, for
    /// unbiased Horvitz-Thompson inverse-probability weighting.
    pub inclusion_prob: Q,
}
pub(crate) fn field(h: &mut Sha256, x: &[u8]) {
    h.update(x.len().to_le_bytes());
    h.update(x)
}
fn inclusion_probability(one_in: u64) -> Result<Q, String> {
    if one_in == 0 {
        return Err("zero inclusion denominator".into());
    }
    proposer::qmath::q_div(&Q::one(), &Q::from_u64(one_in)).map_err(|e| e.to_string())
}
impl Action {
    pub fn id(&self) -> ActionId {
        let mut h = Sha256::new();
        h.update(b"observable order v1");
        for n in [
            self.cut,
            self.at.wall_ns,
            self.at.monotonic_ns,
            self.book_seq,
            self.one_in,
        ] {
            h.update(n.to_le_bytes())
        }
        h.update([u8::from(self.arrival_ns.is_some())]);
        if let Some(n) = self.arrival_ns {
            h.update(n.to_le_bytes())
        }
        for bytes in [self.origin.as_bytes(), &self.listing.0, &self.listing.1] {
            field(&mut h, bytes)
        }
        h.update([
            u8::from(self.side == Side::Buy),
            u8::from(self.mode.immediate()),
            u8::from(self.mode.post_only),
        ]);
        for q in [
            &self.limit,
            &self.quantity,
            &self.lot.to_q(),
            &self.first_lots,
            &self.last_lots,
        ] {
            field(&mut h, format_ratio(q).as_bytes())
        }
        match &self.source {
            Source::Counterfactual => h.update([0]),
            Source::CounterfactualJoint { scope_tag } => {
                // classified(wire_fact): domain tag 3 for CounterfactualJoint in ActionId hash
                h.update([3]);
                h.update(scope_tag.to_le_bytes());
            }
            Source::Own {
                decision: Some(decision),
                client,
            } => {
                h.update([1]);
                h.update(decision.menu);
                h.update(decision.alternative.to_le_bytes());
                h.update(decision.chain);
                h.update(decision.cut.to_le_bytes());
                field(&mut h, client.as_bytes());
            }
            Source::Own {
                decision: None,
                client,
            } => {
                // classified(wire_fact): domain tag 2 for Source::Own without DecisionKey in ActionId hash
                h.update([2]);
                field(&mut h, client.as_bytes());
            }
        }
        h.finalize()
    }
}
#[derive(Clone)]
pub struct Baseline {
    pub bid: Option<Q>,
    pub ask: Option<Q>,
    pub last_print: Option<Q>,
}
#[derive(Clone, Copy)]
pub enum Basis {
    /// The book an immediate order would have met on arriving at the delay.
    Displayed {
        book_seq: u64,
    },
    TradedThrough {
        print_seq: Option<u64>,
    },
    /// The venue's own report on the desk's own order: its latest fill, or
    /// none yet.
    Venue {
        fill_seq: Option<u64>,
    },
}
#[derive(Clone)]
pub enum Kind {
    Fill {
        filled: Q,
        basis: Basis,
        /// Signed cash the filled quantity posts after the venue's fees:
        /// negative is paid. Absent when the venue's terms did not resolve.
        cash: Option<Q>,
    },
    Markout {
        bid: Option<Q>,
        ask: Option<Q>,
        bids: Arc<[BookLevel]>,
        asks: Arc<[BookLevel]>,
        book_seq: u64,
        /// Signed cash from closing the quantity filled by this delay into
        /// the displayed opposite depth, after fees. Absent when nothing
        /// filled or the depth does not cover it.
        exit: Option<Q>,
    },
    Settled {
        outcome: Key,
        grade: String,
        /// The fix in its own unit, as the venue stated it.
        pay: Q,
        /// What the listing's cited settlement terms award one unit held on
        /// each side at this grade: asset, amount, basis, determination and
        /// payment schedule. Absent where those terms did not compile or do
        /// not award that side.
        long: Option<Box<Award>>,
        short: Option<Box<Award>>,
        preliminary: bool,
    },
    Retracted {
        label: LabelId,
    },
}
/// Cause of censoring on a [`Label`], separating exogenous observation gaps from genuine terminal
/// world states (market closed / settled / finalized) and unobserved print feeds (Pillar 4).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum CensorCause {
    #[default]
    None,
    /// Exogenous disconnect, stream retire, temporary halt, extent switch, or end-of-tape.
    ExogenousGap,
    /// Genuine world terminal state: market closed, determined, or settlement finalized.
    MarketEnded,
    /// Resting counterfactual whose origin print feed was not live/observed (`!covered`).
    UnobservedPrints,
}

#[derive(Clone)]
pub struct Label {
    pub id: LabelId,
    pub action: ActionId,
    pub usable: u64,
    pub horizon_ns: u64,
    pub observed_through: u64,
    pub censored: bool,
    /// Exact cause when `censored` is true (or `CensorCause::None` when uncensored).
    pub censor_cause: CensorCause,
    /// Exact monotonic nanoseconds elapsed from action issue to observation/censoring (`<= horizon_ns`).
    pub elapsed_ns: Option<u64>,
    /// A fill label issued at the instant the filled quantity moved, as
    /// distinct from one issued at a delay the action carries. Both can fall
    /// on the same delay; only the latter is that delay's label.
    pub change: bool,
    pub kind: Kind,
}
pub enum Emitted {
    Action(Arc<Action>, Arc<Baseline>),
    Label(Box<Label>),
}
#[derive(Clone)]
struct Depth {
    seq: u64,
    bids: Arc<[BookLevel]>,
    asks: Arc<[BookLevel]>,
}
impl Default for Depth {
    fn default() -> Self {
        Self {
            seq: 0,
            bids: Arc::from([]),
            asks: Arc::from([]),
        }
    }
}
impl Depth {
    fn at(book: &SocketBook) -> Self {
        Self {
            seq: book.cut,
            bids: book.bids.iter().collect(),
            asks: book.asks.iter().collect(),
        }
    }
    fn top(quote: &Top) -> Self {
        Self {
            seq: quote.cut,
            bids: quote.bids.iter().collect(),
            asks: quote.asks.iter().collect(),
        }
    }
    fn asks_or_bids(&self, asks: bool) -> Arc<[BookLevel]> {
        if asks {
            self.asks.clone()
        } else {
            self.bids.clone()
        }
    }
    fn mark(&self, exit: Option<Q>) -> Kind {
        Kind::Markout {
            bid: self.bids.first().map(|b| b.price.clone()),
            ask: self.asks.first().map(|a| a.price.clone()),
            bids: self.bids.clone(),
            asks: self.asks.clone(),
            book_seq: self.seq,
            exit,
        }
    }
}
/// The displayed levels an immediate order of `quantity` at `limit` executes
/// against, best first, and how much of it they cover.
pub fn sweep(levels: &[BookLevel], buy: bool, limit: &Q, quantity: &Q) -> (Q, Vec<BookLevel>) {
    let mut covered = Q::zero();
    let mut slices = Vec::new();
    for level in levels {
        if level.price.compare(limit) == if buy { Cmp::Greater } else { Cmp::Less } {
            break;
        }
        let take = level.qty.min(&quantity.sub(&covered));
        if take.is_positive() {
            covered = covered.add(&take);
            slices.push(BookLevel {
                price: level.price.clone(),
                qty: take,
            });
        }
        if covered.compare(quantity) != Cmp::Less {
            break;
        }
    }
    (covered, slices)
}
/// A private report is usable at once. A book update can arrive later and
/// settle several delays, some of which fell due before that report.
#[derive(Clone)]
struct OwnFills {
    at_delay: Execution,
    pending: VecDeque<(u64, Execution)>,
}
#[derive(Clone)]
struct Execution {
    quantity: Q,
    paid: Option<Q>,
    witness: Option<u64>,
    terminated: bool,
}
impl Execution {
    fn fill(&self) -> Kind {
        Kind::Fill {
            filled: self.quantity.clone(),
            basis: Basis::Venue {
                fill_seq: self.witness,
            },
            cash: self.paid.clone(),
        }
    }
}
impl OwnFills {
    fn latest(&self) -> &Execution {
        match self.pending.back() {
            Some((_, latest)) => latest,
            None => &self.at_delay,
        }
    }
    fn report(&mut self, elapsed: u64, next: Execution) -> Kind {
        let change = next.fill();
        self.pending.push_back((elapsed, next));
        change
    }
    fn advance(&mut self, horizon: u64) {
        while self.pending.front().is_some_and(|(age, _)| *age <= horizon) {
            self.at_delay = self.pending.pop_front().expect("front observed").1;
        }
    }
}
#[derive(Clone)]
struct Trial {
    action: Arc<Action>,
    id: ActionId,
    // Resting: the quantity traded strictly through the limit by the last
    // delay labelled. An immediate counterfactual keeps none. It meets the
    // book standing at each delay.
    quantity: Q,
    own: Option<Box<OwnFills>>,
    // Resting: the origin's prints were observed live before the action, so
    // no print through the limit is a zero and not an unobserved window.
    covered: bool,
    witness: Option<u64>,
    // Resting: the prints through the limit not yet counted, and the quantity
    // of every such print so far. None is kept past the order's own quantity.
    flow: VecDeque<(u64, u64, Q)>,
    through: Q,
    cursor: usize,
}
/// What a trial's standing market offers its labels: the venue's terms and
/// where a failed cash computation is counted.
struct Terms<'a> {
    venue: Option<&'a Venue>,
    unpriced: &'a mut BTreeMap<String, u64>,
    // Whether labels carry cash and a markout, or the filled quantity alone.
    priced: bool,
}
impl Terms<'_> {
    fn priced(&mut self, cash: Result<Option<Q>, String>) -> Option<Q> {
        match cash {
            Ok(cash) => cash,
            Err(reason) => {
                *self.unpriced.entry(reason).or_default() += 1;
                None
            }
        }
    }
}
struct LabelTiming {
    usable: u64,
    horizon_ns: u64,
    censored: bool,
    censor_cause: CensorCause,
    elapsed_ns: Option<u64>,
    observed_through: u64,
    change: bool,
}

fn label(
    action: ActionId,
    kind: Kind,
    usable: u64,
    horizon_ns: u64,
    censored: bool,
    observed_through: u64,
) -> Label {
    make_label(
        action,
        kind,
        LabelTiming {
            usable,
            horizon_ns,
            censored,
            censor_cause: if censored {
                CensorCause::ExogenousGap
            } else {
                CensorCause::None
            },
            elapsed_ns: None,
            observed_through,
            change: false,
        },
    )
}
/// Build a label with full timing, censoring cause, and step-change metadata.
fn make_label(action: ActionId, kind: Kind, timing: LabelTiming) -> Label {
    let LabelTiming {
        usable,
        horizon_ns,
        censored,
        censor_cause,
        elapsed_ns,
        observed_through,
        change,
    } = timing;
    let mut h = Sha256::new();
    h.update(b"observable label v1");
    h.update(action);
    h.update(horizon_ns.to_le_bytes());
    match &kind {
        Kind::Fill { .. } if change => {
            // classified(wire_fact): domain tag 4 for Kind::Fill step-change in LabelId hash
            h.update([4]);
            h.update(usable.to_le_bytes());
        }
        Kind::Fill { .. } => h.update([0]),
        Kind::Markout { .. } => h.update([1]),
        Kind::Settled { outcome, .. } => {
            // classified(wire_fact): domain tag 2 for Kind::Settled in LabelId hash
            h.update([2]);
            field(&mut h, &outcome.0);
            field(&mut h, &outcome.1);
            h.update(usable.to_le_bytes());
        }
        Kind::Retracted { label } => {
            // classified(wire_fact): domain tag 3 for Kind::Retracted in LabelId hash
            h.update([3]);
            h.update(label);
        }
    }
    Label {
        id: h.finalize(),
        action,
        kind,
        usable,
        horizon_ns,
        censored,
        censor_cause,
        elapsed_ns,
        observed_through,
        change,
    }
}
impl Trial {
    /// The instant the delay at the cursor falls due.
    fn due(&self) -> Option<u64> {
        let h = self.action.horizons.get(self.cursor)?;
        self.action.at.monotonic_ns.checked_add(*h)
    }
    /// What the order has filled and what that posts in cash. An immediate
    /// counterfactual executes against `book`, the depth it arrives on.
    fn fill(&self, terms: &mut Terms<'_>, book: &Depth) -> (Q, Kind) {
        let a = &self.action;
        if let Some(own) = &self.own {
            return (own.at_delay.quantity.clone(), own.at_delay.fill());
        }
        let (filled, basis, cash) = if a.mode.immediate() {
            let buy = a.side == Side::Buy;
            let levels = if buy { &*book.asks } else { &*book.bids };
            let (filled, slices) = sweep(levels, buy, &a.limit, &a.quantity);
            let cash = match terms.venue.filter(|_| terms.priced) {
                Some(venue) => terms.priced(
                    venue
                        .execution(a.side, TermRole::Taker, &slices, false)
                        .map(Some),
                ),
                None => None,
            };
            (filled, Basis::Displayed { book_seq: book.seq }, cash)
        } else {
            let cash = match terms.venue.filter(|_| terms.priced) {
                None => None,
                Some(_) if self.quantity.is_zero() => Some(Q::zero()),
                Some(venue) => {
                    let resting = [BookLevel {
                        price: a.limit.clone(),
                        qty: self.quantity.clone(),
                    }];
                    terms.priced(
                        venue
                            .execution(a.side, TermRole::Maker, &resting, false)
                            .map(Some),
                    )
                }
            };
            let basis = Basis::TradedThrough {
                print_seq: self.witness,
            };
            (self.quantity.clone(), basis, cash)
        };
        let kind = Kind::Fill {
            filled: filled.clone(),
            basis,
            cash,
        };
        (filled, kind)
    }
    /// Label the delay at the cursor against `book`, the depth standing when
    /// it fell due, and move to the next delay.
    fn mark(
        &mut self,
        terms: &mut Terms<'_>,
        at: u64,
        book: &Depth,
        close_cause: CensorCause,
        close_mono_ns: Option<u64>,
        out: &mut Vec<Emitted>,
    ) {
        let censored = close_cause != CensorCause::None;
        let Some(&h) = self.action.horizons.get(self.cursor) else {
            return;
        };
        if let Some(own) = &mut self.own {
            own.advance(h);
        } else if let Some(due) = self.action.at.monotonic_ns.checked_add(h) {
            while self.flow.front().is_some_and(|(time, ..)| *time <= due) {
                let (_, seq, q) = self.flow.pop_front().expect("front observed");
                self.quantity = self.quantity.add(&q).min(&self.action.quantity);
                self.witness = Some(seq);
            }
        }
        let (filled, fill) = self.fill(terms, book);
        let opposite = match self.action.side {
            Side::Buy => &book.bids,
            Side::Sell => &book.asks,
        };
        let markout = if terms.priced {
            let exit = match terms.venue {
                Some(venue) => terms.priced(venue.close(self.action.side, &filled, opposite)),
                None => None,
            };
            Some(book.mark(exit))
        } else {
            None
        };
        let unobserved = self.own.is_none()
            && !self.action.mode.immediate()
            && self.witness.is_none()
            && !self.covered;
        let obs_elapsed = if censored {
            close_mono_ns
                .and_then(|now| now.checked_sub(self.action.at.monotonic_ns))
                .map(|e| e.min(h))
        } else {
            Some(h)
        };
        for kind in [Some(fill), markout].into_iter().flatten() {
            let fill_known_zero = self.own.as_ref().is_some_and(|own| own.at_delay.terminated)
                && matches!(kind, Kind::Fill { .. });
            let is_fill = matches!(kind, Kind::Fill { .. });
            let incomplete = (!fill_known_zero && censored) || (unobserved && is_fill);
            let cause = if !incomplete {
                CensorCause::None
            } else if unobserved && is_fill {
                CensorCause::UnobservedPrints
            } else {
                close_cause
            };
            out.push(Emitted::Label(Box::new(make_label(
                self.id,
                kind,
                LabelTiming {
                    usable: at,
                    horizon_ns: h,
                    censored: incomplete,
                    censor_cause: cause,
                    elapsed_ns: obs_elapsed,
                    observed_through: if !fill_known_zero && censored {
                        book.seq
                    } else {
                        at
                    },
                    change: false,
                },
            ))));
        }
        self.cursor += 1;
    }
}
/// A limit, ordered by its value.
#[derive(Clone, PartialEq, Eq)]
pub(crate) struct Limit(pub(crate) Q);
impl Ord for Limit {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match self.0.compare(&other.0) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => std::cmp::Ordering::Equal,
            Cmp::Greater => std::cmp::Ordering::Greater,
        }
    }
}
impl PartialOrd for Limit {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
/// Whole numbers fixed by what the stream is seeded with.
struct Draws {
    seed: [u8; 32],
    next: u64,
}
impl Draws {
    fn word(&mut self) -> u64 {
        let mut h = Sha256::new();
        h.update(self.seed);
        h.update(self.next.to_le_bytes());
        self.next += 1;
        let digest = h.finalize();
        let mut word = [0; std::mem::size_of::<u64>()];
        word.copy_from_slice(&digest[..std::mem::size_of::<u64>()]);
        u64::from_le_bytes(word)
    }
    /// A number below `n`, each as likely as any other. `n` is positive.
    fn below(&mut self, n: u64) -> u64 {
        // The words past the last whole multiple of `n` are drawn again.
        let excess = (u64::MAX % n + 1) % n;
        loop {
            let word = self.word();
            if word <= u64::MAX - excess {
                return word % n;
            }
        }
    }
}
/// One level behind the best of `levels`, by its place from the best (which
/// is place zero), and how many it was one of. Each doubling of depth is as
/// likely as any other, and each place within one as any other, so the few
/// places near the best are drawn about as often as the many far from it.
fn behind(draws: &mut Draws, levels: usize) -> Option<(usize, u64)> {
    let Ok(levels) = u64::try_from(levels) else {
        return None;
    };
    let deepest = levels.checked_sub(1).filter(|place| *place > 0)?;
    let doublings = u64::from(u64::BITS - deepest.leading_zeros());
    let first = 1 << draws.below(doublings);
    let last = deepest.min(first + (first - 1));
    let places = last - first + 1;
    let place = first + draws.below(places);
    let Ok(place) = usize::try_from(place) else {
        return None;
    };
    Some((place, doublings.checked_mul(places)?))
}
fn listing_stop_cause(view: &View, origin: &str, listing: &Agreement) -> Option<CensorCause> {
    let record = view.lifecycle(origin, listing)?;
    let cause = match record.kind {
        LifecycleKind::Halted => CensorCause::ExogenousGap,
        LifecycleKind::Closed | LifecycleKind::Finalized => CensorCause::MarketEnded,
        LifecycleKind::Created
        | LifecycleKind::Activated
        | LifecycleKind::Resumed
        | LifecycleKind::CorporateAction => return None,
    };
    let active = match (&record.effective_at, view.current_utc()) {
        (Some(effective), Some(at)) => effective.ticks_ns().compare(at.ticks_ns()) != Cmp::Greater,
        (Some(_), None) => false,
        (None, _) => true,
    };
    active.then_some(cause)
}
fn listing_stopped(view: &View, origin: &str, listing: &Agreement) -> bool {
    listing_stop_cause(view, origin, listing).is_some()
}
/// Resolved launch terms for one listing at one `(extent, global_epoch, origin_epoch, targets)`
/// coordinate, avoiding repeated scans of `View::venue_terms` across unchanged book ticks while
/// staying 100% exact under exhaustive `Op`/`Event` invalidation and timestamp boundaries.
#[derive(Clone)]
struct ResolvedLaunch {
    venue: Result<Arc<Venue>, String>,
    lot: PosQ,
    tick: PosQ,
    admits_sell: bool,
    conditions: view::terms::OrderConditions,
}

#[derive(Clone)]
struct CachedTerms {
    global_epoch: u64,
    origin_epoch: u64,
    targets: Vec<(Key, u64)>,
    extent: BookExtent,
    close: Option<exact::instant::UtcInstant>,
    resolved: Result<ResolvedLaunch, String>,
}

#[derive(Clone)]
struct Posting {
    grid: PosQ,
    basis: Result<PostingBasis, String>,
}

#[derive(Clone)]
enum PostingBasis {
    Claim(exact::funding::AwardFunding),
    Delivery(Q),
}

impl Posting {
    // Own reports can still arrive after a restart. Pin the exact debit
    // terms that were in force, even in a fills-only markout fold.
    fn from_venue(venue: &Venue) -> Self {
        let terms = venue.terms();
        let basis = match venue {
            Venue::Claim(_) => terms.award_funding().map(PostingBasis::Claim).map_err(str::to_owned),
            Venue::Delivery(..) => Ok(PostingBasis::Delivery(terms.contract_size.clone())),
        };
        Self { grid: terms.balance_grid.clone(), basis }
    }
}

#[derive(Clone)]
struct Window {
    extent: BookExtent,
    stream: u64,
    epoch: u64,
    run: Option<u64>,
    stamp: u64,
    depth: Depth,
    // The venue's terms for this listing as last resolved, and its least fill.
    venue: Option<Arc<Venue>>,
    posting: Option<Posting>,
    lot: Option<PosQ>,
    cached_terms: Option<CachedTerms>,
    // Every open trial in the order it was issued, and each one's next delay
    // by the instant it falls due: a book change touches only what is due.
    trials: BTreeMap<u64, Trial>,
    due: BTreeSet<(u64, u64)>,
    own: BTreeMap<ActionId, u64>,
    // The resting counterfactual trials by limit, bids and offers apart: a
    // print reaches only those it traded through.
    bids: BTreeSet<(Limit, u64)>,
    offers: BTreeSet<(Limit, u64)>,
}
impl Window {
    fn open(&mut self, serial: u64, trial: Trial) {
        if let Some(due) = trial.due() {
            self.due.insert((due, serial));
        }
        if trial.own.is_some() {
            self.own.insert(trial.id, serial);
        } else if !trial.action.mode.immediate() {
            let slot = (Limit(trial.action.limit.clone()), serial);
            match trial.action.side {
                Side::Buy => self.bids.insert(slot),
                Side::Sell => self.offers.insert(slot),
            };
        }
        self.trials.insert(serial, trial);
    }
    /// A delay of the trial was labelled: wait for its next, or let it go.
    fn advance(&mut self, serial: u64) {
        let Some(trial) = self.trials.get(&serial) else {
            return;
        };
        if trial.cursor < trial.action.horizons.len() {
            if let Some(due) = trial.due() {
                self.due.insert((due, serial));
            }
            return;
        }
        if let Some(trial) = self.trials.remove(&serial) {
            self.own.remove(&trial.id);
            let slot = (Limit(trial.action.limit.clone()), serial);
            self.bids.remove(&slot);
            self.offers.remove(&slot);
        }
        if self.trials.is_empty() {
            self.depth = Depth::default();
        }
    }
}
type Market = (String, Key);
type PrintId = [u8; 32];

// classified(measured_machine): one-hour minimum trade-print deduplication floor covering reconnect/backfill overlap
const MIN_PRINT_DEDUP_NS: u64 = 3_600_000_000_000;

fn print_digest(origin: &str, listing: &Key, trade_id: &str) -> PrintId {
    let mut h = Sha256::new();
    h.update(b"markout print v1");
    field(&mut h, origin.as_bytes());
    field(&mut h, &listing.0);
    field(&mut h, &listing.1);
    field(&mut h, trade_id.as_bytes());
    h.finalize()
}

/// The grid a listing's prices and balances stand on, as the panel prices orders on it: the step
/// every price is held to, band by band where the venue states bands; the award a bounded claim
/// pays, which no price reaches; and the step a balance moves by, where the venue's terms resolve.
#[derive(Clone)]
pub struct Grid {
    pub tick: PosQ,
    pub bands: Vec<view::terms::PriceBand>,
    pub cap: Option<Q>,
    pub balance: Option<PosQ>,
}
impl Grid {
    /// The grid `agreement` is priced on at `origin`, as the panel resolves it.
    pub fn of(view: &View, origin: &str, agreement: &Agreement) -> Result<Grid, String> {
        let (venue, _, tick, _, _) = Fold::venue(view, origin, agreement)?;
        let terms = match &venue {
            Ok(Venue::Claim(terms) | Venue::Delivery(terms, _)) => Some(terms),
            Err(_) => None,
        };
        Ok(Grid {
            tick,
            bands: match terms {
                Some(terms) => terms.price_bands.clone(),
                None => Vec::new(),
            },
            cap: terms
                .filter(|terms| terms.is_binary)
                .and_then(|terms| terms.full_payout.clone()),
            balance: terms.map(|terms| terms.balance_grid.clone()),
        })
    }
    /// The step a price at `price` is held to: its band's, or the listing's tick where it states
    /// no bands. None off every band.
    pub fn step_at(&self, price: &Q) -> Option<PosQ> {
        if self.bands.is_empty() {
            return Some(self.tick.clone());
        }
        self.bands
            .iter()
            .find(|band| {
                band.start.compare(price) != Cmp::Greater && price.compare(&band.end) != Cmp::Greater
            })
            .map(|band| band.step.clone())
    }
    /// The cell of the grid a price stands at: from the midpoint to the grid's point below it to
    /// the midpoint to its point above, each side open where the grid ends there. A price is a
    /// positive multiple of its step, within its band, and below a bounded claim's award; one that
    /// is not is refused, so a grid that changed under a read cannot pass a price off it.
    pub fn cell(&self, price: &Q) -> Result<(Option<Q>, Option<Q>), String> {
        let whole = |from: &Q, step: &PosQ| {
            match price.sub(from).over(Sign::Pos, step) {
                Q::Zero => true,
                Q::Of { sign: Sign::Pos, size } => size.denom().is_one(),
                Q::Of { sign: Sign::Neg, .. } => false,
            }
        };
        // A bounded claim pays its award, and no price reaches it.
        if self.cap.as_ref().is_some_and(|cap| price.compare(cap) != Cmp::Less) {
            return Err("a price off its grid".into());
        }
        let (below, above) = if self.bands.is_empty() {
            if !price.is_positive() || !whole(&Q::zero(), &self.tick) {
                return Err("a price off its grid".into());
            }
            let step = self.tick.clone();
            let below = price.sub(&step.to_q()).is_positive().then(|| step.clone());
            let up = price.add(&step.to_q());
            let above = match &self.cap {
                Some(cap) if up.compare(cap) != Cmp::Less => None,
                Some(_) | None => Some(step),
            };
            (below, above)
        } else {
            if !self
                .bands
                .iter()
                .any(|b| price.compare(&b.start) != Cmp::Less && price.compare(&b.end) != Cmp::Greater && whole(&b.start, &b.step))
            {
                return Err("a price off its grid".into());
            }
            let below = self
                .bands
                .iter()
                .find(|b| b.start.compare(price) == Cmp::Less && price.compare(&b.end) != Cmp::Greater)
                .map(|b| b.step.clone());
            let above = self
                .bands
                .iter()
                .find(|b| b.start.compare(price) != Cmp::Greater && price.compare(&b.end) == Cmp::Less)
                .map(|b| b.step.clone());
            (below, above)
        };
        let half = |step: PosQ| step.to_q().over(Sign::Pos, &PosQ::whole(PosMag::after(&Mag::one())));
        Ok((
            below.map(|step| price.sub(&half(step))),
            above.map(|step| price.add(&half(step))),
        ))
    }
    /// The cell of the balance grid a cash amount stands at, where the venue's terms state one.
    pub fn balance_cell(&self, cash: &Q) -> Option<(Q, Q)> {
        self.balance.as_ref().map(|step| {
            let half = step
                .to_q()
                .over(Sign::Pos, &PosQ::whole(PosMag::after(&Mag::one())));
            (cash.sub(&half), cash.add(&half))
        })
    }
}

/// Where a term boundary's interval begins. A clock reading passes a boundary
/// once it is no longer strictly before it, which depends on that start alone,
/// so the boundaries passed at any reading are a prefix in this order.
#[derive(Clone, PartialEq, Eq)]
struct BoundaryStart(exact::num::Int);

impl Ord for BoundaryStart {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        match self.0.compare(&other.0) {
            Cmp::Less => std::cmp::Ordering::Less,
            Cmp::Equal => std::cmp::Ordering::Equal,
            Cmp::Greater => std::cmp::Ordering::Greater,
        }
    }
}

impl PartialOrd for BoundaryStart {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// Future instants at which some effective terms change, once each, by start.
#[derive(Clone, Default)]
struct Boundaries(BTreeMap<BoundaryStart, exact::instant::UtcInstant>);

impl Boundaries {
    /// Note a future term boundary once, by where it starts.
    fn note(&mut self, ts: &exact::instant::UtcInstant) {
        self.0
            .entry(BoundaryStart(ts.ticks_ns().clone()))
            .or_insert_with(|| ts.clone());
    }

    /// Drop every boundary `now` has passed, visiting only those, and say
    /// whether there was any.
    fn pass(&mut self, now: &exact::instant::UtcInstant) -> bool {
        let mut passed = false;
        while let Some(first) = self.0.first_entry() {
            if now.strictly_before(first.get()) {
                break;
            }
            first.remove();
            passed = true;
        }
        passed
    }

    fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

/// Stored as the instants in start order, as the list of boundaries was.
impl crate::outcome::observation::checkpoint::Store for Boundaries {
    fn save(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        let instants: Vec<exact::instant::UtcInstant> = self.0.values().cloned().collect();
        instants.save(out)
    }
    fn load(input: &mut impl std::io::Read) -> std::io::Result<Self> {
        let mut boundaries = Self::default();
        for ts in Vec::<exact::instant::UtcInstant>::load(input)? {
            boundaries.note(&ts);
        }
        Ok(boundaries)
    }
}

struct LaunchFilter {
    source: Source,
    best_only: bool,
    side: Option<Side>,
    immediate: Option<bool>,
    post_only: Option<bool>,
}

impl Default for LaunchFilter {
    fn default() -> Self {
        Self {
            source: Source::Counterfactual,
            best_only: false,
            side: None,
            immediate: None,
            post_only: None,
        }
    }
}

pub struct Fold {
    horizons: Vec<u64>,
    routes: Routes,
    windows: BTreeMap<Market, Window>,
    // Trials opened so far: each is named by its place in that order.
    serial: u64,
    last: BTreeMap<Market, Q>,
    // Deduplicated trade-print digests per listing, bounded by max_horizon_ns (at least 1 h)
    // and reclaimed immediately on final undisputed settlement.
    prints: BTreeMap<Key, BTreeSet<PrintId>>,
    print_order: VecDeque<(u64, Key, PrintId)>,
    max_horizon_ns: u64,
    // Origins whose prints have been observed since the last interruption.
    live: BTreeSet<String>,
    // The desk's own orders: what the journal registered before sending, and
    // which venue order carries which action.
    registered: BTreeMap<String, (Market, ActionId)>,
    orders: BTreeMap<(String, String), (Market, ActionId)>,
    // One public outcome reference per unsettled listing, never a copy per cut, price, or lot.
    pending: BTreeMap<Key, ActionId>,
    last_grade: BTreeMap<Key, (String, Q, bool, bool)>,
    notice: BTreeMap<Key, (ActionId, LabelId)>,
    // The cited settlement terms of each listing, compiled once per source.
    compiler: Compiler,
    /// Books no action was issued on, by reason.
    pub refusals: BTreeMap<String, u64>,
    /// Labels and awards the venue's terms did not price, by reason.
    pub unpriced: BTreeMap<String, u64>,
    // Whether a label carries its cash and its markout, or what filled alone.
    priced: bool,
    // Whether orders are issued on a book at every change of it, or only once none issued on
    // it before still awaits a label.
    overlapping: bool,
    // Whether counterfactual orders are issued only on routes with a measured arrival or
    // round-trip delay, and labelled at that single arrival horizon (skipping unmeasured routes
    // and fixed dummy horizons before cloning listings or resolving terms).
    arrival_only: bool,
    // Whether `step` automatically issues counterfactual orders on every book change (`Fold::new`)
    // or only when explicitly asked via `Fold::request` (`Fold::on_request`).
    auto_issue: bool,
    // Exhaustive-epoch invalidation state for `Window::cached_terms`:
    // bumped only on events/timestamps that can change `resolve_venue_terms`, mirror bindings,
    // `OrderConditions`, or retirement status — never on book/trade/tick/balance polls.
    global_terms_epoch: u64,
    origin_terms_epoch: BTreeMap<String, u64>,
    agreement_epoch: BTreeMap<Key, u64>,
    /// Future instants at which some effective terms change, once each, by start.
    term_boundaries: Boundaries,
    cited_term_sources: BTreeSet<Key>,
    last_account_terms: BTreeMap<(String, String, Key), Vec<exact::schema::Param>>,
    last_maintenance: BTreeMap<String, bool>,
    account_count: usize,
    // What `labelable` last resolved for each market, under the epochs `cached_terms` is held to.
    admitted: BTreeMap<Market, CachedTerms>,
}
impl Fold {
    fn build(horizons: Vec<u64>, routes: Routes, auto_issue: bool) -> Result<Self, String> {
        if (auto_issue && horizons.is_empty())
            || (!horizons.is_empty()
                && (horizons[0] == 0
                    || horizons
                        .iter()
                        .zip(horizons.iter().skip(1))
                        .any(|(a, b)| a >= b)))
        {
            return Err("expected strictly increasing positive markout horizons".into());
        }
        let mut max_horizon_ns = 0;
        if let Some(&ns) = horizons.last() {
            max_horizon_ns = ns;
        }
        Ok(Self {
            horizons,
            routes,
            windows: BTreeMap::new(),
            serial: 0,
            last: BTreeMap::new(),
            prints: BTreeMap::new(),
            print_order: VecDeque::new(),
            max_horizon_ns,
            live: BTreeSet::new(),
            registered: BTreeMap::new(),
            orders: BTreeMap::new(),
            pending: BTreeMap::new(),
            last_grade: BTreeMap::new(),
            notice: BTreeMap::new(),
            compiler: Compiler::default(),
            refusals: BTreeMap::new(),
            unpriced: BTreeMap::new(),
            priced: true,
            overlapping: true,
            arrival_only: false,
            auto_issue,
            global_terms_epoch: 0,
            origin_terms_epoch: BTreeMap::new(),
            agreement_epoch: BTreeMap::new(),
            term_boundaries: Boundaries::default(),
            cited_term_sources: BTreeSet::new(),
            last_account_terms: BTreeMap::new(),
            last_maintenance: BTreeMap::new(),
            account_count: 0,
            admitted: BTreeMap::new(),
        })
    }
    pub fn new(horizons: Vec<u64>, routes: Routes) -> Result<Self, String> {
        Self::build(horizons, routes, true)
    }
    /// A fold whose `step` advances, matures, fills, censors, and grades open trials on book and
    /// trade changes without issuing new counterfactual orders until asked via `Fold::request`.
    pub fn on_request(horizons: Vec<u64>, routes: Routes) -> Result<Self, String> {
        Self::build(horizons, routes, false)
    }
    /// Label what each order filled and nothing else: no cash of the fill, no markout of the
    /// book it met. A reader that counts fills needs neither, and pricing both in exact
    /// arithmetic is most of a label's cost (on tape-20261214T0536Z, 28.8 s of the fold's
    /// 53.6 s over its first 120,000 records).
    pub fn fills_alone(mut self) -> Self {
        self.priced = false;
        self
    }
    /// Issue orders on a book only when no counterfactual order issued on it earlier still
    /// awaits a label. Orders whose delays overlap on one book meet nearly the same book, so
    /// they are nearly one trial counted many times; issued one at a time they are not, and a
    /// book that changes many times inside one delay resolves its terms once per delay and not
    /// once per change. Whether to issue turns only on what came before, so every count's bound
    /// holds as it does for every change.
    pub fn one_at_a_time(mut self) -> Self {
        self.overlapping = false;
        self
    }
    /// Issue counterfactual orders only once the order's route has a measured arrival or
    /// round-trip delay, registering solely that arrival horizon. Eliminates unmeasured-route
    /// listing clones and venue-term lookups during opening bursts where `Fills` cannot count
    /// any order yet.
    pub fn at_arrival_only(mut self) -> Self {
        self.arrival_only = true;
        self
    }
    pub fn horizons(&self) -> &[u64] {
        &self.horizons
    }
    /// Freeze only the response horizons consumed by whole-fill pricing.
    pub fn round_trips(&self, next: u64) -> latency::RoundTrips {
        self.routes.before(next)
    }

    /// Read-only view of measured venue routes (arrival & round-trip latencies).
    pub fn routes(&self) -> &Routes {
        &self.routes
    }

    /// The measured routes. A timing receipt enters here before the actions
    /// of its cut are issued, so they carry it.
    pub fn routes_mut(&mut self) -> &mut Routes {
        &mut self.routes
    }
    /// The settlement terms of listings declared before the tape began are
    /// read from a pinned archive of what the desk held then. An offline
    /// replay of an old tape sets it; a live fold has every term on its tape.
    pub fn use_prior(&mut self, prior: Arc<reading::archive::Prior>) {
        self.compiler = Compiler::historical(prior).with_bodies(self.compiler.bodies());
    }
    /// The settlement terms' documents the view retains by digest are read through `bodies`,
    /// the blob read of the tape the view is folded from.
    pub fn with_bodies(mut self, bodies: reading::corpus::Bodies) -> Self {
        self.compiler = std::mem::take(&mut self.compiler).with_bodies(Some(bodies));
        self
    }
    /// The journal writes an order's intent before sending it. The action is
    /// issued here, against the book standing at that cut, so nothing of the
    /// venue's reply is in it; the venue's reports then label it.
    #[allow(clippy::too_many_arguments)]
    fn register(
        &mut self,
        folded: &Folded,
        t: &Transition,
        origin: &str,
        listing: &Agreement,
        client: &str,
        decision: Option<view::DecisionRef>,
        mode: LimitMode,
        side: Side,
        limit: &Q,
        quantity: &Q,
    ) -> Result<Emitted, String> {
        if self.registered.contains_key(client) {
            return Err("own order registered twice".into());
        }
        let key = (origin.to_owned(), scoped_key(listing.id()));
        if !self.windows.contains_key(&key) && !self.auto_issue {
            let now = t.stamp.monotonic_ns;
            let standing = if let Some(book) = folded.market.book(origin, listing) {
                Some((
                    BookExtent::Full,
                    book.stream_id,
                    book.epoch,
                    book.sequence_run,
                    Depth::at(book),
                ))
            } else {
                folded.market.top(origin, listing).map(|top| {
                    (
                        BookExtent::Top,
                        top.stream_id,
                        top.epoch,
                        None,
                        Depth::top(top),
                    )
                })
            };
            if let Some((extent, stream, epoch, run, depth)) = standing {
                let (venue, lot, ..) = Self::venue(&folded.view, origin, listing)?;
                let resolved_venue = match venue {
                    Ok(v) => Some(Arc::new(v)),
                    Err(reason) => {
                        *self.unpriced.entry(reason).or_default() += 1;
                        None
                    }
                };
                self.windows.insert(
                    key.clone(),
                    Window {
                        extent,
                        stream,
                        epoch,
                        run,
                        stamp: now,
                        depth,
                        posting: resolved_venue.as_deref().map(Posting::from_venue),
                        venue: resolved_venue,
                        lot: Some(lot),
                        cached_terms: None,
                        trials: BTreeMap::new(),
                        due: BTreeSet::new(),
                        own: BTreeMap::new(),
                        bids: BTreeSet::new(),
                        offers: BTreeSet::new(),
                    },
                );
            }
        }
        let (arrival_ns, horizons) = self.delays(origin, t.cut, &self.horizons);
        let last_print = self.last.get(&key).cloned();
        let w = self
            .windows
            .get_mut(&key)
            .ok_or("own order on a market with no observed book")?;
        let lot = w
            .lot
            .clone()
            .ok_or("own order before its venue terms resolved")?;
        let lots = proposer::qmath::q_div(quantity, &lot.to_q()).map_err(|e| e.to_string())?;
        let action = Arc::new(Action {
            cut: t.cut,
            at: Stamp {
                wall_ns: t.stamp.wall_ns,
                monotonic_ns: t.stamp.monotonic_ns,
            },
            origin: origin.to_owned(),
            listing: key.1.clone(),
            side,
            mode,
            limit: limit.clone(),
            quantity: quantity.clone(),
            book_seq: w.depth.seq,
            arrival_ns,
            source: Source::Own {
                decision,
                client: client.to_owned(),
            },
            lot,
            first_lots: lots.clone(),
            last_lots: lots,
            horizons,
            one_in: 1,
            inclusion_prob: Q::one(),
        });
        let id = action.id();
        let base = Arc::new(Baseline {
            bid: w.depth.bids.first().map(|l| l.price.clone()),
            ask: w.depth.asks.first().map(|l| l.price.clone()),
            last_print,
        });
        self.serial += 1;
        w.open(
            self.serial,
            Trial {
                action: action.clone(),
                id,
                quantity: Q::zero(),
                own: Some(Box::new(OwnFills {
                    at_delay: Execution {
                        quantity: Q::zero(),
                        paid: Some(Q::zero()),
                        witness: None,
                        terminated: false,
                    },
                    pending: VecDeque::new(),
                })),
                covered: true,
                witness: None,
                flow: VecDeque::new(),
                through: Q::zero(),
                cursor: 0,
            },
        );
        self.registered.insert(client.to_owned(), (key.clone(), id));
        self.pending.entry(key.1).or_insert(id);
        Ok(Emitted::Action(action, base))
    }
    /// The delays an action issued on an origin at a cut is labelled at: `base`
    /// and every delay the measured route supplies. The arrival is the paired
    /// send-to-venue measurement, where one exists.
    fn delays(&self, origin: &str, cut: u64, base: &[u64]) -> (Option<u64>, Arc<[u64]>) {
        let arrival = self.routes.arrival_ns(origin, cut).filter(|ns| *ns > 0);
        if self.arrival_only {
            let effective = arrival
                .or_else(|| self.routes.round_trip_ns(origin, cut).filter(|ns| *ns > 0));
            let all: Vec<u64> = effective.into_iter().collect();
            return (arrival, all.into());
        }
        let mut all = base.to_vec();
        for ns in arrival.into_iter().chain(self.routes.horizons(origin, cut)) {
            if ns == 0 {
                continue;
            }
            if let Err(at) = all.binary_search(&ns) {
                all.insert(at, ns);
            }
        }
        (arrival, all.into())
    }
    fn close(
        w: Window,
        unpriced: &mut BTreeMap<String, u64>,
        priced: bool,
        at: u64,
        cause: CensorCause,
        now_mono_ns: Option<u64>,
        out: &mut Vec<Emitted>,
    ) {
        let mut terms = Terms {
            venue: w.venue.as_deref(),
            unpriced,
            priced,
        };
        let close_mono = match now_mono_ns {
            Some(ns) => Some(ns),
            None => Some(w.stamp),
        };
        for mut trial in w.trials.into_values() {
            while trial.cursor < trial.action.horizons.len() {
                trial.mark(&mut terms, at, &w.depth, cause, close_mono, out);
            }
        }
    }
    fn censor(
        &mut self,
        key: &Market,
        at: u64,
        cause: CensorCause,
        now_mono_ns: Option<u64>,
        out: &mut Vec<Emitted>,
    ) {
        if let Some(w) = self.windows.remove(key) {
            Self::close(w, &mut self.unpriced, self.priced, at, cause, now_mono_ns, out);
        }
    }
    /// Every cached term is recomputed at its next read: a reader that crossed receipts without
    /// taking them missed whatever terms and term boundaries those receipts stated.
    pub fn invalidate_terms(&mut self) {
        self.global_terms_epoch += 1;
    }

    pub fn interrupt(&mut self, at: u64) -> Vec<Emitted> {
        let mut out = Vec::new();
        while let Some((_, w)) = self.windows.pop_first() {
            Self::close(
                w,
                &mut self.unpriced,
                self.priced,
                at,
                CensorCause::ExogenousGap,
                None,
                &mut out,
            );
        }
        self.last.clear();
        self.live.clear();
        out
    }
    fn grade(&mut self, view: &View, listing: &Agreement, cut: u64, out: &mut Vec<Emitted>) {
        let Some(fix) = view.payout_fix(listing) else {
            return;
        };
        let key = scoped_key(listing.id());
        let status = (
            fix.label.clone(),
            fix.unit.quantity(&fix.value),
            fix.preliminary,
            fix.disputed,
        );
        if self.last_grade.get(&key) == Some(&status) {
            return;
        }
        self.last_grade.insert(key.clone(), status);
        if !fix.preliminary && !fix.disputed {
            // Settled undisputed listing will not print again; reclaim its trade-id dedup set.
            self.prints.remove(&key);
        }
        let pending_id = self.pending.remove(&key);
        let notice_id = if let Some((action, prev)) = self.notice.remove(&key) {
            out.push(Emitted::Label(Box::new(label(
                action,
                Kind::Retracted { label: prev },
                cut,
                0,
                false,
                cut,
            ))));
            Some(action)
        } else {
            None
        };
        let target_id = notice_id.or(pending_id);
        if fix.disputed {
            // A dispute withdraws the award. The original intervention
            // remains the subject of any later authoritative resolution.
            if let Some(id) = target_id {
                self.pending.insert(key, id);
            }
            return;
        }
        let Some(id) = target_id else {
            return;
        };
        let pay = fix.unit.quantity(&fix.value);
        let settlement = match view.listing(listing) {
            Some(declared) => self.compiler.compile(view, &declared),
            None => Err("no declaration".into()),
        };
        let mut awards = [Side::Buy, Side::Sell].map(|side| {
            let award = settlement
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|terms| terms.observed(fix, side, &Q::one()));
            match award {
                Ok(award) => Some(Box::new(award)),
                Err(reason) => {
                    *self.unpriced.entry(reason).or_default() += 1;
                    None
                }
            }
        });
        let (long, short) = (awards[0].take(), awards[1].take());
        let row = label(
            id,
            Kind::Settled {
                outcome: key.clone(),
                grade: fix.label.clone(),
                pay,
                long,
                short,
                preliminary: fix.preliminary,
            },
            cut,
            0,
            false,
            cut,
        );
        self.notice.insert(key, (id, row.id));
        out.push(Emitted::Label(Box::new(row)));
    }
    /// The terms a listing trades under for an account that can act on its
    /// origin. Terms that do not depend on the account resolve alike for
    /// every account holding terms there, and that is the common case. Where
    /// accounts are charged differently, the ones that act are those whose
    /// ledger on the origin clears in production, and the order is priced
    /// where those are charged alike. The fold never picks one account's
    /// charges over another's.
    fn terms(
        view: &View,
        origin: &str,
        code: &str,
        listing: &view::Listing,
        now: &exact::instant::UtcInstant,
    ) -> Result<ResolvedVenueTerms, String> {
        let tags = [("order_entry".to_owned(), "api".to_owned())];
        let resolve = |account: &str| {
            view.resolve_venue_terms(origin, account, code, Some(listing), &tags, now)
                .map_err(str::to_owned)
        };
        let holders = view
            .account_term_keys()
            .filter(|key| key.0 == origin)
            .map(|key| key.1.as_str())
            .collect::<BTreeSet<_>>();
        if holders.is_empty() {
            return resolve("");
        }
        let alike = |accounts: &mut dyn Iterator<Item = &str>| {
            let mut found: Option<ResolvedVenueTerms> = None;
            let mut failure = None;
            for account in accounts {
                match resolve(account) {
                    Ok(terms) => match &found {
                        Some(first) if *first != terms => return Err(None),
                        Some(_) => {}
                        None => found = Some(terms),
                    },
                    Err(reason) => failure = Some(reason),
                }
            }
            found.ok_or(failure)
        };
        match alike(&mut holders.iter().copied()) {
            Ok(terms) => return Ok(terms),
            Err(Some(reason)) => return Err(reason),
            Err(None) => {}
        }
        let mut acting = Vec::new();
        let mut refusal = None;
        for ledger in view.accounts().values() {
            if ledger.origin != origin || !holders.contains(ledger.account.as_str()) {
                continue;
            }
            match intake::clearing::domain(view, ledger) {
                Ok(domain) if domain.environment == "production" => {
                    if !acting.contains(&ledger.account.as_str()) {
                        acting.push(ledger.account.as_str());
                    }
                }
                Ok(_) => refusal = Some("its clearing domain is not production".to_owned()),
                Err(reason) => refusal = Some(reason),
            }
        }
        if acting.is_empty() {
            return Err(match refusal {
                Some(reason) => format!(
                    "accounts on the origin are charged differently and none clears in production: {reason}"
                ),
                None => "accounts on the origin are charged differently and none holds a ledger there"
                    .into(),
            });
        }
        alike(&mut acting.into_iter()).map_err(|failure| match failure {
            Some(reason) => reason,
            None => "production accounts on the origin are charged differently".into(),
        })
    }
    /// Resolve what the fold needs of a listing on an origin: its terms, its
    /// least fill, its price tick, its contract units and whether it admits
    /// a sale. A physical delivery declares its own grid, so its actions are
    /// issued even where its charges did not resolve; they are then unpriced.
    #[allow(clippy::type_complexity)]
    pub(crate) fn venue(
        view: &View,
        origin: &str,
        agreement: &Agreement,
    ) -> Result<(Result<Venue, String>, PosQ, PosQ, Q, bool), String> {
        let listing = view.listing(agreement).ok_or("no declaration")?;
        Self::venue_for(view, origin, &listing, None, &view.current_utc().ok_or("no as-of clock")?)
    }

    /// A funded action pays the charges of the account that clears it.
    /// Public observations can be priced without choosing a private account
    /// only where the applicable terms agree.
    #[allow(clippy::type_complexity)]
    pub(crate) fn venue_for(
        view: &View,
        origin: &str,
        listing: &view::Listing,
        account: Option<&str>,
        now: &exact::instant::UtcInstant,
    ) -> Result<(Result<Venue, String>, PosQ, PosQ, Q, bool), String> {
        let code = std::str::from_utf8(listing.agreement.id().code()).map_err(|_| "listing encoding")?;
        let terms = match account {
            Some(account) => {
                let tags = [("order_entry".to_owned(), "api".to_owned())];
                view.resolve_venue_terms(origin, account, code, Some(listing), &tags, now)
                    .map_err(str::to_owned)
            }
            None => Self::terms(view, origin, code, listing, now),
        };
        if let Some(d) = intake::forecast::delivery(view, listing)? {
            if d.origin != origin {
                return Err("foreign delivery".into());
            }
            let units = d.exchange.units.clone();
            let venue = terms.map(|terms| Venue::Delivery(terms, d.exchange));
            return Ok((venue, d.lot, d.tick, units, d.admits_sell));
        }
        let terms = terms?;
        let (lot, tick, units, sell) = (
            terms.least_fill.clone(),
            terms.price_tick.clone(),
            terms.contract_size.clone(),
            terms.admits_sell,
        );
        Ok((Ok(Venue::Claim(terms)), lot, tick, units, sell))
    }
    #[allow(clippy::too_many_arguments)]
    fn launch(
        &mut self,
        folded: &Folded,
        t: &Transition,
        listing_id: &Agreement,
        book_cut: u64,
        extent: BookExtent,
        key: &Market,
        out: &mut Vec<Emitted>,
    ) -> Result<(), String> {
        if self.arrival_only
            && self.routes.arrival_ns(&key.0, t.cut).filter(|ns| *ns > 0).is_none()
            && self.routes.round_trip_ns(&key.0, t.cut).filter(|ns| *ns > 0).is_none()
        {
            return Ok(());
        }
        let (arrival_ns, horizons) = self.delays(&key.0, t.cut, &self.horizons);
        self.launch_with(
            folded, t, listing_id, book_cut, extent, key, arrival_ns, horizons, 1, out,
        )
    }

    fn origin_epoch(&self, origin: &str) -> u64 {
        let mut e = 0;
        if let Some(&v) = self.origin_terms_epoch.get(origin) {
            e = v;
        }
        e
    }

    fn key_epoch(&self, key: &Key) -> u64 {
        let mut e = 0;
        if let Some(&v) = self.agreement_epoch.get(key) {
            e = v;
        }
        e
    }

    fn cache_valid(
        &self,
        cached: &CachedTerms,
        origin: &str,
        extent: BookExtent,
        now: &exact::instant::UtcInstant,
    ) -> bool {
        if cached.extent != extent
            || cached.global_epoch != self.global_terms_epoch
            || cached.origin_epoch != self.origin_epoch(origin)
        {
            return false;
        }
        if let Some(close) = &cached.close {
            if !now.strictly_before(close) {
                return false;
            }
        }
        for (k, e) in &cached.targets {
            if self.key_epoch(k) != *e {
                return false;
            }
        }
        true
    }

    fn note_terms_invalidation(&mut self, view: &View, op: &Op) {
        let now_utc = view.current_utc();
        let mut note_boundary = |ts: &exact::instant::UtcInstant| {
            if now_utc.as_ref().is_none_or(|now| now.strictly_before(ts)) {
                self.term_boundaries.note(ts);
            }
        };
        match op {
            Op::Advance
            | Op::RetireSubscription { .. }
            | Op::RetireStreamBooks { .. }
            | Op::RetireSessionBooks
            | Op::Observation(_)
            | Op::DecisionReceipt { .. }
            | Op::OrderEntered { .. }
            | Op::LiquidityReservation { .. }
            | Op::BindEntry { .. }
            | Op::RetireKeeperStream { .. }
            | Op::HistoryRevision { .. }
            | Op::HistoryCoverage { .. }
            | Op::CatalogRetention { .. }
            | Op::PinListing { .. }
            | Op::OpenSet { .. } => {}
            Op::KeeperDelivery(_) => {
                self.global_terms_epoch += 1;
            }
            Op::DesignateAccount { origin, .. } => {
                *self.origin_terms_epoch.entry(origin.clone()).or_default() += 1;
            }
            Op::Apply { event, .. } => match event {
                Event::BookSnapshot { .. }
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
                | Event::AccountSourceServed { .. }
                | Event::OrderSubmitted { .. }
                | Event::OrderDispatched { .. }
                | Event::ForecastIssued { .. }
                | Event::AccountLifecycle { .. } => {}
                Event::ListingDeclared { listing, .. }
                | Event::Determination { listing, .. }
                | Event::SettlementFinalized { listing } => {
                    *self
                        .agreement_epoch
                        .entry(scoped_key(listing.id()))
                        .or_default() += 1;
                }
                Event::AgreementTerms { agreement, .. } => {
                    *self
                        .agreement_epoch
                        .entry(scoped_key(agreement.id()))
                        .or_default() += 1;
                }
                Event::LifecycleSignal {
                    target,
                    effective_at,
                    ..
                } => {
                    *self
                        .agreement_epoch
                        .entry(scoped_key(target.id()))
                        .or_default() += 1;
                    if let Some(ts) = effective_at {
                        note_boundary(ts);
                    }
                }
                Event::AccountTerms {
                    replace_scope,
                    origin,
                    account,
                    scope,
                    params,
                } => {
                    let slot = (origin.clone(), account.clone(), scoped_key(scope.id()));
                    let changed = if *replace_scope {
                        match self.last_account_terms.get(&slot) {
                            Some(prev) if prev == params => false,
                            _ => {
                                self.last_account_terms.insert(slot, params.clone());
                                true
                            }
                        }
                    } else {
                        self.last_account_terms.remove(&slot);
                        true
                    };
                    if changed {
                        *self.origin_terms_epoch.entry(origin.clone()).or_default() += 1;
                    }
                }
                Event::Maintenance { origin, active } => {
                    if self.last_maintenance.get(origin) != Some(active) {
                        self.last_maintenance.insert(origin.clone(), *active);
                        *self.origin_terms_epoch.entry(origin.clone()).or_default() += 1;
                    }
                }
                Event::VenueTermDeclared(rec) => {
                    if !matches!(rec.rule, view::VenueTermRule::RestingReward(_)) {
                        self.global_terms_epoch += 1;
                        if matches!(
                            rec.rule,
                            view::VenueTermRule::SharedBookMirror(_)
                                | view::VenueTermRule::CapitalEnvironment(_)
                        ) {
                            for cite in &rec.provenance {
                                self.cited_term_sources
                                    .insert(scoped_key(cite.version.source.id()));
                            }
                        }
                        if let Some(ts) = &rec.effective_from {
                            note_boundary(ts);
                        }
                        if let Some(ts) = &rec.effective_until {
                            note_boundary(ts);
                        }
                    }
                }
                Event::SourceServed { source, .. } | Event::SourceUnavailable { source, .. } => {
                    if self.cited_term_sources.contains(&scoped_key(source.id())) {
                        self.global_terms_epoch += 1;
                    }
                }
                Event::WordStated { .. } => {
                    self.global_terms_epoch += 1;
                }
            },
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn resolve_launch(
        &self,
        folded: &Folded,
        resolver: Option<&mut view::ListingResolver<'_>>,
        listing_id: &Agreement,
        book_cut: u64,
        extent: BookExtent,
        key: &Market,
        now: &exact::instant::UtcInstant,
    ) -> CachedTerms {
        let view = &folded.view;
        let global_epoch = self.global_terms_epoch;
        let origin_epoch = self.origin_epoch(&key.0);
        let mut target_keys: Vec<Key> = vec![key.1.clone()];
        let mut close: Option<exact::instant::UtcInstant> = None;
        let resolved = (|| -> Result<ResolvedLaunch, String> {
            let listing = match resolver {
                Some(r) => r.listing_at(listing_id, now),
                None => view.listing_at(listing_id, now),
            }
            .ok_or("no declaration")?;
            for p in &listing.params {
                if let exact::schema::ParamValue::Agreement { agreement } = &p.value {
                    let ak = scoped_key(agreement.id());
                    if !target_keys.contains(&ak) {
                        target_keys.push(ak);
                    }
                }
            }
            if let view::state::ScheduledTradingClose::Declared(c) =
                listing.scheduled_trading_close()
            {
                close = Some(c);
            }
            match extent {
                BookExtent::Full => {
                    let execution = folded
                        .execution_book_with_listing(&key.0, &listing, now)
                        .ok_or("retired or disputed book")?;
                    if execution.mirror.is_some() || execution.authority.cut != book_cut {
                        return Err("mirror is not additional physical capacity".into());
                    }
                }
                BookExtent::Top => {
                    if listing_stopped(view, &key.0, listing_id) {
                        return Err("retired or disputed book".into());
                    }
                    if view
                        .shared_book_mirror_binding_with_listing(&key.0, &listing, now)
                        .map_err(|_| "retired or disputed book")?
                        .is_some()
                    {
                        return Err("mirror is not additional physical capacity".into());
                    }
                }
            }
            let (venue, lot, tick, units, admits_sell) =
                Self::venue_for(view, &key.0, &listing, None, now)?;
            let conditions = view::terms::OrderConditions::read(&listing, &units)?;
            Ok(ResolvedLaunch {
                venue: venue.map(Arc::new),
                lot,
                tick,
                admits_sell,
                conditions,
            })
        })();
        let targets = target_keys
            .into_iter()
            .map(|k| {
                let e = self.key_epoch(&k);
                (k, e)
            })
            .collect();
        CachedTerms {
            global_epoch,
            origin_epoch,
            targets,
            extent,
            close,
            resolved,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn launch_with(
        &mut self,
        folded: &Folded,
        t: &Transition,
        listing_id: &Agreement,
        book_cut: u64,
        extent: BookExtent,
        key: &Market,
        arrival_ns: Option<u64>,
        horizons: Arc<[u64]>,
        request_one_in: u64,
        out: &mut Vec<Emitted>,
    ) -> Result<(), String> {
        self.launch_with_filter(
            folded,
            t,
            listing_id,
            book_cut,
            extent,
            key,
            arrival_ns,
            horizons,
            request_one_in,
            LaunchFilter::default(),
            out,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn launch_with_filter(
        &mut self,
        folded: &Folded,
        t: &Transition,
        listing_id: &Agreement,
        book_cut: u64,
        extent: BookExtent,
        key: &Market,
        arrival_ns: Option<u64>,
        horizons: Arc<[u64]>,
        request_one_in: u64,
        filter: LaunchFilter,
        out: &mut Vec<Emitted>,
    ) -> Result<(), String> {
        let view = &folded.view;
        let now = view.current_utc().ok_or("no as-of clock")?;
        let cached_hit = self
            .windows
            .get(key)
            .and_then(|w| w.cached_terms.as_ref())
            .filter(|c| self.cache_valid(c, &key.0, extent, &now))
            .map(|c| c.resolved.clone());
        let resolved = match cached_hit {
            Some(r) => r?,
            None => {
                let fresh =
                    self.resolve_launch(folded, None, listing_id, book_cut, extent, key, &now);
                let out_res = fresh.resolved.clone();
                if let Some(w) = self.windows.get_mut(key) {
                    w.cached_terms = Some(fresh);
                }
                out_res?
            }
        };
        let ResolvedLaunch {
            venue,
            lot,
            tick,
            admits_sell: sell,
            conditions,
        } = resolved;
        let last_print = self.last.get(key).cloned();
        let covered = self.live.contains(&key.0);
        if let Some(&last_h) = horizons.last() {
            self.max_horizon_ns = self.max_horizon_ns.max(last_h);
        }
        let w = self.windows.get_mut(key).ok_or("missing window")?;
        let base = Arc::new(Baseline {
            bid: w.depth.bids.first().map(|l| l.price.clone()),
            ask: w.depth.asks.first().map(|l| l.price.clone()),
            last_print,
        });
        w.venue = match venue {
            Ok(venue) => Some(venue),
            Err(reason) => {
                *self.unpriced.entry(reason).or_default() += 1;
                None
            }
        };
        w.posting = w.venue.as_deref().map(Posting::from_venue);
        w.lot = Some(lot.clone());
        for side in [Side::Buy, Side::Sell] {
            if side == Side::Sell && !sell {
                continue;
            }
            if filter.side.is_some_and(|want| want != side) {
                continue;
            }
            for mode in [LimitMode::IOC, LimitMode::GTC, LimitMode::POST_ONLY] {
                if filter.immediate.is_some_and(|want| want != mode.immediate())
                    || filter.post_only.is_some_and(|want| want != mode.post_only)
                {
                    continue;
                }
                if let Err(reason) = conditions.limit_mode(mode.post_only, mode.immediate()) {
                    *self.refusals.entry(reason.into()).or_default() += 1;
                    continue;
                }
                let offers = (side == Side::Buy) == mode.immediate();
                let displayed = w.depth.asks_or_bids(offers);
                let round = if offers {
                    exact::amount::Rounding::Up
                } else {
                    exact::amount::Rounding::Down
                };
                let limit_at = |place: usize| {
                    displayed
                        .get(place)
                        .map(|level| round.apply(&tick, &level.price))
                };
                // The best limit: the levels at the front that round to one price.
                let Some(best) = limit_at(0) else {
                    continue;
                };
                let mut front = 0;
                while limit_at(front + 1).as_ref() == Some(&best) {
                    front += 1;
                }
                let drawn = if filter.best_only {
                    None
                } else {
                    let mut seed = Sha256::new();
                    seed.update(b"observable limit v1");
                    seed.update(t.cut.to_le_bytes());
                    for bytes in [key.0.as_bytes(), &key.1 .0, &key.1 .1] {
                        field(&mut seed, bytes)
                    }
                    seed.update([
                        u8::from(side == Side::Buy),
                        u8::from(mode.immediate()),
                        u8::from(mode.post_only),
                    ]);
                    let mut draws = Draws {
                        seed: seed.finalize(),
                        next: 0,
                    };
                    // One limit behind the best, where the place drawn ends the
                    // levels that round to its price.
                    behind(&mut draws, displayed.len()).filter(|(place, _)| {
                        *place > front && limit_at(*place) != limit_at(*place + 1)
                    })
                };
                let mut available = Q::zero();
                let mut counted = 0;
                for (place, interior_one_in) in [Some((front, 1)), drawn].into_iter().flatten() {
                    for level in &displayed[counted..=place] {
                        available = available.add(&level.qty);
                    }
                    counted = place + 1;
                    let Some(limit) = limit_at(place) else {
                        continue;
                    };
                    if !mode.immediate()
                        && match side {
                            Side::Buy => base
                                .ask
                                .as_ref()
                                .is_some_and(|a| limit.compare(a) != Cmp::Less),
                            Side::Sell => base
                                .bid
                                .as_ref()
                                .is_some_and(|b| limit.compare(b) != Cmp::Greater),
                        }
                    {
                        continue;
                    }
                    let range = conditions.lots(&lot, &limit, &available)?;
                    if !range.contains(&range.last) {
                        continue;
                    }
                    let one_in = request_one_in
                        .checked_mul(interior_one_in)
                        .ok_or("sampling denominator overflow")?;
                    let inclusion_prob = inclusion_probability(one_in)?;
                    let action = Arc::new(Action {
                        cut: t.cut,
                        at: Stamp {
                            wall_ns: t.stamp.wall_ns,
                            monotonic_ns: t.stamp.monotonic_ns,
                        },
                        origin: key.0.clone(),
                        listing: key.1.clone(),
                        side,
                        mode,
                        limit,
                        quantity: lot.to_q().mul(&range.last),
                        book_seq: book_cut,
                        arrival_ns,
                        source: filter.source.clone(),
                        lot: lot.clone(),
                        first_lots: range.first,
                        last_lots: range.last,
                        horizons: horizons.clone(),
                        one_in,
                        inclusion_prob,
                    });
                    let id = action.id();
                    self.serial += 1;
                    w.open(
                        self.serial,
                        Trial {
                            action: action.clone(),
                            id,
                            quantity: Q::zero(),
                            own: None,
                            covered,
                            witness: None,
                            flow: VecDeque::new(),
                            through: Q::zero(),
                            cursor: 0,
                        },
                    );
                    out.push(Emitted::Action(action, base.clone()));
                    if view.payout_fix(listing_id).is_none() {
                        self.pending.entry(key.1.clone()).or_insert(id);
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether [`Self::request`] on the book standing on `(origin, listing)` now resolves what it
    /// launches trials on, and if not, the reason it would refuse: the same checks of the book,
    /// in the same order, and the same resolution of its declaration and terms, cached per market
    /// under the epochs that resolution is cached under, so it is resolved again only where a
    /// declaration, a venue's terms or a scheduled close moved. A sample draws only from books
    /// this admits, so its stated chance is a chance among books a request labels.
    pub fn labelable(&mut self, folded: &Folded, origin: &str, listing: &Agreement) -> Result<(), String> {
        self.labelable_inner(folded, None, origin, listing)
    }

    /// Same as [`Self::labelable`], sharing `resolver`'s cached parent walks across sibling
    /// listings checked during the same recount tick.
    pub fn labelable_with(
        &mut self,
        folded: &Folded,
        resolver: &mut view::ListingResolver<'_>,
        origin: &str,
        listing: &Agreement,
    ) -> Result<(), String> {
        self.labelable_inner(folded, Some(resolver), origin, listing)
    }

    fn labelable_inner(
        &mut self,
        folded: &Folded,
        resolver: Option<&mut view::ListingResolver<'_>>,
        origin: &str,
        listing: &Agreement,
    ) -> Result<(), String> {
        let view = &folded.view;
        if listing_stopped(view, origin, listing) {
            return Err("no standing book".into());
        }
        if view.payout_fix(listing).is_some() {
            return Err("a fixed listing".into());
        }
        let (extent, book_cut) = if let Some(book) = folded.market.book(origin, listing) {
            (BookExtent::Full, book.cut)
        } else if let Some(top) = folded.market.top(origin, listing) {
            (BookExtent::Top, top.cut)
        } else {
            return Err("no standing book".into());
        };
        let now = view.current_utc().ok_or("no as-of clock")?;
        let key = (origin.to_owned(), scoped_key(listing.id()));
        if let Some(cached) = self
            .admitted
            .get(&key)
            .filter(|cached| self.cache_valid(cached, origin, extent, &now))
        {
            return cached.resolved.as_ref().map(|_| ()).map_err(Clone::clone);
        }
        let fresh = self.resolve_launch(folded, resolver, listing, book_cut, extent, &key, &now);
        let verdict = fresh.resolved.as_ref().map(|_| ()).map_err(Clone::clone);
        self.admitted.insert(key, fresh);
        verdict
    }

    /// Issue the counterfactual orders the book standing on `(origin, listing)` at `t.cut`
    /// admits, labelled at `delays` (plus the route's measured arrival and delays).
    /// Each emitted order carries `one_in = request_one_in * interior_one_in` and exact
    /// `inclusion_prob = 1 / one_in`. Call after `Fold::step` of the same transition on a panel
    /// built with `Fold::on_request`.
    pub fn request(
        &mut self,
        folded: &Folded,
        t: &Transition,
        origin: &str,
        listing: &Agreement,
        delays: &[u64],
        one_in: u64,
    ) -> Result<Vec<Emitted>, String> {
        if self.auto_issue {
            return Err("a request to a panel that issues at every change".into());
        }
        self.request_inner(
            folded,
            t,
            origin,
            listing,
            delays,
            one_in,
            LaunchFilter::default(),
        )
    }

    /// Issue best-touch counterfactual orders for one leg of a live executable single- or
    /// multi-leg (`K >= 1`) joint candidate at `t.cut` with a distinct `scope_tag`, ensuring zero
    /// `ActionId` collisions with single-leg counterfactual trials issued on the same book/cut.
    #[allow(clippy::too_many_arguments)]
    pub fn request_joint_leg(
        &mut self,
        folded: &Folded,
        t: &Transition,
        origin: &str,
        listing: &Agreement,
        delays: &[u64],
        scope_tag: u64,
        side: Option<Side>,
        immediate: Option<bool>,
        post_only: Option<bool>,
    ) -> Result<Vec<Emitted>, String> {
        self.request_inner(
            folded,
            t,
            origin,
            listing,
            delays,
            1,
            LaunchFilter {
                source: Source::CounterfactualJoint { scope_tag },
                best_only: true,
                side,
                immediate,
                post_only,
            },
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn request_inner(
        &mut self,
        folded: &Folded,
        t: &Transition,
        origin: &str,
        listing: &Agreement,
        delays: &[u64],
        one_in: u64,
        filter: LaunchFilter,
    ) -> Result<Vec<Emitted>, String> {
        let view = &folded.view;
        if t.cut.checked_add(1) != Some(view.cut_u64()) {
            return Err("future view for market observation".into());
        }
        if one_in == 0
            || delays.is_empty()
            || delays[0] == 0
            || delays
                .iter()
                .zip(delays.iter().skip(1))
                .any(|(a, b)| a >= b)
        {
            return Err("a request with no chance or delays not strictly increasing".into());
        }
        if listing_stopped(view, origin, listing) {
            return Err("no standing book".into());
        }
        if view.payout_fix(listing).is_some() {
            return Err("a fixed listing".into());
        }
        let (extent, stream, epoch, run, book_cut, depth) =
            if let Some(book) = folded.market.book(origin, listing) {
                (
                    BookExtent::Full,
                    book.stream_id,
                    book.epoch,
                    book.sequence_run,
                    book.cut,
                    Depth::at(book),
                )
            } else if let Some(top) = folded.market.top(origin, listing) {
                (
                    BookExtent::Top,
                    top.stream_id,
                    top.epoch,
                    None,
                    top.cut,
                    Depth::top(top),
                )
            } else {
                return Err("no standing book".into());
            };
        let mut out = Vec::new();
        let now = t.stamp.monotonic_ns;
        let key = (origin.to_owned(), scoped_key(listing.id()));
        if self.windows.get(&key).is_some_and(|w| {
            w.extent != extent
                || w.stream != stream
                || w.epoch != epoch
                || w.run != run
                || w.stamp > now
        }) {
            self.censor(&key, t.cut, CensorCause::ExogenousGap, Some(now), &mut out);
        }
        let w = self.windows.entry(key.clone()).or_insert_with(|| Window {
            extent,
            stream,
            epoch,
            run,
            stamp: now,
            depth: depth.clone(),
            venue: None,
            posting: None,
            lot: None,
            cached_terms: None,
            trials: BTreeMap::new(),
            due: BTreeSet::new(),
            own: BTreeMap::new(),
            bids: BTreeSet::new(),
            offers: BTreeSet::new(),
        });
        while let Some((due, serial)) = w.due.first().copied().filter(|(due, _)| *due <= now) {
            w.due.pop_first();
            let book = if due < now { &w.depth } else { &depth };
            let mut terms = Terms {
                venue: w.venue.as_deref(),
                unpriced: &mut self.unpriced,
                priced: self.priced,
            };
            if let Some(trial) = w.trials.get_mut(&serial) {
                trial.mark(&mut terms, t.cut, book, CensorCause::None, Some(now), &mut out);
            }
            w.advance(serial);
        }
        w.depth = depth;
        w.stamp = now;
        let (arrival_ns, horizons) = self.delays(origin, t.cut, delays);
        let result = self.launch_with_filter(
            folded, t, listing, book_cut, extent, &key, arrival_ns, horizons, one_in, filter,
            &mut out,
        );
        if self
            .windows
            .get(&key)
            .is_some_and(|w| w.trials.is_empty())
        {
            self.windows.remove(&key);
        }
        result?;
        Ok(out)
    }
    /// The venue names one of the desk's registered orders: its reports under
    /// that name label the action issued at registration.
    fn own(&mut self, origin: &str, order: &str, client: &str) -> Result<(), String> {
        let slot = (origin.to_owned(), order.to_owned());
        if self.orders.contains_key(&slot) {
            return Ok(());
        }
        let bound = self
            .registered
            .get(client)
            .cloned()
            .ok_or("own order was not registered before it was sent")?;
        self.orders.insert(slot, bound);
        Ok(())
    }
    /// An own order terminated before or at venue admission (`PreSendRefused` or
    /// `VenueRejected`): zero exposure exists at the venue, its realized fill is
    /// identically zero at zero cost, and any subsequent fill report is refused.
    fn rejected_own(
        &mut self,
        t: &Transition,
        origin: &str,
        client: &str,
        out: &mut Vec<Emitted>,
    ) -> Result<(), String> {
        let Some((key, id)) = self.registered.get(client).cloned() else {
            return Err("rejection on an own order the fold did not issue".into());
        };
        if key.0 != origin {
            return Err("rejection origin differs from registered own order".into());
        }
        let w = self
            .windows
            .get_mut(&key)
            .ok_or("own rejection after its market was interrupted")?;
        let trial = w
            .own
            .get(&id)
            .and_then(|serial| w.trials.get_mut(serial))
            .ok_or("own rejection after its last registered delay")?;
        let own = trial.own.as_mut().expect("indexed own order");
        if own.latest().quantity.is_positive() {
            return Err("refused or rejected own order already has a fill".into());
        }
        let elapsed = t
            .stamp
            .monotonic_ns
            .checked_sub(trial.action.at.monotonic_ns)
            .ok_or("own rejection stamped before its order")?;
        let rejected = Execution {
            quantity: Q::zero(),
            paid: Some(Q::zero()),
            witness: Some(t.cut),
            terminated: true,
        };
        out.push(Emitted::Label(Box::new(make_label(
            trial.id,
            own.report(elapsed, rejected),
            LabelTiming {
                usable: t.cut,
                horizon_ns: elapsed,
                censored: false,
                censor_cause: CensorCause::None,
                elapsed_ns: Some(elapsed),
                observed_through: t.cut,
                change: true,
            },
        ))));
        Ok(())
    }
    /// The venue reports a fill on one of the desk's own orders.
    #[allow(clippy::too_many_arguments)]
    fn filled(
        &mut self,
        t: &Transition,
        origin: &str,
        order: &str,
        side: Side,
        price: &Q,
        quantity: &Q,
        fee: &Q,
        out: &mut Vec<Emitted>,
    ) -> Result<(), String> {
        let Some((key, id)) = self.orders.get(&(origin.to_owned(), order.to_owned())) else {
            return Err("fill on an order the fold did not issue".into());
        };
        let w = self
            .windows
            .get_mut(key)
            .ok_or("own fill after its market was interrupted")?;
        let trial = w
            .own
            .get(id)
            .and_then(|serial| w.trials.get_mut(serial))
            .ok_or("own fill after its last registered delay")?;
        let own = trial.own.as_mut().expect("indexed own order");
        let last = own.latest();
        if last.terminated {
            return Err("fill on a refused or rejected own order".into());
        }
        // The venue's stated fee is the charge; the principal is its price.
        let posted = match &w.posting {
            Some(posting) => {
                let unit = match posting.basis.as_ref().map_err(Clone::clone)? {
                    PostingBasis::Claim(terms) => match terms.outlay(side, price) {
                        exact::opt::Opt::Some { value } => value,
                        exact::opt::Opt::None => {
                            return Err("own fill outside the native payout range".into())
                        }
                    },
                    PostingBasis::Delivery(size) => match side {
                        Side::Buy => price.mul(size),
                        Side::Sell => price.mul(size).neg(),
                    },
                };
                Some(exact::funding::fill_debit(quantity, &unit, fee, &posting.grid).neg())
            }
            None => None,
        };
        let paid = match (&last.paid, posted) {
            (Some(paid), Some(posted)) => Some(paid.add(&posted)),
            _ => None,
        };
        let elapsed = t
            .stamp
            .monotonic_ns
            .checked_sub(trial.action.at.monotonic_ns)
            .ok_or("own fill stamped before its order")?;
        let filled = Execution {
            quantity: last.quantity.add(quantity),
            paid,
            witness: Some(t.cut),
            terminated: false,
        };
        out.push(Emitted::Label(Box::new(make_label(
            trial.id,
            own.report(elapsed, filled),
            LabelTiming {
                usable: t.cut,
                horizon_ns: elapsed,
                censored: false,
                censor_cause: CensorCause::None,
                elapsed_ns: Some(elapsed),
                observed_through: t.cut,
                change: true,
            },
        ))));
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn advance_window(
        &mut self,
        folded: &Folded,
        t: &Transition,
        key: &Market,
        listing: &Agreement,
        extent: BookExtent,
        stream: u64,
        epoch: u64,
        run: Option<u64>,
        book_cut: u64,
        depth: Depth,
        now: u64,
        out: &mut Vec<Emitted>,
    ) {
        let view = &folded.view;
        if self.windows.get(key).is_some_and(|w| {
            w.extent != extent
                || w.stream != stream
                || w.epoch != epoch
                || w.run != run
                || w.stamp > now
        }) {
            self.censor(key, t.cut, CensorCause::ExogenousGap, Some(now), out);
        }
        let w = self.windows.entry(key.clone()).or_insert_with(|| Window {
            extent,
            stream,
            epoch,
            run,
            stamp: now,
            depth: depth.clone(),
            venue: None,
            posting: None,
            lot: None,
            cached_terms: None,
            trials: BTreeMap::new(),
            due: BTreeSet::new(),
            own: BTreeMap::new(),
            bids: BTreeSet::new(),
            offers: BTreeSet::new(),
        });
        while let Some((due, serial)) = w.due.first().copied().filter(|(due, _)| *due <= now) {
            w.due.pop_first();
            // A delay due before this instant met the book which stood
            // then: this update proves it stood, it is not that book.
            let book = if due < now { &w.depth } else { &depth };
            let mut terms = Terms {
                venue: w.venue.as_deref(),
                unpriced: &mut self.unpriced,
                priced: self.priced,
            };
            if let Some(trial) = w.trials.get_mut(&serial) {
                trial.mark(&mut terms, t.cut, book, CensorCause::None, Some(now), out);
            }
            w.advance(serial);
        }
        w.depth = depth;
        w.stamp = now;
        if !self.auto_issue {
            if w.trials.is_empty() {
                self.windows.remove(key);
            }
            return;
        }
        if view.payout_fix(listing).is_some() {
            if w.trials.is_empty() {
                self.windows.remove(key);
                self.last.remove(key);
            } else {
                w.depth = Depth::default();
            }
            return;
        }
        if !self.overlapping && w.trials.values().any(|trial| trial.own.is_none()) {
            return;
        }
        if let Err(reason) = self.launch(folded, t, listing, book_cut, extent, key, out) {
            *self.refusals.entry(reason).or_default() += 1;
        }
        if let Some(w) = self.windows.get_mut(key) {
            if w.trials.is_empty() {
                if w.cached_terms.is_none() {
                    self.windows.remove(key);
                } else {
                    w.depth = Depth::default();
                }
            }
        }
    }

    /// Step once after the canonical transition, using the view at exactly its cut.
    pub fn step(&mut self, folded: &Folded, t: &Transition) -> Result<Vec<Emitted>, String> {
        self.step_with_prints(folded, t, |_| {})
    }

    /// Let the execution model see the same identified prints as the
    /// markout experiment, after de-duplication across market streams.
    pub fn step_with_prints(
        &mut self,
        folded: &Folded,
        t: &Transition,
        mut on_print: impl FnMut(&Event),
    ) -> Result<Vec<Emitted>, String> {
        let view = &folded.view;
        if t.cut.checked_add(1) != Some(view.cut_u64()) {
            return Err("future view for market observation".into());
        }
        let mut out = Vec::new();
        let now = t.stamp.monotonic_ns;
        let accounts = view.accounts().len();
        if accounts != self.account_count {
            self.account_count = accounts;
            self.global_terms_epoch += 1;
        }
        // Only the boundaries this reading has passed are visited: none on
        // almost every receipt, however many listings state future terms.
        if !self.term_boundaries.is_empty() {
            if let Some(now_utc) = view.current_utc() {
                if self.term_boundaries.pass(&now_utc) {
                    self.global_terms_epoch += 1;
                }
            }
        }
        let mut updates = BTreeMap::new();
        let mut notices = BTreeMap::new();
        let mut lifecycles = BTreeMap::new();
        for op in &t.ops {
            self.note_terms_invalidation(view, op);
            if let Op::RetireSessionBooks = op {
                out.extend(self.interrupt(t.cut));
            }
            if let Op::RetireStreamBooks { origin, stream_id } = op {
                let keys = self
                    .windows
                    .iter()
                    .filter(|(key, w)| key.0 == *origin && w.stream == *stream_id)
                    .map(|(key, _)| key.clone())
                    .collect::<Vec<_>>();
                for key in keys {
                    self.censor(&key, t.cut, CensorCause::ExogenousGap, Some(now), &mut out);
                    if let Some(w) = self.windows.get_mut(&key) {
                        if w.trials.is_empty() {
                            if w.cached_terms.is_none() {
                                self.windows.remove(&key);
                            } else {
                                w.depth = Depth::default();
                            }
                        }
                    }
                }
                // A retired stream may have carried the origin's prints. Rests
                // still waiting on that origin are no longer observed.
                self.live.remove(origin);
                for (key, w) in &mut self.windows {
                    if key.0 == *origin {
                        for trial in w.trials.values_mut() {
                            trial.covered &= trial.witness.is_some();
                        }
                    }
                }
            }
            if let Op::OrderEntered {
                key,
                listing,
                side,
                immediate,
                post_only,
                limit,
                quantity,
                decision,
                ..
            } = op
            {
                let mode = match (*immediate, *post_only) {
                    (true, false) => Ok(LimitMode::IOC),
                    (false, true) => Ok(LimitMode::POST_ONLY),
                    (false, false) => Ok(LimitMode::GTC),
                    (true, true) => Err("own order both immediate and resting only".to_owned()),
                };
                let decision = decision.clone();
                let issued = match (listing, mode) {
                    (Some(listing), Ok(mode)) => self.register(
                        folded, t, &key.0, listing, &key.2, decision, mode, *side, limit, quantity,
                    ),
                    (None, _) => Err("own order on a listing with no declaration".into()),
                    (Some(_), Err(reason)) => Err(reason),
                };
                match issued {
                    Ok(action) => out.push(action),
                    Err(reason) => *self.refusals.entry(reason).or_default() += 1,
                }
            }
            if let Op::RetireSubscription {
                origin,
                listing,
                stream_id,
                extent,
            } = op
            {
                let key = (origin.clone(), scoped_key(listing.id()));
                if self
                    .windows
                    .get(&key)
                    .is_some_and(|w| w.stream == *stream_id && w.extent == *extent)
                {
                    self.censor(&key, t.cut, CensorCause::ExogenousGap, Some(now), &mut out);
                    if let Some(w) = self.windows.get_mut(&key) {
                        if w.trials.is_empty() {
                            if w.cached_terms.is_none() {
                                self.windows.remove(&key);
                            } else {
                                w.depth = Depth::default();
                            }
                        }
                    }
                }
            }
            let Some(event) = op.event() else { continue };
            if let Event::Determination { listing, .. } | Event::SettlementFinalized { listing } =
                event
            {
                notices.insert(scoped_key(listing.id()), listing);
            }
            if let Event::LifecycleSignal { origin, target, .. } = event {
                lifecycles.insert((origin.clone(), scoped_key(target.id())), target);
            }
            if let Event::BookSnapshot {
                origin, listing, ..
            }
            | Event::BookUpdates {
                origin, listing, ..
            } = event
            {
                updates.insert((origin.clone(), scoped_key(listing.id())), listing);
            }
            if let Event::OrderState {
                origin,
                order_id,
                client_order_id,
                ..
            } = event
            {
                if let Err(reason) = self.own(origin, order_id, client_order_id) {
                    *self.refusals.entry(reason).or_default() += 1;
                }
            }
            if let Event::OrderDispatched {
                client_order_id,
                origin,
                outcome: DispatchOutcome::PreSendRefused | DispatchOutcome::VenueRejected,
                ..
            } = event
            {
                if let Err(reason) = self.rejected_own(t, origin, client_order_id, &mut out) {
                    *self.refusals.entry(reason).or_default() += 1;
                }
            }
            if let Event::Fill {
                origin,
                order_id,
                side,
                price,
                qty,
                fee,
                ..
            } = event
            {
                if let Err(reason) =
                    self.filled(t, origin, order_id, *side, price, qty, fee, &mut out)
                {
                    *self.refusals.entry(reason).or_default() += 1;
                }
            }
            if let Event::TradePrint {
                origin,
                listing,
                price,
                trade_id,
                qty,
                ..
            } = event
            {
                let key = (origin.clone(), scoped_key(listing.id()));
                if trade_id.is_empty() {
                    continue;
                }
                let retention_ns = self.max_horizon_ns.max(MIN_PRINT_DEDUP_NS);
                while let Some((seen_ns, _, _)) = self.print_order.front() {
                    if !now
                        .checked_sub(*seen_ns)
                        .is_some_and(|age| age > retention_ns)
                    {
                        break;
                    }
                    if let Some((_, old_listing, old_id)) = self.print_order.pop_front() {
                        if let Some(set) = self.prints.get_mut(&old_listing) {
                            set.remove(&old_id);
                            if set.is_empty() {
                                self.prints.remove(&old_listing);
                            }
                        }
                    }
                }
                let digest = print_digest(origin, &key.1, trade_id);
                if !self.prints.entry(key.1.clone()).or_default().insert(digest) {
                    continue;
                }
                self.print_order.push_back((now, key.1.clone(), digest));
                on_print(event);
                self.live.insert(origin.clone());
                self.last.insert(key.clone(), price.clone());
                if let Some(w) = self.windows.get_mut(&key).filter(|_| qty.is_positive()) {
                    // An observed print strictly through the price is a distinct event
                    // from a queue fill. A trade at the price says nothing about priority.
                    let at = Limit(price.clone());
                    let above = w
                        .bids
                        .range((Bound::Excluded((at.clone(), u64::MAX)), Bound::Unbounded));
                    let below = w.offers.range(..(at, u64::MIN));
                    let mut saturated: Vec<(Side, Limit, u64)> = Vec::new();
                    for (_, serial) in above.chain(below) {
                        let Some(trial) = w.trials.get_mut(serial) else {
                            continue;
                        };
                        if trial.action.at.monotonic_ns < now
                            && trial.through.compare(&trial.action.quantity) == Cmp::Less
                        {
                            trial.through = trial.through.add(qty);
                            trial.flow.push_back((now, t.cut, qty.clone()));
                            if trial.through.compare(&trial.action.quantity) != Cmp::Less {
                                saturated.push((
                                    trial.action.side,
                                    Limit(trial.action.limit.clone()),
                                    *serial,
                                ));
                            }
                        }
                    }
                    for (side, limit, serial) in saturated {
                        match side {
                            Side::Buy => w.bids.remove(&(limit, serial)),
                            Side::Sell => w.offers.remove(&(limit, serial)),
                        };
                    }
                }
            }
        }
        for (market, listing) in lifecycles {
            if let Some(cause) = listing_stop_cause(view, &market.0, listing) {
                self.censor(&market, t.cut, cause, Some(now), &mut out);
            }
        }
        for (key, listing) in notices {
            for market in self
                .windows
                .keys()
                .filter(|m| m.1 == key)
                .cloned()
                .collect::<Vec<_>>()
            {
                self.censor(&market, t.cut, CensorCause::MarketEnded, Some(now), &mut out);
            }
            self.grade(view, listing, t.cut, &mut out);
        }
        for (key, listing) in updates {
            if !self.auto_issue && !self.windows.contains_key(&key) {
                continue;
            }
            if self.arrival_only
                && !self.windows.contains_key(&key)
                && self.routes.arrival_ns(&key.0, t.cut).filter(|ns| *ns > 0).is_none()
                && self.routes.round_trip_ns(&key.0, t.cut).filter(|ns| *ns > 0).is_none()
            {
                continue;
            }
            if let Some(cause) = listing_stop_cause(view, &key.0, listing) {
                self.censor(&key, t.cut, cause, Some(now), &mut out);
                continue;
            }
            if let Some(book) = folded.market.book(&key.0, listing) {
                // If this listing upgraded from top-of-book to full depth,
                // close the top-of-book window first.
                if self
                    .windows
                    .get(&key)
                    .is_some_and(|w| w.extent != BookExtent::Full)
                {
                    self.censor(&key, t.cut, CensorCause::ExogenousGap, Some(now), &mut out);
                }
                // A receipt that left the standing full book as it was (a
                // top-of-book quote, another socket's copy, a redelivered
                // update) is no change to it: the paths on that book go on.
                if book.cut != t.cut {
                    continue;
                }
                let depth = Depth::at(book);
                self.advance_window(
                    folded,
                    t,
                    &key,
                    listing,
                    BookExtent::Full,
                    book.stream_id,
                    book.epoch,
                    book.sequence_run,
                    book.cut,
                    depth,
                    now,
                    &mut out,
                );
            } else if let Some(top) = folded.market.top(&key.0, listing) {
                // If a full book was standing and left, end its paths before
                // considering the surviving top-of-book quote.
                if self
                    .windows
                    .get(&key)
                    .is_some_and(|w| w.extent == BookExtent::Full)
                {
                    self.censor(&key, t.cut, CensorCause::ExogenousGap, Some(now), &mut out);
                }
                if top.cut != t.cut {
                    continue;
                }
                let depth = Depth::top(top);
                self.advance_window(
                    folded,
                    t,
                    &key,
                    listing,
                    BookExtent::Top,
                    top.stream_id,
                    top.epoch,
                    None,
                    top.cut,
                    depth,
                    now,
                    &mut out,
                );
            } else {
                self.censor(&key, t.cut, CensorCause::ExogenousGap, Some(now), &mut out);
            }
        }
        Ok(out)
    }
}
